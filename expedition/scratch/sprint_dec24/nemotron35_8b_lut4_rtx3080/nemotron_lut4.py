"""Local, inference-only Nemotron Decision loader. Verify SHA256SUMS before use.
The bundled decision implementation runs as local Python code. No Hub access required.
"""
import hashlib
import importlib
import json
from pathlib import Path
import sys
from types import ModuleType

import torch
from torch import nn
from torch.nn import functional as F
from safetensors import safe_open

GAUSSIAN = (-2.732421875, -2.068359375, -1.6181640625, -1.255859375,
            -0.9423828125, -0.65673828125, -0.387939453125, -0.12841796875,
             0.12841796875, 0.387939453125, 0.65673828125, 0.9423828125,
             1.255859375, 1.6181640625, 2.068359375, 2.732421875)

try:
    import triton
    import triton.language as tl
except ImportError:
    triton = None

if triton is not None:
    # Adapted from the SphereMap warp-local lookup kernel. Constants here
    # encode the eight positive Gaussian centroids as binary16 bytes.
    @triton.jit
    def _level(i):
        bits = tl.inline_asm_elementwise("""
        {
            .reg .b32 j,lo,hi,sign;
            sub.s32 j,$1,8;
            shr.s32 sign,j,31;
            xor.b32 j,j,sign;
            prmt.b32 lo,0x8a41351c,0x77237906,j;
            prmt.b32 hi,0x3b393630,0x41403e3d,j;
            prmt.b32 j,lo,hi,0x0040;
            and.b32 sign,sign,0x8000;
            or.b32 $0,sign,j;
        }
        """, constraints="=r,r", args=[i], dtype=tl.int32, is_pure=True, pack=1)
        return bits.to(tl.uint16).to(tl.float16, bitcast=True).to(tl.float32)

    @triton.jit
    def _pair(x, j, mask: tl.constexpr):
        y = tl.inline_asm_elementwise(
            "shfl.sync.bfly.b32 $0,$1,$2,31,0xffffffff;",
            constraints="=f,f,r", args=[x,tl.full(x.shape, mask, tl.int32)],
            dtype=tl.float32, is_pure=True, pack=1)
        return tl.where((j & mask) == 0, x, -x) + y

    @triton.jit
    def lut4_h64_d64(X, D, Q, S, Y, K: tl.constexpr, B: tl.constexpr, R: tl.constexpr):
        # Each lane owns two adjacent coordinates. Reuse the transformed
        # activation across R rows, accumulating into FP32 registers.
        row = tl.program_id(0) * R + tl.arange(0, R)
        j = tl.arange(0, B)
        acc = tl.zeros((R, B), tl.float32)
        for start in range(0, K // 2, B):
            i = start + j
            a = tl.load(X + 2*i).to(tl.float32) * tl.load(D + 2*i).to(tl.float32)
            b = tl.load(X + 2*i+1).to(tl.float32) * tl.load(D + 2*i+1).to(tl.float32)
            u, v = a+b, a-b
            for h in tl.static_range(5):
                u = _pair(u, j, 1 << h)
                v = _pair(v, j, 1 << h)
            idx = row[:, None] * (K//2) + i[None, :]
            byte = tl.load(Q + idx).to(tl.int32)
            scale = tl.load(S + idx//32).to(tl.float32)
            lo = (_level(byte & 15)*scale).to(tl.float16).to(tl.float32)
            hi = (_level(byte >> 4)*scale).to(tl.float16).to(tl.float32)
            acc += lo*u[None, :]
            acc += hi*v[None, :]
        tl.store(Y + row, tl.sum(acc, 1) * 0.125)

    @triton.jit
    def _expand(Q, S, D, LUT, W, K: tl.constexpr, W8: tl.constexpr, ROTATE: tl.constexpr):
        group = tl.program_id(0)*8 + tl.arange(0, 8)
        lane = tl.arange(0, 64)
        idx = group[:, None]*64 + lane[None, :]
        s = tl.load(S + group).to(tl.float32)
        if W8:
            value = tl.load(Q + idx).to(tl.float32)
        else:
            byte = tl.load(Q + idx//2).to(tl.int32)
            code = (byte >> ((lane[None, :] & 1)*4)) & 15
            value = tl.load(LUT + code).to(tl.float32)
        y = (value*s[:, None]).to(tl.float16).to(tl.float32)
        if ROTATE:
            for h in tl.static_range(6):
                bit = 1 << h
                pair = tl.gather(y, tl.broadcast_to((lane ^ bit)[None, :], (8, 64)), 1)
                y = tl.where((lane[None, :] & bit) == 0, y, -y) + pair
            y *= 0.125*tl.load(D + idx%K).to(tl.float32)
        tl.store(W + idx, y)


def diagonal(width, seed, device):
    """Recreate the fixed column signs without storing a per-weight overhead."""
    generator = torch.Generator(device='cpu').manual_seed(seed)
    bits = torch.randint(0, 2, (width,), generator=generator)
    return (bits*2 - 1).to(device=device, dtype=torch.int8)


def expand(data, scales, signs, levels, dtype, accelerated=True):
    rows, groups = scales.shape
    cols = 64*groups
    w8 = data.dtype == torch.int8
    if accelerated and data.is_cuda and triton is not None and scales.numel() % 8 == 0:
        w = torch.empty((rows, cols), device=data.device, dtype=dtype)
        _expand[(scales.numel()//8,)](data, scales, signs if signs is not None else data,
                                       levels, w, cols, w8, signs is not None, num_warps=4)
        return w
    if w8:
        v = data.float()
    else:
        ix = torch.stack((data & 15, data >> 4), -1).long()
        v = levels[ix].float()
    w = (v.reshape(-1, 64)*scales.reshape(-1, 1).float()).half().float()
    if signs is not None:
        for step in (1, 2, 4, 8, 16, 32):
            a, b = w.reshape(-1, 2, step).unbind(1)
            w = torch.stack((a+b, a-b), dim=1)
        w = w.reshape(rows, cols)*(signs.float()/8)
    return w.reshape(rows, cols).to(dtype)


class PackedLinear(nn.Module):
    def __init__(self, data, scales, signs, levels, dtype, bias=None, accelerated=True):
        super().__init__()
        self.register_buffer('data', data)
        self.register_buffer('scales', scales)
        self.register_buffer('signs', signs)
        self.register_buffer('levels', levels)
        self.register_parameter('bias', bias)
        self.out_features, groups = scales.shape
        self.in_features = 64*groups
        self.dtype = dtype
        self.accelerated = accelerated and data.is_cuda and triton is not None
        self.fused = self.accelerated and signs is not None and tuple(levels.tolist()) == GAUSSIAN

    def rows(self, start, end, dtype):
        return expand(self.data[start:end], self.scales[start:end], self.signs,
                      self.levels, dtype, self.accelerated)

    def forward(self, x):
        if x.shape[-1] != self.in_features:
            raise ValueError("Input width mismatch")
        if self.fused and x.numel() == self.in_features:
            y = x.new_empty((*x.shape[:-1], self.out_features))
            lut4_h64_d64[(self.out_features//8,)](
                x.contiguous(), self.signs, self.data, self.scales, y,
                self.in_features, 128, 8, num_warps=4)
        else:
            tile = (8192 if self.data.dtype == torch.int8 else self.out_features) if self.accelerated else 512
            out = []
            for start in range(0, self.out_features, tile):
                w = self.rows(start, start+tile, x.dtype)
                out.append(F.linear(x, w))
                del w
            y = out[0] if len(out) == 1 else torch.cat(out, -1)
        return y if self.bias is None else y + self.bias


class HostEmbedding(nn.Module):
    """Fetch only the requested BF16 rows. The wrapper uses weight.device for placement."""
    def __init__(self, table, device):
        super().__init__()
        self.register_buffer("table", table, persistent=False)
        self.register_buffer("weight", torch.empty(0, device=device, dtype=table.dtype), persistent=False)
        self.num_embeddings, self.embedding_dim = table.shape

    def forward(self, ids):
        return F.embedding(ids.cpu(), self.table).to(self.weight.device)


def architecture(folder, device):
    """Construct the exact local wrapper on meta and recreate nonpersistent RoPE buffers."""
    from transformers import Ministral3Config
    folder = Path(folder).resolve()
    name = "_decision_" + hashlib.sha256(str(folder).encode()).hexdigest()
    if name not in sys.modules:
        package = ModuleType(name)
        package.__path__ = [str(folder)]
        sys.modules[name] = package
    implementation = importlib.import_module(name + ".modeling_nemotron_decision")
    raw = json.loads((folder / "config.json").read_text())
    raw.pop("lut4_config", None)
    cfg = Ministral3Config(**raw)
    cfg._attn_implementation = "sdpa"
    if cfg.is_causal or cfg.use_cache or cfg.tie_word_embeddings or cfg.num_hidden_layers != 34:
        raise ValueError("Expected the untied bidirectional decision checkpoint")
    with torch.device("meta"):
        model = implementation.NemotronForDecision(cfg)
    model.model.rotary_emb = type(model.model.rotary_emb)(model.model.config).to(device)
    model.decision_config = implementation.DecisionConfig.from_pretrained(str(folder), local_files_only=True)
    model._decision_tokenizer_source = (str(folder), {"local_files_only": True})
    return model.eval()


def load_packed(folder=".", device="cuda:0", *, accelerated=True, host_embedding=True):
    """Load packed projections, preserving the upstream system_one and decide APIs."""
    folder = Path(folder).resolve()
    device = torch.device(device)
    if device.type == "cuda" and accelerated and triton is None:
        raise ImportError("Install Triton for CUDA inference")
    recipe = json.loads((folder / "config.json").read_text())["lut4_config"]
    index = json.loads((folder / "model.safetensors.index.json").read_text())["weight_map"]
    model = architecture(folder, device)
    seeds = recipe["diagonal_seeds"]
    paths = {k[:-7] for k in model.state_dict() if k.endswith("_proj.weight")}
    if set(seeds) != paths or len(paths) != 238 or recipe["group_size"] != 64:
        raise ValueError("Incomplete projection inventory")
    consumed = set()

    def take(key, shape, dtype, dest=device):
        shard = folder / index[key]
        if shard.resolve().parent != folder:
            raise ValueError("Shard outside model directory")
        with safe_open(shard, framework="pt") as f:
            tensor = f.get_tensor(key)
            if tuple(tensor.shape) != shape or tensor.dtype != dtype:
                raise ValueError(key)
            consumed.add(key)
            return tensor.to(dest)

    levels = take("lut4.levels", (16,), torch.float16)
    uniform = recipe["codebook"] == "uniform-rtn"
    expected = tuple(range(-8, 8)) if uniform else GAUSSIAN
    if tuple(levels.tolist()) != expected:
        raise ValueError("Unexpected levels")
    for key, param in list(model.named_parameters()):
        path, attr = key.rsplit(".", 1)
        parent, _, child = path.rpartition(".")
        module = model.get_submodule(parent)
        shape = tuple(param.shape)
        if path in seeds:
            n, k = shape
            q = take(path + ".qindices_u4", (n, k//2), torch.uint8)
            s = take(path + ".scales_f16", (n, k//64), torch.float16)
            d = None if uniform else diagonal(k, seeds[path], device)
            setattr(module, child, PackedLinear(q, s, d, levels, torch.bfloat16, accelerated=accelerated))
        elif path == "model.embed_tokens" and host_embedding:
            model.model.embed_tokens = HostEmbedding(take(key, shape, torch.bfloat16, "cpu"), device)
        else:
            t = take(key, shape, torch.bfloat16)
            setattr(model.get_submodule(path), attr, nn.Parameter(t, requires_grad=False))
    if set(index) != consumed or any(t.is_meta for t in [*model.parameters(), *model.buffers()]):
        raise ValueError("Unconsumed or missing tensors")
    return model.eval()
