"""Dory 2.0 packed Gaussian LUT4 inference, group size 64.

CUDA decodes one token with a single warp-local Walsh transform and packed
dot product per tile. CPU and MPS use PyTorch with bounded dense tiles.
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
from tokenizers import Tokenizer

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


class PackedEmbedding(PackedLinear):
    def forward(self, ids):
        flat = ids.reshape(-1)
        out = expand(self.data[flat], self.scales[flat], None, self.levels,
                     self.dtype, self.accelerated)
        return out.reshape(*ids.shape, self.in_features)


def architecture(folder, config):
    name = "_dory_" + hashlib.sha256(str(folder).encode()).hexdigest()
    if name not in sys.modules:
        package = ModuleType(name)
        package.__path__ = [str(folder)]
        sys.modules[name] = package
    cfg = importlib.import_module(f"{name}.configuration_dory2").Dory2Config
    cls = importlib.import_module(f"{name}.modeling_dory2").Dory2ForCausalLM
    c = cfg.from_dict(config)
    c.validate_layer_type()
    c.validate_architecture()
    default = cfg()
    if any(getattr(c, k) != getattr(default, k) for k in cfg.__annotations__):
        raise ValueError("Unexpected Dory architecture")
    with torch.device("meta"):
        return cls(c)


def load_packed(folder, device="cpu", dtype=None, *, accelerated=True):
    folder = Path(folder).resolve()
    device = torch.device(device)
    dtype = dtype or (torch.float32 if device.type == "mps" else torch.bfloat16)
    cfg = json.loads((folder/"config.json").read_text())
    recipe = cfg.pop("lut4_config")
    if (cfg.get("architectures") != ["Dory2ForCausalLM"] or cfg.get("model_type") != "dory2"
            or recipe["group_size"] != 64 or cfg.get("crystalspec_quant_config")):
        raise ValueError("Incompatible packed Dory model")
    model = architecture(folder, cfg)
    pins = set(recipe["w8_down"])
    down = {n[:-7] for n, _ in model.named_parameters() if n.endswith(".mixer.down_proj.weight")}
    if len(pins) > 6 or not pins <= down:
        raise ValueError("Invalid W8 protection")
    seeds = recipe["diagonal_seeds"]
    projections = sorted(n[:-7] for n, _ in model.named_parameters()
                         if '.mixer.' in n and n.endswith('_proj.weight'))
    expected = {}
    for i in range(52):
        group = [p for p in projections if p.startswith(f'model.layers.{i}.')]
        for j, path in enumerate(group):
            if path not in pins:
                expected[path] = 20261227 + 23*i + j
    if seeds != expected or len(projections) != 231:
        raise ValueError("Unexpected projection seeds")
    if not accelerated or triton is None:
        for module in model.modules():
            if hasattr(module, "use_triton_gdp"):
                module.use_triton_gdp = False
    with safe_open(folder/"model.safetensors", framework="pt", device="cpu") as ckpt:
        pending = set(ckpt.keys())
        def fetch(name, shape, expected):
            pending.remove(name)
            t = ckpt.get_tensor(name)
            if t.shape != shape or t.dtype != expected or not t.is_contiguous():
                raise ValueError(f"Invalid tensor {name}")
            return t.to(device)
        levels = fetch('lut4.levels', (16,), torch.float16)
        if tuple(levels.tolist()) != GAUSSIAN:
            raise ValueError("Wrong Gaussian codebook")
        for name, p in list(model.named_parameters()):
            path, leaf = name.rsplit(".", 1)
            mod = model.get_submodule(path)
            pinned = path in ("lm_head", "model.embed_tokens") or path in pins
            if leaf != "weight" or p.ndim != 2 or (not pinned and ".mixer." not in name):
                t = fetch(name, p.shape, torch.bfloat16).to(dtype)
                mod.register_parameter(leaf, nn.Parameter(t, requires_grad=False))
                continue
            n, k = p.shape
            if n%8 or k%256:
                raise ValueError("Unsupported row or column alignment")
            scales = fetch(path+'.scales_f16', (n, k//64), torch.float16)
            if pinned:
                q = fetch(path+'.qweight_i8', (n,k), torch.int8)
                d = None
            else:
                q = fetch(path+'.qindices_u4', (n,k//2), torch.uint8)
                d = diagonal(k, seeds[path], device)
            typ = PackedEmbedding if isinstance(mod, nn.Embedding) else PackedLinear
            parent, _, child = path.rpartition(".")
            layer = typ(q, scales, d, levels, dtype, getattr(mod, 'bias', None), accelerated)
            setattr(model.get_submodule(parent) if parent else model, child, layer)
        if pending or any(p.is_meta for p in model.parameters()):
            raise ValueError("Inventory mismatch")
    return model.eval()


@torch.inference_mode()
def generate(model, ids, max_new_tokens=48):
    cache = None
    for _ in range(max_new_tokens):
        result = model(input_ids=ids, past_key_values=cache, use_cache=True,
                       num_loops=4, kv_cache_mode="per_loop", logits_to_keep=1)
        if not torch.isfinite(result.logits).all().item():
            raise ArithmeticError("Nonfinite logits")
        ids = result.logits[0, -1].argmax().reshape(1, 1)
        if ids.item() in (2, 11):
            return
        yield ids.item()
        cache = result.past_key_values


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--device", choices=("cpu", "cuda", "mps"), default="cpu")
    parser.add_argument("--prompt", required=True)
    parser.add_argument("--max-new-tokens", type=int, default=48)
    parser.add_argument("--chat", action="store_true", help="Use the bundled template with thinking disabled")
    parser.add_argument("--torch-only", action="store_true")
    args = parser.parse_args()
    tok = Tokenizer.from_file(str(args.folder/"tokenizer.json"))
    model = load_packed(args.folder, args.device, accelerated=not args.torch_only)
    text = args.prompt
    if args.chat:
        from jinja2.sandbox import ImmutableSandboxedEnvironment
        template = ImmutableSandboxedEnvironment().from_string(
            (args.folder/"chat_template.jinja").read_text(encoding="utf-8"))
        text = template.render(messages=[dict(role="user", content=text)],
                               add_generation_prompt=True, enable_thinking=False)
    prompt = [1] + tok.encode(text, add_special_tokens=False).ids
    ids = torch.tensor([prompt], device=args.device)
    print(tok.decode(list(generate(model, ids, args.max_new_tokens))))
