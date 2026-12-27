"""Read SphereMap Nanbeige weights without materialising a dense checkpoint."""

import importlib
import hashlib
import json
import math
from pathlib import Path
import sys
from typing import NamedTuple
from types import ModuleType

from safetensors import safe_open
from tokenizers import Tokenizer
import torch
from torch import nn
import torch.nn.functional as F

TIERS = ("tier1_ane_sm86", "tier2_cuda_metal_ih4")
GROUP = 64
LUT_KEY = "spheremap.s63_lut4_codebook"
S63 = (
    -2.62109375, -1.9951171875, -1.5615234375, -1.2109375,
    -0.90673828125, -0.63037109375, -0.37109375, -0.1224365234375,
    0.1224365234375, 0.37109375, 0.63037109375, 0.90673828125,
    1.2109375, 1.5615234375, 1.9951171875, 2.62109375,
)
SEED = 0x9E375A5A & 0x3FFFF
M0 = (0x6A09E667, 0xBB67AE85, 0x3C6EF373, 0xA54FF53B)
M1 = (0x510E527F, 0x9B05688D, 0x1F83D9AB, 0x5BE0CD19)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def local_tokenizer(folder):
    return Tokenizer.from_file(str(Path(folder) / "tokenizer.json"))


def local_model_types(folder):
    """Give each local architecture its own import namespace."""
    folder = Path(folder).resolve()
    name = "_nanbeige_" + hashlib.sha256(str(folder).encode()).hexdigest()
    if name not in sys.modules:
        package = ModuleType(name)
        package.__path__ = [str(folder)]
        sys.modules[name] = package
    config_type = importlib.import_module(f"{name}.configuration_nanbeige").NanbeigeConfig
    model_type = importlib.import_module(f"{name}.modeling_nanbeige").NanbeigeForCausalLM
    return config_type, model_type


class PackedSpec(NamedTuple):
    name: str
    shape: tuple
    kind: int
    rotate: bool
    keys: tuple


def check_tensor(checkpoint, key, shape, dtype):
    tensor = checkpoint.get_slice(key)
    require(tuple(tensor.get_shape()) == shape and tensor.get_dtype() == dtype,
            f"Invalid shape or dtype for {key}")


def torch_decode(data, scales, aux, kind, rotate, dtype):
    """CPU reference. Work in FP32 except for the format's FP16 rounding."""
    scale = scales.float().unsqueeze(-1)
    if kind == 8:
        result = (data.reshape(*scale.shape[:-1], GROUP).float() * scale).half().float()
    elif kind == 1:
        index = torch.stack((data & 15, data >> 4), dim=-1).long()
        result = (aux[index].reshape(*scale.shape[:-1], GROUP).float() * scale).half().float()
    else:
        coarse = data.reshape(*scale.shape[:-1], 16).long()
        fine = aux.reshape_as(data).reshape_as(coarse).long()
        idx = torch.arange(16, device=data.device)
        previous = torch.cat((torch.full_like(coarse[..., :1], SEED & 255), coarse[..., :-1]), -1)
        initial_high = torch.tensor([(SEED >> 8) & 3, SEED & 3], device=data.device)
        high = torch.cat((initial_high.expand(*coarse.shape[:-1], 2), coarse[..., :-2]), -1) & 3
        state = (high << 16) | (previous << 8) | coarse
        a = (state * torch.tensor(M0, device=data.device)[idx % 4]) & 0xFFFFFFFF
        rotated = ((state >> 7) | (state << 11)) & 0x3FFFF
        b = (rotated * torch.tensor(M1, device=data.device)[idx % 4]) & 0xFFFFFFFF
        sums = (a & 0x0F0F0F0F) + ((a >> 4) & 0x0F0F0F0F)
        sums += (b & 0x0F0F0F0F) + ((b >> 4) & 0x0F0F0F0F)
        lane = torch.arange(4, device=data.device)
        code = 2 * (((sums.unsqueeze(-1) >> (lane * 8)) & 255) - 30)
        code += 10 * ((fine.unsqueeze(-1) >> (lane * 2)) & 3) - 15
        code = code.reshape(*scale.shape[:-1], GROUP)
        if rotate:
            code = hadamard_sum(code)
        result = code.float() * (scale * (0.052 / (8 if rotate else 1)))
        rotate = False
    result = torch.where(scale > 0, result, 0.0)
    return finish_rotation(result, rotate, dtype)


def finish_rotation(result, rotate, dtype):
    if rotate:
        result = hadamard_sum(result) / 8.0
    return result.reshape(result.shape[0], -1).to(dtype)


def hadamard_sum(result):
    lanes = torch.arange(GROUP, device=result.device)
    for stride in (1, 2, 4, 8, 16, 32):
        result = torch.where(lanes & stride != 0, -result, result) + result[..., lanes ^ stride]
    return result


_KERNELS = None


def cuda_kernels():
    global _KERNELS
    if _KERNELS is not None:
        return _KERNELS

    import triton
    import triton.language as tl

    @triton.jit
    def ih4_sums(DATA, idx, step, valid, SEED_: tl.constexpr):
        # One 18-bit trellis state generates all four signed lanes of a step.
        lo = tl.load(DATA + idx, valid, 0).to(tl.uint32)
        mid = tl.load(DATA + idx - 1, valid & (step >= 1), SEED_ & 255).to(tl.uint32)
        hi = tl.load(DATA + idx - 2, valid & (step >= 2), 0).to(tl.uint32)
        hi = tl.where(step >= 2, hi, tl.where(step == 1, SEED_ & 3, (SEED_ >> 8) & 3))
        state = ((hi & 3) << 16) | (mid << 8) | lo
        phase = step & 3
        m0 = tl.where(phase == 0, tl.full((), 0x6A09E667, tl.uint32),
                      tl.where(phase == 1, tl.full((), 0xBB67AE85, tl.uint32),
                               tl.where(phase == 2, tl.full((), 0x3C6EF373, tl.uint32),
                                        tl.full((), 0xA54FF53B, tl.uint32))))
        m1 = tl.where(phase == 0, tl.full((), 0x510E527F, tl.uint32),
                      tl.where(phase == 1, tl.full((), 0x9B05688D, tl.uint32),
                               tl.where(phase == 2, tl.full((), 0x1F83D9AB, tl.uint32),
                                        tl.full((), 0x5BE0CD19, tl.uint32))))
        a = state * m0
        b = (((state >> 7) | (state << 11)) & 0x3FFFF) * m1
        sums = (a & 0x0F0F0F0F) + ((a >> 4) & 0x0F0F0F0F)
        sums += (b & 0x0F0F0F0F) + ((b >> 4) & 0x0F0F0F0F)
        return sums

    @triton.jit
    def decode(DATA, SCALE, AUX, OUT, N: tl.constexpr, KIND: tl.constexpr,
               ROTATE: tl.constexpr, GROUPS: tl.constexpr, SEED_: tl.constexpr):
        group = tl.program_id(0) * GROUPS + tl.arange(0, GROUPS)
        lane = tl.arange(0, 64)
        pos = group[:, None] * 64 + lane[None, :]
        valid = group[:, None] < N
        s = tl.load(SCALE + group, group < N, 0).to(tl.float32)[:, None]
        if KIND == 8:
            value = tl.load(DATA + pos, valid, 0).to(tl.float32)
            y = (s * value).to(tl.float16).to(tl.float32)
        elif KIND == 1:
            byte = tl.load(DATA + pos // 2, valid, 0).to(tl.int32)
            idx = (byte >> (lane[None, :] % 2 * 4)) & 15
            value = tl.load(AUX + idx).to(tl.float32)
            y = (s * value).to(tl.float16).to(tl.float32)
        else:
            step = lane[None, :] // 4
            idx = pos // 4
            sums = ih4_sums(DATA, idx, step, valid, SEED_)
            sublane = lane[None, :] & 3
            coarse = ((sums >> (sublane * 8)) & 255).to(tl.int32) - 30
            fine = tl.load(AUX + idx, valid, 0).to(tl.int32)
            code = 2 * coarse + 10 * ((fine >> (sublane * 2)) & 3) - 15
            y = code
        if ROTATE:
            for shift in tl.static_range(6):
                stride = 1 << shift
                index = tl.broadcast_to((lane ^ stride)[None, :], (GROUPS, 64))
                paired = tl.gather(y, index, 1)
                y = tl.where((lane[None, :] & stride) != 0, -y, y) + paired
        if KIND == 2:
            if ROTATE:
                y = y.to(tl.float32) * (s * 0.0065)
            else:
                y = y.to(tl.float32) * (s * 0.052)
        elif ROTATE:
            y = y * 0.125
        y = tl.where(s > 0, y, 0.0)
        tl.store(OUT + pos, y, valid)

    @triton.jit
    def rotate_x(X, OUT):
        # One warp per 64-element group. Match finish_rotation, including signs.
        lane = tl.arange(0, 64)
        pos = tl.program_id(0) * 64 + lane
        x = tl.load(X + pos).to(tl.float32)
        for shift in tl.static_range(6):
            bit = 1 << shift
            partner = tl.gather(x, lane ^ bit, 0)
            x = tl.where((lane & bit) != 0, -x, x) + partner
        tl.store(OUT + pos, x * 0.125)

    @triton.jit
    def gemv(X, DATA, SCALE, AUX, BIAS, OUT, K: tl.constexpr,
             KIND: tl.constexpr, BLOCK: tl.constexpr, SEED_: tl.constexpr):
        row = tl.program_id(0)
        m = tl.program_id(1)
        acc = tl.zeros((BLOCK,), tl.float32)
        if KIND == 2:
            # Each thread decodes four weights per step. Scale and accumulate
            # in FP32, without storing any intermediate weights or partial sums.
            for start in range(0, K // 4, BLOCK):
                j = start + tl.arange(0, BLOCK)
                valid = j < K // 4
                idx = row * (K // 4) + j
                sums = ih4_sums(DATA, idx, j % 16, valid, SEED_)
                fine = tl.load(AUX + idx, valid, 0).to(tl.int32)
                s = tl.load(SCALE + idx // 16, valid, 0).to(tl.float32)
                factor = tl.where(s > 0, s * 0.052, 0.0)
                for lane in tl.static_range(4):
                    coarse = ((sums >> (8 * lane)) & 255).to(tl.int32)
                    code = 2 * coarse + 10 * ((fine >> (2 * lane)) & 3) - 75
                    x = tl.load(X + m * K + j * 4 + lane, valid, 0).to(tl.float32)
                    acc += x * (code.to(tl.float32) * factor)
        else:
            # Untied INT8 head. Preserve the codec's FP16 rounding followed
            # by the reference projection's cast to the activation dtype.
            for start in range(0, K, BLOCK):
                j = start + tl.arange(0, BLOCK)
                idx = row * K + j
                value = tl.load(DATA + idx, j < K, 0).to(tl.float32)
                s = tl.load(SCALE + idx // 64, j < K, 0).to(tl.float32)
                w = (value * tl.where(s > 0, s, 0.0)).to(tl.float16)
                x = tl.load(X + m * K + j, j < K, 0).to(tl.float32)
                acc += x * w.to(X.dtype.element_ty).to(tl.float32)
        y = tl.sum(acc, 0)
        if BIAS is not None:
            y += tl.load(BIAS + row).to(tl.float32)
        tl.store(OUT + m * tl.num_programs(0) + row, y)

    @triton.jit
    def head_mm(X, DATA, SCALE, OUT, BIAS, M: tl.constexpr, N: tl.constexpr, K: tl.constexpr):
        # Multi-token BF16 reference GEMMs use tensor cores. Decode one
        # group per row into a 16x64 tile, shared across the input tokens.
        rows = tl.program_id(0) * 16 + tl.arange(0, 16)
        tokens = tl.arange(0, 16)
        acc = tl.zeros((16, 16), tl.float32)
        for start in range(0, K, 64):
            j = start + tl.arange(0, 64)
            s = tl.load(SCALE + rows * (K // 64) + start // 64, rows < N, 0).to(tl.float32)
            q = tl.load(DATA + rows[:, None] * K + j[None, :], rows[:, None] < N, 0)
            w = (q.to(tl.float32) * tl.where(s > 0, s, 0.0)[:, None]).to(tl.float16)
            x = tl.load(X + tokens[:, None] * K + j[None, :], tokens[:, None] < M, 0)
            acc = tl.dot(x, tl.trans(w.to(tl.bfloat16)), acc)
        if BIAS is not None:
            acc += tl.load(BIAS + rows, rows < N, 0).to(tl.float32)[None, :]
        tl.store(OUT + tokens[:, None] * N + rows[None, :], acc,
                 (tokens[:, None] < M) & (rows[None, :] < N))

    _KERNELS = decode, rotate_x, gemv, head_mm
    return _KERNELS


def decode_block(data, scale, aux, kind, rotate, dtype):
    if not data.is_cuda:
        return torch_decode(data, scale, aux, kind, rotate, dtype)
    rows, groups = scale.shape
    result = torch.empty((rows, groups * GROUP), device=data.device, dtype=dtype)
    cuda_kernels()[0][(math.ceil(rows * groups / 8),)](
        data, scale, aux if aux is not None else data, result, rows * groups,
        kind, rotate, 8, SEED, num_warps=4, enable_fp_fusion=False,
    )
    return result


class PackedLinear(nn.Module):
    def __init__(self, spec, data, scales, aux, dtype, bias=None):
        super().__init__()
        self.out_features, self.in_features = spec.shape
        self.kind, self.rotate, self.dtype = spec.kind, spec.rotate, dtype
        # Upstream reads the logical dtype even on a packed layer.
        self.register_buffer("weight", data.new_empty(0, dtype=dtype), persistent=False)
        self.register_buffer("data", data)
        self.register_buffer("scales", scales)
        self.register_buffer("aux", aux)
        self.register_parameter("bias", bias)

    def decode_rows(self, start, end, dtype=None):
        aux = self.aux[start:end] if self.kind == 2 else self.aux
        return decode_block(self.data[start:end], self.scales[start:end], aux,
                            self.kind, self.rotate, dtype or self.dtype)

    def _gemv(self, x):
        _, rotate_x, gemv, head_mm = cuda_kernels()
        k, n = self.in_features, self.out_features
        m = x.numel() // k
        xs = x.contiguous()
        out = x.new_empty((*x.shape[:-1], n))
        if self.kind == 8 and m > 1 and x.dtype == torch.bfloat16:
            head_mm[(math.ceil(n / 16),)](
                xs, self.data, self.scales, out, self.bias, m, n, k, num_warps=1)
            return out
        if self.rotate:
            # H64 is symmetric. Move it to x before the FP32 dot. This
            # bypasses the dense reference's BF16 rounding of rotated weights.
            rotated = torch.empty_like(xs, dtype=torch.float32)
            rotate_x[(x.numel() // GROUP,)](xs, rotated, num_warps=1)
            xs = rotated
        gemv[(n, m)](
            xs, self.data, self.scales, self.aux, self.bias, out,
            k, self.kind, 256, SEED, num_warps=4, enable_fp_fusion=True)
        return out

    def forward(self, x):
        if (x.is_cuda and x.shape[-1] == self.in_features
                and 0 < x.numel() <= 4 * self.in_features
                and x.dtype in (torch.bfloat16, torch.float32)
                and (self.kind == 2 or (self.kind == 8 and not self.rotate))
                and not (torch.is_grad_enabled() and
                         (x.requires_grad or (self.bias is not None and self.bias.requires_grad)))):
            return self._gemv(x)
        # Limit the vocabulary projection to 48 MiB of dense BF16 per tile.
        if self.out_features <= 8192 or self.kind != 8:
            return F.linear(x, self.decode_rows(0, self.out_features, x.dtype), self.bias)
        tiles = []
        for start in range(0, self.out_features, 8192):
            end = min(start + 8192, self.out_features)
            bias = self.bias[start:end] if self.bias is not None else None
            tiles.append(F.linear(x, self.decode_rows(start, end, x.dtype), bias))
        return torch.cat(tiles, dim=-1)


class PackedEmbedding(PackedLinear):
    def forward(self, ids):
        q = self.data[ids].view(-1, self.in_features)
        s = self.scales[ids].view(-1, self.in_features // GROUP)
        rows = decode_block(q.contiguous(), s.contiguous(), None, 8, False, self.dtype)
        return rows.reshape(*ids.shape, self.in_features)




REPO = "Nanbeige/Nanbeige4.3-3B"
REV = "1839e48bbb22c1991b1b7ff53122a26d981fc82d"
EMBED = "model.embed_tokens.weight"
HEAD = "lm_head.weight"
PARAMS = 4_169_800_704
PAYLOAD = dict(zip(TIERS, (2_725_804_064, 2_725_804_032)))
ASSETS = {
    "added_tokens.json": "9e3b127a27647df2c353cc1e5500826f7cdbe8bd15a458e368bba8422e9719cf",
    "config.json": "350d5eb349adc6b8c55d9cea729680357742bca0f272436e69d13fa6d7c5393d",
    "configuration_nanbeige.py": "525b87d8d24b971915c0e13d626178a719759b85c2919d3f30ec3f85273d5adb",
    "generation_config.json": "68c690ce23efb6caae30c006ff3c1efd826297ff1df4338c04f7ac6f685d8746",
    "modeling_nanbeige.py": "81fb8a49e9ba1f3d4f667b064338b819c20dba62cde80852be892ee938d455bd",
    "special_tokens_map.json": "b718fce2b7a8940ffeddc1e67f3b092cc0d13ac885c63a021528786f8c4cf6c0",
    "tokenizer.json": "1d858a0fc007f22af6ae18bfa1ae52d30e398aa9cd1ea06e7777176869346a3f",
    "tokenizer.model": "fb41d04798b714520a9b075727b0226538b7330254299062742c50ec8374bc36",
    "tokenizer_config.json": "e4aeed7be22ab77857e9ceb8e99b3ac5c5156660622269dd44363f8932eaa69d"
}


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify_assets(folder):
    for file, digest in ASSETS.items():
        require(sha256(folder / file) == digest, f"Wrong upstream asset {file}")


def logical_shapes():
    shapes = {EMBED: (166144, 3072), HEAD: (166144, 3072), "model.norm.weight": (3072,)}
    for i in range(22):
        for key, shape in {
            "input_layernorm": (3072,), "post_attention_layernorm": (3072,),
            "self_attn.q_proj": (6144, 3072), "self_attn.k_proj": (1024, 3072),
            "self_attn.v_proj": (1024, 3072), "self_attn.o_proj": (3072, 6144),
            "mlp.gate_proj": (10752, 3072), "mlp.up_proj": (10752, 3072),
            "mlp.down_proj": (3072, 10752)
        }.items():
            shapes[f"model.layers.{i}.{key}.weight"] = shape
    return shapes


def layout(tier):
    require(tier in TIERS, "unknown tier")
    for key, shape in logical_shapes().items():
        stem = key.removesuffix(".weight")
        if len(shape) == 1:
            yield PackedSpec(stem, shape, 16, False, (key,))
            continue
        require(shape[1] % GROUP == 0, key)
        scale = stem + ".scales_f16"
        if key in (EMBED, HEAD):
            yield PackedSpec(stem, shape, 8, False, (stem + ".qweight_i8", scale))
        elif tier == TIERS[0]:
            yield PackedSpec(stem, shape, 1, not stem.endswith(".down_proj"),
                             (stem + ".qindices_u4", scale))
        else:
            yield PackedSpec(stem, shape, 2, True,
                             (stem + ".tfp6_coarse_u8", scale, stem + ".tfp6_fine_u8"))


def inventory(tier, checkpoint=None):
    schema = {}
    if tier == TIERS[0]:
        schema[LUT_KEY] = ((16,), "F16")
    for spec in layout(tier):
        if spec.kind == 16:
            schema[spec.keys[0]] = (spec.shape, "BF16")
            continue
        r, k = spec.shape
        data, scale, *fine = spec.keys
        schema[scale] = ((r, k // GROUP), "F16")
        if spec.kind == 8:
            schema[data] = (spec.shape, "I8")
        else:
            for key in (data, *fine):
                schema[key] = ((r, k // (2 * spec.kind)), "U8")
    size = sum(math.prod(shape) * (2 if dt.endswith("16") else 1) for shape, dt in schema.values())
    require(size == PAYLOAD[tier], "wrong payload size")
    if checkpoint is not None:
        require(set(schema) == set(checkpoint.keys()), "packed key mismatch")
        for key, (shape, dt) in schema.items():
            check_tensor(checkpoint, key, shape, dt)
        if tier == TIERS[0]:
            require(torch.equal(checkpoint.get_tensor(LUT_KEY), torch.tensor(S63, dtype=torch.float16)), "LUT")
    return {"payload_bytes": size, "payload_gib": size / 2**30, "packed_tensors": len(schema),
            "logical_tensors": len(logical_shapes()), "parameters": sum(map(math.prod, logical_shapes().values()))}


def architecture(folder, device="cpu"):
    import transformers
    require(transformers.__version__ == "4.57.1", "Use Transformers 4.57.1 for the pinned Nanbeige modules")
    verify_assets(folder)
    config_cls, model_cls = local_model_types(folder)
    cfg = config_cls.from_dict(read_json(folder / "config.json"))
    cfg._attn_implementation = "sdpa"
    require(cfg.num_loops == 2 and not cfg.loop_loss_weights and not cfg.skip_loop_final_norm
            and cfg.num_hidden_layers == 22 and not cfg.tie_word_embeddings, "dual loop")
    with torch.device("meta"):
        model = model_cls(cfg)
    # Non-persistent RoPE frequencies are absent from the shards. Rebuild in FP32
    # on CPU and move to the execution device, even for host-streamed layers.
    for layer in model.model.layers:
        rope = layer.self_attn.rotary_emb
        require(rope.base == 120000000 and rope.max_position_embeddings == 524288, "RoPE")
        rope.inv_freq = rope._compute_inv_freq(device="cpu").to(device)
    require({k: tuple(p.shape) for k, p in model.named_parameters()} == logical_shapes(), "Nanbeige schema")
    return model.eval()


def load_packed(folder, device="cpu"):
    folder = Path(folder)
    tier = read_json(folder / "quant_manifest.json")["tier"]
    model = architecture(folder, device)
    with safe_open(folder / "model.safetensors", framework="pt", device="cpu") as ckpt:
        inventory(tier, ckpt)
        lut = ckpt.get_tensor(LUT_KEY).to(device) if tier == TIERS[0] else None
        for spec in layout(tier):
            stem = spec.name
            if spec.kind == 16:
                weight = ckpt.get_tensor(spec.keys[0]).to(device)
                model.get_submodule(stem).weight = nn.Parameter(weight, requires_grad=False)
                continue
            parent, _, child = stem.rpartition(".")
            data, scales, *fine = [ckpt.get_tensor(key).to(device) for key in spec.keys]
            aux = fine[0] if fine else lut if spec.kind == 1 else None
            cls = PackedEmbedding if spec.name + ".weight" == EMBED else PackedLinear
            setattr(model.get_submodule(parent), child, cls(spec, data, scales, aux, torch.bfloat16))
    return model.eval()


def project(model, hidden):
    require(hidden.numel() // hidden.shape[-1] <= 8, "logit chunk too large")
    return model.lm_head(hidden)
