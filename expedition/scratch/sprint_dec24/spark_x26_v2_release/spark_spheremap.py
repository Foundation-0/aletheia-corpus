"""Read SphereMap Spark weights without materialising a dense checkpoint."""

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
    name = "_spark_" + hashlib.sha256(str(folder).encode()).hexdigest()
    if name not in sys.modules:
        package = ModuleType(name)
        package.__path__ = [str(folder)]
        sys.modules[name] = package
    config_type = importlib.import_module(f"{name}.configuration_spark").Spark2_5Config
    model_type = importlib.import_module(f"{name}.modeling_spark").Spark2_5ForCausalLM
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


_KERNEL = None


def cuda_kernel():
    global _KERNEL
    if _KERNEL is not None:
        return _KERNEL

    import triton
    import triton.language as tl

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

    _KERNEL = decode
    return decode


def decode_block(data, scale, aux, kind, rotate, dtype):
    if not data.is_cuda:
        return torch_decode(data, scale, aux, kind, rotate, dtype)
    rows, groups = scale.shape
    result = torch.empty((rows, groups * GROUP), device=data.device, dtype=dtype)
    cuda_kernel()[(math.ceil(rows * groups / 8),)](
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

    def forward(self, x):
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
    def project(self, hidden):
        return super().forward(hidden)

    def forward(self, ids):
        q = self.data[ids].view(-1, self.in_features)
        s = self.scales[ids].view(-1, self.in_features // GROUP)
        rows = decode_block(q.contiguous(), s.contiguous(), None, 8, False, self.dtype)
        return rows.reshape(*ids.shape, self.in_features)




REPO = "XHToken/Spark-X2.6-4B"
REV = "12ccdad6047e5a42fc84915b73ec854b50b6cba5"
EMBED = "model.embedding.weight"
PARAMS = 4_112_079_360
PAYLOAD = dict(zip(TIERS, (2_354_754_592, 2_354_754_560)))
ASSETS = {
    "config.json": "767161ece8ed2891e44345afdf98d29c1cacb964116cb6db7d20dc1c757490ad",
    "configuration_spark.py": "02218597240490f490659b184052db940b08163ff9c3af7b7e59323f6f963722",
    "modeling_spark.py": "9cf0d1ad2b54b9f7088792779ddd8b5cb4d4fe63bfea054da7f2dd16362bcaf4",
    "LICENSE": "525c465ab952779d2d360a9ff36f7f49ae018a23d80302ff839a850a77784c36",
    "generation_config.json": "804a5276a9d237600688267dd2bf6f9d4129ec21faf417f870d5d52b32ad9e6c",
    "tokenizer.json": "710cce15cf3565674c499f9413997c6e8101f2bdd96245cff8f0311fb501248c",
    "tokenizer_config.json": "57b385dcc2ad031aef4a3786e97cd9a832ecb839cb27ed2cd829d627c90e1bfd",
    "special_tokens_map.json": "48a257e3f5f20a004e7c30482a70ae19ae7d9cf713144f2a1394ba20af8c3cb5",
    "chat_template.jinja": "480576bd2ef80726a0dba6406d72ca37f4f4f9ca747c7f1c8d159dbdf40f6929",
    "merges.txt": "b06fc88940ae6a20f71142f06304c12547f58ab52c175e56af12a38c3dc62f36",
    "vocab.json": "9f42cb7e7af5afe27cae2337d272d60b5659e10143ef4bb952f642b847916fe1",
}


def sha256(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify_assets(folder):
    for file, digest in ASSETS.items():
        require(sha256(folder / file) == digest, f"Wrong upstream asset {file}")


def logical_shapes():
    shapes = {EMBED: (131072, 2560), "model.norm.weight": (2560,)}
    for i in range(36):
        for key, shape in {
            "input_layernorm": (2560,), "post_attention_layernorm": (2560,),
            "self_attn.q_k_v_proj": (6144, 2560), "self_attn.g_proj": (16, 2560),
            "self_attn.out_proj": (2560, 4096), "mlp.gate_proj": (10240, 2560),
            "mlp.up_proj": (10240, 2560), "mlp.down_proj": (2560, 10240)
        }.items():
            shapes[f"model.layers.{i}.{key}.weight"] = shape
    return shapes


def layout(tier):
    require(tier in TIERS, "unknown tier")
    for key, shape in logical_shapes().items():
        stem = key.removesuffix(".weight")
        if len(shape) == 1 or key.endswith(".self_attn.g_proj.weight"):
            yield PackedSpec(stem, shape, 16, False, (key,))
            continue
        require(shape[1] % GROUP == 0, key)
        scale = stem + ".scales_f16"
        if key == EMBED:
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


def architecture(folder):
    import transformers
    require(transformers.__version__ == "4.57.1", "Use Transformers 4.57.1 for the pinned Spark modules")
    verify_assets(folder)
    config_cls, model_cls = local_model_types(folder)
    cfg = config_cls.from_dict(read_json(folder / "config.json"))
    with torch.device("meta"):
        model = model_cls(cfg)
    require(model.lm_head.weight is model.model.embedding.weight, "tied vocabulary missing")
    require({k: tuple(p.shape) for k, p in model.named_parameters()} == logical_shapes(), "Spark schema")
    return model.model.eval()


def load_packed(folder, device="cpu"):
    folder = Path(folder)
    tier = read_json(folder / "quant_manifest.json")["tier"]
    model = architecture(folder)
    with safe_open(folder / "model.safetensors", framework="pt", device="cpu") as ckpt:
        inventory(tier, ckpt)
        lut = ckpt.get_tensor(LUT_KEY).to(device) if tier == TIERS[0] else None
        for spec in layout(tier):
            stem = spec.name.removeprefix("model.")
            if spec.kind == 16:
                weight = ckpt.get_tensor(spec.keys[0]).to(device)
                model.get_submodule(stem).weight = nn.Parameter(weight, requires_grad=False)
                continue
            parent, _, child = stem.rpartition(".")
            data, scales, *fine = [ckpt.get_tensor(key).to(device) for key in spec.keys]
            aux = fine[0] if fine else lut if spec.kind == 1 else None
            cls = PackedEmbedding if spec.kind == 8 else PackedLinear
            setattr(model.get_submodule(parent), child, cls(spec, data, scales, aux, torch.bfloat16))
    return model.eval()


def project(model, hidden):
    if isinstance(model.embedding, PackedEmbedding):
        return model.embedding.project(hidden)
    return F.linear(hidden, model.embedding.weight)
