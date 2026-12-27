"""Read SphereMap Dory weights without materialising a dense checkpoint."""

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
REPOS = (
    "ahrazzle/Dory-2.0-4B-SphereMap-v2-ANE-SM86",
    "ahrazzle/Dory-2.0-4B-SphereMap-v2-CUDA-Metal-IH4",
)
BASE = "nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16"
ANCHOR = "ahrazzle/Dory-2.0-4B-CrystalSpec-v2"
PARAMETERS = 4_116_202_816
LOGICAL_TENSORS = 774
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
    name = "_dory_" + hashlib.sha256(str(folder).encode()).hexdigest()
    if name not in sys.modules:
        package = ModuleType(name)
        package.__path__ = [str(folder)]
        sys.modules[name] = package
    config_type = importlib.import_module(f"{name}.configuration_dory2").Dory2Config
    model_type = importlib.import_module(f"{name}.modeling_dory2").Dory2ForCausalLM
    return config_type, model_type


def architecture(folder, *, released=True):
    """Use local, reviewed architecture files without fetching or remote code."""
    raw = read_json(folder / "config.json")
    recipe = raw.pop("spheremap_v2_quant_config")
    require(raw.get("model_type") == "dory2", "Expected a Dory 2.0 config")
    require(raw.get("architectures") == ["Dory2ForCausalLM"], "Unexpected Dory architecture")
    require(raw.get("dtype") == "bfloat16", "Expected BF16 source configuration")
    require(raw.get("crystalspec_quant_config") is None, "Conflicting packed formats")
    tier = recipe["tier"]
    require(tier in TIERS and recipe["group_size"] == GROUP, "Unsupported SphereMap recipe")
    require(recipe["rotate_h64_mixer"] is True
            and recipe["rotate_h64_down_proj"] is (tier == TIERS[1])
            and recipe["exact16_peel_k"] == (2 if tier == TIERS[0] else 0)
            and recipe["pin_loop_out_w8"] is False, "Unsupported mix of projection formats")
    config_type, model_type = local_model_types(folder)
    config = config_type.from_dict(raw)
    config.validate_layer_type()
    config.validate_architecture()
    if released:
        default = config_type()
        for field in config_type.__annotations__:
            require(getattr(config, field) == getattr(default, field),
                    f"Unexpected release configuration field {field}")
    with torch.device("meta"):
        model = model_type(config)
    return model, tier


class PackedSpec(NamedTuple):
    name: str
    shape: tuple
    kind: int
    rotate: bool
    keys: tuple


def inventory(model, checkpoint, tier, *, released=True):
    """Check every packed key, shape and dtype against the logical model."""
    expected = set()
    specs = []
    counts = {"w8": 0, "w4": 0, "bf16": 0, "parameters": 0, "tensors": 0}
    if tier == TIERS[0]:
        check_tensor(checkpoint, LUT_KEY, (16,), "F16")
        expected.add(LUT_KEY)
    for name, parameter in model.named_parameters():
        counts["parameters"] += parameter.numel()
        counts["tensors"] += 1
        shape = tuple(parameter.shape)
        stem, _, leaf = name.rpartition(".")
        pinned = name in ("model.embed_tokens.weight", "lm_head.weight")
        mixer = len(shape) == 2 and ".mixer." in name and leaf == "weight"
        if not (pinned or mixer):
            check_tensor(checkpoint, name, shape, "BF16")
            expected.add(name)
            counts["bf16"] += 1
            continue
        rows, cols = shape
        require(cols % GROUP == 0, f"{name} has a partial group")
        scale = stem + ".scales_f16"
        check_tensor(checkpoint, scale, (rows, cols // GROUP), "F16")
        rotate = not pinned and (tier == TIERS[1] or not stem.endswith(".down_proj"))
        if pinned:
            data = stem + ".qweight_i8"
            check_tensor(checkpoint, data, shape, "I8")
            keys, kind = (data, scale), 8
            counts["w8"] += 1
        elif tier == TIERS[0]:
            data = stem + ".qindices_u4"
            check_tensor(checkpoint, data, (rows, cols // 2), "U8")
            keys, kind = (data, scale), 1
            counts["w4"] += 1
        else:
            coarse, fine = stem + ".tfp6_coarse_u8", stem + ".tfp6_fine_u8"
            for key in (coarse, fine):
                check_tensor(checkpoint, key, (rows, cols // 4), "U8")
            keys, kind = (coarse, scale, fine), 2
            counts["w4"] += 1
        specs.append(PackedSpec(stem, shape, kind, rotate, keys))
        expected.update(keys)
    unexpected = set(checkpoint.keys()) - expected
    require(not unexpected, f"Unexpected packed tensors: {sorted(unexpected)[:8]}")
    require(not list(model.named_buffers()), "Model has unhandled buffers")
    if released:
        require(counts == {"w8": 2, "w4": 231, "bf16": 541,
                           "parameters": PARAMETERS, "tensors": LOGICAL_TENSORS},
                f"Unexpected logical checkpoint inventory: {counts}")
    return specs, counts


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
    def forward(self, ids):
        q = self.data[ids].view(-1, self.in_features)
        s = self.scales[ids].view(-1, self.in_features // GROUP)
        rows = decode_block(q.contiguous(), s.contiguous(), None, 8, False, self.dtype)
        return rows.reshape(*ids.shape, self.in_features)


def load_packed(folder, device="cpu", dtype=torch.bfloat16, *, released=True):
    folder = Path(folder).resolve()
    model, tier = architecture(folder, released=released)
    with safe_open(folder / "model.safetensors", framework="pt", device="cpu") as ckpt:
        specs, counts = inventory(model, ckpt, tier, released=released)
        packed_weights = {spec.name + ".weight" for spec in specs}
        lut = None
        if tier == TIERS[0]:
            codes = ckpt.get_tensor(LUT_KEY)
            require(torch.equal(codes, torch.tensor(S63, dtype=torch.float16)), "Unexpected LUT4 codebook")
            lut = codes.to(device)
        for name, param in list(model.named_parameters()):
            if name not in packed_weights:
                stem, _, leaf = name.rpartition(".")
                module = model.get_submodule(stem) if stem else model
                tensor = ckpt.get_tensor(name).to(device=device, dtype=dtype)
                module.register_parameter(leaf, nn.Parameter(tensor, requires_grad=False))
        for spec in specs:
            parent, _, child = spec.name.rpartition(".")
            module = model.get_submodule(spec.name)
            target = model.get_submodule(parent) if parent else model
            data, scales, *fine = [ckpt.get_tensor(key).to(device) for key in spec.keys]
            aux = fine[0] if fine else lut if spec.kind == 1 else None
            cls = PackedEmbedding if isinstance(module, nn.Embedding) else PackedLinear
            setattr(target, child, cls(spec, data, scales, aux, dtype, getattr(module, "bias", None)))
    return model.eval(), counts


@torch.inference_mode()
def greedy(model, ids, stop_ids, max_new_tokens):
    """Greedy generation with Dory's per-loop KV cache, checking every logit."""
    tokens = []
    past = None
    for _ in range(max_new_tokens):
        output = model(input_ids=ids, past_key_values=past, use_cache=True, logits_to_keep=1)
        logits = output.logits[0, -1]
        require(torch.isfinite(logits).all().item(), "Non-finite generation logits")
        token = int(logits.argmax())
        tokens.append(token)
        if token in stop_ids:
            break
        past = output.past_key_values
        ids = ids.new_full((1, 1), token)
    return tokens


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--prompt", required=True)
    parser.add_argument("--max-new-tokens", type=int, default=16)
    parser.add_argument("--device", choices=("cpu", "cuda"), default="cuda")
    args = parser.parse_args()
    require(1 <= args.max_new_tokens <= 128, "Choose 1–128 new tokens")
    tokenizer = local_tokenizer(args.directory)
    model, _ = load_packed(args.directory, args.device)
    bos = model.config.bos_token_id
    ids = torch.tensor([[bos, *tokenizer.encode(args.prompt, add_special_tokens=False).ids]],
                       device=args.device)
    print(tokenizer.decode(greedy(model, ids, {model.config.eos_token_id},
                                  args.max_new_tokens), skip_special_tokens=True))


if __name__ == "__main__":
    main()
