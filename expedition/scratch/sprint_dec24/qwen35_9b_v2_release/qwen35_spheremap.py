"""Packed Qwen3.5-9B text inference. Tested with transformers 5.24.0.
Use load_packed(folder, "cuda") under torch.inference_mode(). The reference
CPU path unpacks row tiles. CUDA holds only packed weights, activations and
outputs, with one warp per H64 activation and register-direct IH-4 products.
"""
import json
import math
from pathlib import Path
from typing import NamedTuple
from safetensors import safe_open
import torch
from torch import nn
import torch.nn.functional as F
GROUP = 64
SEED = 0x9E375A5A & 0x3FFFF
M0 = (0x6A09E667, 0xBB67AE85, 0x3C6EF373, 0xA54FF53B)
M1 = (0x510E527F, 0x9B05688D, 0x1F83D9AB, 0x5BE0CD19)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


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
        tokens = tl.program_id(1) * 16 + tl.arange(0, 16)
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
            head_mm[(math.ceil(n / 16), math.ceil(m / 16))](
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
        require(x.shape[-1] == self.in_features and x.device == self.data.device, "input layout")
        if x.is_cuda:
            require(x.dtype in (torch.float32, torch.bfloat16), "expected FP32 or BF16")
            require(x.numel() > 0 and not x.requires_grad, "nonempty inference inputs only")
            if x.numel() // self.in_features > 32768:
                parts = [self._gemv(t) for t in x.reshape(-1,self.in_features).split(32768)]
                return torch.cat(parts).view(*x.shape[:-1], self.out_features)
            return self._gemv(x)
        tiles = []
        for i in range(0, self.out_features, 128):
            w = self.decode_rows(i, i + 128, x.dtype)
            tiles.append(F.linear(x, w, None if self.bias is None else self.bias[i:i+128]))
        return torch.cat(tiles, dim=-1)


class PackedEmbedding(PackedLinear):
    def forward(self, ids):
        q = self.data[ids].view(-1, self.in_features)
        s = self.scales[ids].view(-1, self.in_features // GROUP)
        rows = decode_block(q.contiguous(), s.contiguous(), None, 8, False, self.dtype)
        return rows.reshape(*ids.shape, self.in_features)


def architecture(folder, device="cpu"):
    from transformers import Qwen3_5ForCausalLM, Qwen3_5TextConfig
    cfg = Qwen3_5TextConfig(**read_json(Path(folder) / "config.json")["text_config"])
    cfg._attn_implementation = "sdpa"
    require(cfg.layer_types == (["linear_attention"] * 3 + ["full_attention"]) * 8, "hybrid schedule")
    with torch.device("meta"):
        model = Qwen3_5ForCausalLM(cfg)
    require(sum(p.numel() for p in model.parameters()) == 8953803264, "parameter mismatch")
    model.model.rotary_emb = type(model.model.rotary_emb)(cfg).to(device)
    return model.eval()


def layout(model):
    for key, param in list(model.named_parameters()):
        shape = tuple(param.shape)
        if len(shape) != 2 or shape[0] <= 32:
            yield PackedSpec(key, shape, 16, False, (key,))
            continue
        stem = key.removesuffix(".weight")
        require(shape[1] % GROUP == 0, stem)
        scale = stem + ".scales_f16"
        if stem in ("model.embed_tokens", "lm_head"):
            yield PackedSpec(stem, shape, 8, False, (stem + ".qweight_i8", scale))
        else:
            yield PackedSpec(stem, shape, 2, True,
                             (stem + ".tfp6_coarse_u8", scale, stem + ".tfp6_fine_u8"))


def inventory(specs, ck):
    require({k for sp in specs for k in sp.keys} == set(ck.keys()), "checkpoint keys")
    require(sum(sp.kind == 2 for sp in specs) == 200, "projection count")
    for sp in specs:
        if sp.kind == 16:
            fp32 = sp.name.endswith((".A_log", ".linear_attn.norm.weight"))
            check_tensor(ck, sp.name, sp.shape, "F32" if fp32 else "BF16")
        else:
            n, k = sp.shape
            data, scale, *fine = sp.keys
            check_tensor(ck, scale, (n,k//64), "F16")
            if sp.kind == 8:
                check_tensor(ck, data, sp.shape, "I8")
            else:
                for key in (data, *fine):
                    check_tensor(ck, key, (n,k//4), "U8")


def packed_module(ck, sp, device):
    data, scale, *fine = [ck.get_tensor(k).to(device) for k in sp.keys]
    cls = PackedEmbedding if sp.name == "model.embed_tokens" else PackedLinear
    return cls(sp, data, scale, fine[0] if fine else None, torch.bfloat16)


def load_packed(folder, device="cpu"):
    model = architecture(folder, device)
    specs = list(layout(model))
    with safe_open(Path(folder) / "model.safetensors", framework="pt", device="cpu") as ck:
        inventory(specs, ck)
        for sp in specs:
            parent, _, attr = sp.name.rpartition(".")
            if sp.kind == 16:
                obj = nn.Parameter(ck.get_tensor(sp.name).to(device), requires_grad=False)
            else:
                obj = packed_module(ck, sp, device)
            setattr(model.get_submodule(parent), attr, obj)
    require(all(t.device.type == torch.device(device).type for t in
                (*model.parameters(), *model.buffers())), "incomplete placement")
    return model.eval()
