"""Native PTQ numerical replay, zero-repair ANE bounds and stress witnesses."""

import copy
import math
from fractions import Fraction as Q

import torch
from torch import nn
from torch.nn import functional as F

from cdqi_1m_protocol import DH, PTQ, D, H, L, canonical, digest, require
from cdqi_ih4 import (
    build_h64_matrix,
    dequantize_tier2_tfp6_ih4,
    quantize_tier2_tfp6_ih4,
)

LIMIT = 32768
HALF = Q(1, 131072)


def upward_root(sq):
    require(isinstance(sq, Q) and sq >= 0, "rational radicand")
    scale = 1 << 36
    n = (sq.numerator * scale**2 + sq.denominator - 1) // sq.denominator
    r = math.isqrt(n)
    return Q(r + (r * r < n), scale)


def dyadics(x):
    """Return exact integer numerators over one common power-of-two denominator."""
    require(bool(torch.isfinite(x).all()), "nonfinite weights")
    ratios = [v.as_integer_ratio() for v in x.detach().cpu().flatten().tolist()]
    den = max(d for _, d in ratios)
    return [a * (den // d) for a, d in ratios], den


def rms_squares(w, g):
    """Squared per-channel support after a real RMSNorm and linear map."""
    require(w.ndim == 2 and g.shape == (w.shape[1],), "RMS shape")
    a, u = dyadics(w)
    b, v = dyadics(g)
    k = len(b)
    return [
        Q(k * sum((wi * gi) ** 2 for wi, gi in zip(a[j : j + k], b, strict=True)), (u * v) ** 2)
        for j in range(0, len(a), k)
    ]


def row_bounds(row, amplitudes, radius_sq, gains):
    """Exact comparisons for every subset of summands, including singletons."""
    k = len(row)
    require(k > 0 and len(amplitudes) == len(gains) == k, "wire dimension")
    require(all(type(x) is Q for seq in (row, amplitudes, gains, [radius_sq]) for x in seq), "non-rational")
    require(min(amplitudes) >= 0 and radius_sq >= 0, "negative envelope")
    l1 = sum(abs(w) * a for w, a in zip(row, amplitudes)) + k * HALF
    single = max(abs(w) * a for w, a in zip(row, amplitudes)) + HALF
    lhs = radius_sq * sum((w * g) ** 2 for w, g in zip(row, gains))
    budget = LIMIT - k * HALF
    return l1, single, lhs, l1 < LIMIT and single < LIMIT, lhs < budget**2


def envelope(block, down):
    """Coordinate and weighted ball envelopes for the actual producer edge."""
    k = (block.down_proj if down else block.out_proj).in_features
    ones = [Q(1)] * k
    if block.cd:
        if down:
            return "CB64", [Q(16)] * k, Q(4 * k), ones
        return "convex_heads", [upward_root(Q(DH))] * k, Q(D), ones
    if down:
        # |SiLU(a)b| <= |a b|. Both linear inputs see the same RMSNorm.
        sq = rms_squares(block.gate_up.weight, block.n2.weight)
        products = [a * b for a, b in zip(sq[:k], sq[k:], strict=True)]
        return "RMS_SwiGLU", list(map(upward_root, products)), sum(products), ones
    if block.hd:
        g = [Q(v) for v in block.head_norm.weight.detach().cpu().tolist()] * H
        return "head_RMS", [abs(x) * upward_root(Q(DH)) for x in g], Q(D), g
    sq = rms_squares(block.qkv.weight[2 * D :], block.n1.weight)
    return "RMS_values", list(map(upward_root, sq)), sum(sq), ones


def layer_certificate(block, down):
    w = (block.down_proj if down else block.out_proj).weight
    kind, a, r, g = envelope(block, down)
    require(bool(torch.isfinite(w).all()), "nonfinite certificate")
    proofs = [row_bounds(list(map(Q, row)), a, r, g) for row in w.detach().cpu().tolist()]
    l1, single, lhs, ok1, ok2 = zip(*proofs)
    # Store rational maxima and a binding to the complete row transcript.
    return {
        "edge": kind,
        "rows": len(proofs),
        "k": len(a),
        "s_l1": str(max(l1)),
        "single": str(max(single)),
        "l2_sq": str(max(lhs)),
        "l1_fails": ok1.count(False),
        "l2_fails": ok2.count(False),
        "uncertified": sum(not (x or y) for x, y in zip(ok1, ok2)),
        "rows_sha256": digest(canonical([list(map(str, p)) for p in proofs]).encode()),
    }


def rna_excursions(w, x):
    """Exact Q15.16 replay with nearest ties away, natural column order."""
    weights, u = dyadics(w)
    inputs, v = dyadics(x)
    den = u * v
    peak, count = 0, 0
    for i in range(len(w)):
        acc = 0
        bad = False
        for j, a in enumerate(inputs):
            prod = weights[i * len(inputs) + j] * a
            mag = ((abs(prod) << 17) + den) // (2 * den)
            acc += mag if prod >= 0 else -mag
            peak = max(peak, mag, abs(acc))
            bad |= max(mag, abs(acc)) >= LIMIT * 65536
        count += int(bad)
    return {"peak_q16": peak, "overflow_rows": count}


@torch.no_grad()
def ane(model):
    # Stress is a separate, externally injected post-norm witness.
    results = {}
    for i, b in enumerate(model.layers):
        for down in (False, True):
            name = f"{i}." + ("down_proj" if down else "out_proj")
            entry = layer_certificate(b, down)
            if down:
                gate, up = b.gate_up.weight.chunk(2, 0)
                j = (gate.norm(dim=1) * up.norm(dim=1) * b.down_proj.weight.abs().amax(0)).argmax()
                direction = F.normalize(gate[j], dim=0) + F.normalize(up[j], dim=0)
                u = F.normalize(direction, dim=0) * (54.5 * math.sqrt(D))
                a, c = b.gate_up(u).chunk(2)
                z = F.silu(a) * c
                entry["stress"] = rna_excursions(b.down_proj.weight, b.inner(z) if b.cd else z)
            results[name] = entry
    require(len(results) == 2 * L, "ANE coverage")
    return results


def pad64(x):
    return F.pad(x, (0, (-x.size(-1)) % 64))


def w4(x, h):
    """Carbon H64 symmetric group quantization. Pad only the logical tail."""
    p = pad64(x.float())
    r = p.reshape(-1, 64) @ h
    scale = r.abs().amax(-1, True).clamp_min(1e-8) / 7
    q = (r / scale).round().clamp(-7, 7).to(torch.int8)
    return ((q.float() * scale) @ h).reshape_as(p)[..., : x.size(-1)].to(x.dtype)


def quant_weight(x, mode, h):
    if mode != "IH-4":
        return w4(x, h)
    c, f, s, _ = quantize_tier2_tfp6_ih4(pad64(x), beam_w=4, batch_groups=256)
    return dequantize_tier2_tfp6_ih4(c, f, s)[:, : x.size(-1)].to(x.dtype)


@torch.no_grad()
def quantized(model, mode):
    require(mode in PTQ and not model.training, "post-training only")
    clone = copy.deepcopy(model)
    h = build_h64_matrix(next(model.parameters()).device)

    def activation(module, args):
        return (w4(args[0], h),)

    for m in clone.modules():
        if isinstance(m, (nn.Linear, nn.Embedding)):
            m.weight.copy_(quant_weight(m.weight, mode, h))
            if mode == "W4A4" and isinstance(m, nn.Linear):
                m.register_forward_pre_hook(activation)
    return clone
