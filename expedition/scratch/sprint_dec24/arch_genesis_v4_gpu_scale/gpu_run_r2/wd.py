"""Recursive key-only PCA (holosphere #32), R1 screen and whole-model decode."""

from fractions import Fraction as Q
from time import perf_counter_ns

import numpy as np
import torch

from cdqi_1m_models import alibi_bias
from cdqi_1m_protocol import H, canonical, digest, require, rows
from cdqi_1m_sparse import C, Index as Screen, step, exact_peaks as reference_peaks


def pca_order(keys):
    # Per-head centered covariance. Equal projections break ties by original
    # index. No bias, content labels, query, value or positions as features.
    h, n, d = keys.shape
    k = keys.double()
    order = torch.arange(n, device=k.device).expand(h, n)
    while n > C:
        ids = order.reshape(-1, n).sort(-1).values.reshape(h, -1)
        x = k.gather(1, ids.unsqueeze(-1).expand(h, -1, d)).view(-1, n, d)
        x = x - x.mean(1, keepdim=True)
        cov = x.mT @ x
        var, axis = cov.diagonal(dim1=1, dim2=2).max(1)
        v = (torch.arange(d, device=k.device) == axis[:, None]).double().unsqueeze(-1)
        for _ in range(4):
            w = cov @ v
            norm = w.norm(dim=1, keepdim=True)
            v = torch.where((norm > 1e-12) & (var[:, None, None] > 1e-18), w / norm.clamp_min(1e-12), v)
        perm = (x @ v).squeeze(-1).argsort(dim=1, stable=True)
        order = ids.view(-1, n).gather(1, perm).reshape(h, -1)
        n //= 2
    require(
        n == C
        and torch.equal(
            order.sort(1).values, torch.arange(keys.size(1), device=k.device).expand_as(order)
        ),
        "partition",
    )
    return order


class Index(Screen):
    def __init__(self, k, v, bias):
        order = pca_order(k)
        self.order = order
        self.k, self.v = [
            x.gather(1, order[..., None].expand_as(x)).unflatten(1, (-1, C)) for x in (k, v)
        ]
        self.bias = bias.gather(1, order).unflatten(1, (-1, C))
        x = self.k.double()
        peak = x.abs().amax((-2, -1), keepdim=True)
        s = torch.nextafter(peak.clamp_min(1e-20) / 127, torch.full_like(peak, torch.inf))
        lo = (x.amin(-2, True) / s).floor().clamp(-127, 127).to(torch.int8)
        hi = (x.amax(-2, True) / s).ceil().clamp(-127, 127).to(torch.int8)
        # One directed correction if the quotient rounded onto an integer.
        lo = lo - (lo.double() * s > x.amin(-2, True)).to(torch.int8)
        hi = hi + (hi.double() * s < x.amax(-2, True)).to(torch.int8)
        require(
            bool(
                (
                    (127 * s >= peak)
                    & (lo >= -127)
                    & (hi <= 127)
                    & (lo.double() * s <= x)
                    & (hi.double() * s >= x)
                ).all()
            ),
            "INT8 envelope",
        )
        self.mid = ((lo.double() + hi.double()) * s * 0.5).squeeze(-2)
        self.half = ((hi.double() - lo.double()) * s * 0.5).squeeze(-2)
        self.radius = (x - self.mid.unsqueeze(-2)).norm(dim=-1).amax(-1) * (1 + 1e-12) + 1e-30
        self.max_bias = self.bias.double().amax(-1)
        self.heads = torch.arange(len(x), device=k.device)


def integers(t):
    """FP32 -> common-exponent integers. Fall back if the span is wide."""
    a = t.cpu().numpy().flatten()
    require(a.dtype == np.float32 and np.isfinite(a).all(), "exact input")
    ef = np.frexp(a[a != 0])[1]
    bits = max(0, 24 - int(ef.min())) if ef.size else 0
    if ef.size and int(ef.max()) + bits > 55:
        raise OverflowError
    return np.ldexp(a.astype(np.float64), bits).astype(np.int64), bits


def fast_peaks(q, k, bias):
    # 28-bit limbs, 32 signed products per int64 partial: |sum| <= 2^61.
    # Recombine with unbounded Python integers before taking each maximum.
    try:
        a, u = integers(q)
        b, v = integers(k)
        c, w = integers(bias)
    except OverflowError:
        return reference_peaks(q, k, bias)
    require(a.size == 32 and b.size == 32 * c.size, "dot dimension")
    b = b.reshape(-1, 32)
    mask = (1 << 28) - 1
    aa, ab = a & mask, a >> 28
    ba, bb = b & mask, b >> 28
    dot = (
        (ba @ aa).astype(object)
        + (((ba @ ab) + (bb @ aa)).astype(object) << 28)
        + ((bb @ ab).astype(object) << 56)
    )
    shift = max(u + v, w)
    peaks = ((dot << (shift - u - v)) + (c.astype(object) << (shift - w))).reshape(-1, C).max(1)
    return [Q(int(x), 1 << shift) for x in peaks]


def check_exact(index, q, anchor, keep, upper, lower, pivot):
    """Exact binary-rational dot + additive bias for the *executed*
    scaled q and K. Check upper, pivot, mask and exclusions independently."""
    for x in (q, index.k, index.bias, anchor, upper, lower):
        require(bool(torch.isfinite(x).all()), "WD nonfinite")
    keep, upper, lower, pivot = map(torch.Tensor.tolist, (keep, upper, lower, pivot))
    bad = pruned = total = 0
    for h in range(len(q)):
        peaks = fast_peaks(q[h], index.k[h], index.bias[h])
        witness = max(Q(anchor[h].item()), peaks[pivot[h]])
        floor = Q(lower[h])
        bad += int(floor > witness)
        for flag, ub, peak in zip(keep[h], upper[h], peaks, strict=True):
            ceiling = Q(ub)
            bad += int(
                peak > ceiling
                or flag != (ceiling >= floor - Q(13, 2))
                or (not flag and peak >= witness - Q(13, 2))
            )
            total += 1
            pruned += int(not flag)
    return {"clusters": total, "pruned": pruned, "violations": bad}


def build_indices(model, caches, n):
    for layer, cache in zip(model.layers, caches, strict=True):
        if layer.hd:
            continue
        k, v = cache["k"][0], cache["v"][0]
        lag = torch.arange(n, 0, -1, device=k.device, dtype=k.dtype)[None, :]
        if layer.cd:
            scale, sink, bias = layer.scoring(lag[0, :1], lag, cache["occ"])
            cache.update(scale=scale, sink=sink[:, 0, 0], bias=bias.reshape(H, n))
        else:
            cache["bias"] = alibi_bias(lag)[:, 0] if layer.alibi else k.new_zeros(H, n)
        cache["index"] = Index(k, v, cache["bias"])


def wall(fn):
    torch.cuda.synchronize()
    start = perf_counter_ns()
    fn()
    torch.cuda.synchronize()
    return (perf_counter_ns() - start) / 1e6


@torch.no_grad()
def benchmark(model, seed, n):
    results = []
    prompts = rows(seed, n + 1, "overwrite", index=32)[:32]
    for j, (prompt, _) in enumerate(prompts):
        tokens = torch.tensor([prompt], device="cuda")
        caches = []
        model(tokens[:, :n], caches=caches)
        prep = wall(lambda: build_indices(model, caches, n))

        def decode(sparse, audit=None):
            return step(model, tokens[:, n:], caches, n, sparse, audit)

        ref = decode(False)
        sp = decode(True)
        checks = []
        # Independent, untimed integer audit of each executed sparse query.
        for cache in caches:
            if "index" in cache:
                idx = cache["index"]
                idx.query = audited_query(idx, checks, j == 0)
        audited = decode(True)
        for cache in caches:
            if "index" in cache:
                del cache["index"].query
        require(
            torch.equal(audited, sp) and bool(torch.isfinite(ref).all() and torch.isfinite(sp).all()),
            "decode",
        )
        times = [[], []]
        for i in range(5):
            for s in (False, True) if (i + j) % 2 == 0 else (True, False):
                times[s].append(wall(lambda: decode(s)))
        results.append(
            dict(
                prompt_sha256=digest(canonical(prompt).encode()),
                index_ms=prep,
                dense_ms=times[0],
                sparse_ms=times[1],
                checks=checks,
                ref=ref.flatten().tolist(),
                sp=sp.flatten().tolist(),
                max_logit_error=(ref - sp).abs().max().item(),
                same_argmax=ref.argmax().item() == sp.argmax().item(),
            )
        )
    return results


def audited_query(idx, checks, crosscheck):
    def query(q, anchor, base, audit):
        mask = idx.screen(q, anchor)
        if crosscheck:
            require(
                fast_peaks(q[0], idx.k[0], idx.bias[0]) == reference_peaks(q[0], idx.k[0], idx.bias[0]),
                "dyadic parity",
            )
        checks.append(check_exact(idx, q, anchor, *mask))
        return Screen.query(idx, q, anchor, base, None)

    return query
