"""WD-CSD v6 at a frozen decode position. Timed sparse calls never
compute dense archive scores. Untimed integer replay checks every key."""

import math
from fractions import Fraction as Q
from statistics import median

import torch
from torch.nn import functional as F

from cdqi_1m_eval_hardware import dyadics
from cdqi_1m_models import alibi_bias, recurrent_read, rope
from cdqi_1m_protocol import DECODE, DH, H, require, rows

C = 16
MARGIN = 6.5
REPEATS = 5


class Index:
    def __init__(self, k, v, bias):
        require(k.ndim == 3 and k.size(1) % C == 0 and k.shape == v.shape, "aligned archive")
        # Same clustering for every arm. No token, target or task metadata.
        order = (k[..., 0].double() + 1e6 * (bias < -3).double()).argsort(stable=True)
        self.order = order
        self.k, self.v = [x.gather(1, order[..., None].expand_as(x)).unflatten(1, (-1, C)) for x in (k, v)]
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

    def screen(self, q, anchor):
        a = q.double()[:, None, :]
        center = (a * self.mid).sum(-1) + self.max_bias
        half = torch.minimum(a.norm(dim=-1) * self.radius, (a.abs() * self.half).sum(-1))
        pivot = center.argmax(-1)
        pk = self.k[self.heads, pivot].double()
        pb = self.bias[self.heads, pivot].double()
        exact = (a * pk).sum(-1) + pb
        # Outward FP64 guards. The independent integer verifier below is
        # authoritative even under cancellation and near-margin ties.
        slack = 1e-11 * (1 + (a.abs() * (self.mid.abs() + self.half)).sum(-1) + self.max_bias.abs())
        guard = 1e-11 * (1 + (a.abs() * pk.abs()).sum(-1) + pb.abs())
        lower = torch.maximum(anchor.double(), (exact - guard).amax(-1))
        upper = center + half + slack
        keep = upper >= lower[:, None] - MARGIN
        return keep, upper, lower, pivot

    def query(self, q, anchor, base, audit):
        keep, upper, lower, pivot = self.screen(q, anchor)
        ys = []
        for h in range(len(q)):
            ids = keep[h].nonzero().flatten()
            k = self.k[h].index_select(0, ids).flatten(0, 1)
            v = self.v[h].index_select(0, ids).flatten(0, 1)
            bias = self.bias[h].index_select(0, ids).flatten()
            scores = (q[h] * k).sum(-1) + bias
            p = torch.cat((anchor[h : h + 1], scores)).softmax(0)
            ys.append(p[0] * base[h] + (p[1:, None] * v).sum(0))
        if audit is not None:
            audit.append(check_exact(self, q, anchor, keep, upper, lower, pivot))
        return torch.stack(ys)


def exact_peaks(q, k, bias):
    a, da = dyadics(q)
    b, db = dyadics(k)
    c, dc = dyadics(bias)
    denom = max(da * db, dc)

    def exact_score(j):
        start = j * len(a)
        dot = sum(x * y for x, y in zip(a, b[start : start + len(a)], strict=True))
        return dot * (denom // (da * db)) + c[j] * (denom // dc)

    return [Q(max(exact_score(j) for j in range(i, i + C)), denom) for i in range(0, len(c), C)]


def check_exact(index, q, anchor, keep, upper, lower, pivot):
    """Exact binary-rational dot + additive bias for the *executed*
    scaled q and K. Check upper, pivot, mask and exclusions independently."""
    for x in (q, index.k, index.bias, anchor, upper, lower):
        require(bool(torch.isfinite(x).all()), "WD nonfinite")
    keep, upper, lower, pivot = map(torch.Tensor.tolist, (keep, upper, lower, pivot))
    bad = pruned = total = 0
    for h in range(len(q)):
        peaks = exact_peaks(q[h], index.k[h], index.bias[h])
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


def dense(q, k, v, bias, anchor, base):
    scores = (q[:, None] * k).sum(-1) + bias
    p = torch.cat((anchor[:, None], scores), 1).softmax(-1)
    return p[:, :1] * base + (p[:, 1:, None] * v).sum(1)


def build_indices(model, caches, n):
    for layer, cache in zip(model.layers, caches, strict=True):
        if layer.hd:
            continue
        k, v = cache["k"][0], cache["v"][0]
        lag = torch.arange(n, 0, -1, device=k.device, dtype=k.dtype)[None, :]
        if layer.cd:
            scale, sink, bias = layer.scoring(lag[0, :1], lag, cache["occ"])
            cache.update(scale=scale, sink=sink[:, 0, 0], bias=bias[0, :, 0])
        else:
            cache["bias"] = alibi_bias(lag)[:, 0] if layer.alibi else k.new_zeros(H, n)
        cache["index"] = Index(k, v, cache["bias"])


def step(model, token, caches, n, sparse, audit=None):
    """One whole-model next-token decode. No cache mutation between repeats."""
    x = model.start(model.embed(token))
    for layer, c in zip(model.layers, caches, strict=True):
        u = layer.n1(x)
        if layer.hd:
            u = layer.conv4(torch.cat((c["history"], u), 1))[:, -1:]
        (q, k, v), _ = layer.project(u, c.get("history") if layer.cd else None)
        if layer.hd:
            beta, lam = layer.gates(u)
            q, k = F.normalize(q, dim=-1), F.normalize(k, dim=-1)
            state = c["state"] * lam
            state = state + k.mT @ (beta * (v - k @ state))
            y = layer.head_norm(q @ state)
        else:
            if layer.cd:
                base = recurrent_read(q @ c["state"])[0, :, 0]
                anchor = c["sink"]
                q = q * c["scale"]
            else:
                if not layer.alibi:
                    q, k = rope(q, n), rope(k, n)
                q = q / math.sqrt(DH)
                anchor = (q * k).sum(-1)[0, :, 0]
                base = v[0, :, 0]
            q = q[0, :, 0]
            if sparse:
                out = c["index"].query(q, anchor, base, audit)
            else:
                out = dense(q, c["k"][0], c["v"][0], c["bias"], anchor, base)
            y = out[None, :, None]
        x = layer.finish(x, y)
    return model.head(model.final(x))


def timed(fn):
    torch.cuda.synchronize()
    start, end = torch.cuda.Event(enable_timing=True), torch.cuda.Event(enable_timing=True)
    start.record()
    fn()
    end.record()
    end.synchronize()
    return start.elapsed_time(end)


@torch.no_grad()
def benchmark(model, seed):
    return {str(n): benchmark_at(model, seed, n) for n in DECODE}


def benchmark_at(model, seed, n):
    # Query the last overwrite key of a fresh raw stream.
    prompt = rows(seed, n + 1, "overwrite")[0][0]
    t = torch.tensor([prompt], device="cuda")
    caches = []
    model(t[:, :n], caches=caches)
    prep = timed(lambda: build_indices(model, caches, n))

    def run(sparse, audit=None):
        return step(model, t[:, n:], caches, n, sparse, audit)

    checks = []
    ref, sp = run(False), run(True, checks)
    require(bool(torch.isfinite(ref).all() and torch.isfinite(sp).all()), "decode nonfinite")
    times = [[], []]
    for i in range(REPEATS):
        for s in (False, True) if i % 2 == 0 else (True, False):
            times[s].append(timed(lambda s=s: run(s)))
    return {
        "dense_ms": times[0],
        "sparse_ms": times[1],
        "index_ms": prep,
        "speedup": median(times[0]) / median(times[1]),
        "checks": checks,
        "max_logit_error": (ref - sp).abs().max().item(),
        "same_argmax": ref.argmax().item() == sp.argmax().item(),
    }
