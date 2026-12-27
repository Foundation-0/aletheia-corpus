"""Standalone CPU arithmetic replay (default) and GPU oracle (--gpu)."""

import hashlib
import json
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def cpu():
    from fractions import Fraction as F
    import random

    rng = random.Random(1941)
    proof = []
    for d in (64, 128):
        for bk in (32, 64):
            q = [rng.randrange(-8, 9) for _ in range(d)]
            blocks = [
                [[x * sign + rng.randrange(-2, 3) for x in q] for _ in range(bk)] for sign in (1, 0, -1)
            ]
            for block in blocks:
                mu = [F(sum(col), bk) for col in zip(*block)]
                r2 = max(sum((x - y) ** 2 for x, y in zip(row, mu)) for row in block)
                norm2 = sum(x * x for x in q)
                center = sum(x * y for x, y in zip(mu, q))
                scores = [sum(x * y for x, y in zip(row, q)) for row in block]
                require(
                    center <= max(scores) and all((s - center) ** 2 <= norm2 * r2 for s in scores),
                    "rational Cauchy-Schwarz",
                )
                proof.append([str(center), str(norm2 * r2), max(scores)])
            # Exact rational softmax weights using logits log(integer weights).
            weights = [rng.randrange(1, 10000) for _ in range(3 * bk)]
            vals = [rng.randrange(-100, 101) for _ in weights]

            def mean(n):
                return F(sum(x * y for x, y in zip(weights[:n], vals[:n])), sum(weights[:n]))

            tail = F(sum(weights[bk:]), sum(weights))
            err = abs(mean(bk) - mean(len(vals)))
            require(err <= 2 * max(map(abs, vals)) * tail, "rational tail")
            proof.append([str(tail), str(err)])
    print(hashlib.sha256(json.dumps(proof).encode()).hexdigest())


def oracle(plan, q, bos=True, needle=None):
    """Independent GPU FP64 dense + restricted softmax. No Triton score reuse."""
    import torch

    p = plan
    t, g, d, bk = p.length, p.g, p.d, p.bk
    m = (t + bk - 1) // bk
    k, v = (x.view(p.hk, p.cap, d)[:, :t].double() for x in (p.k, p.v))
    query = q.view(p.hk, g, d).double()
    a = (query @ k.transpose(1, 2)).view(p.h, t) / math.sqrt(d)
    peak = torch.nn.functional.pad(a, (0, m * bk - t), value=-torch.inf).view(p.h, m, bk).amax(2)
    ub, lb = p.ub[:, :m].double(), p.lb.double()
    # Recompute the exact mean ball, including partial blocks.
    pad = torch.nn.functional.pad(k, (0, 0, 0, m * bk - t)).view(p.hk, m, bk, d)
    n = torch.arange(m, device=q.device)
    sizes = (t - n * bk).clamp_max(bk)
    mu = pad.sum(2) / sizes[None, :, None]
    dist = (pad - mu[:, :, None]).norm(dim=-1)
    r = (dist * (torch.arange(bk, device=q.device) < sizes[:, None])).amax(2)
    ball = ((query @ mu.transpose(1, 2)) + query.norm(dim=-1, keepdim=True) * r[:, None]) / math.sqrt(d)
    count = p.union_count.repeat_interleave(g) if p.grouped else p.count
    idx = p.idx.repeat_interleave(g, 0) if p.grouped else p.idx
    allowed = torch.arange(m, device=q.device)[None, :] < count[:, None]
    ids = torch.where(allowed, idx[:, :m], m).long()
    require(((ids >= 0) & ((ids < m) | ~allowed)).all().item(), "range")
    keep = torch.zeros((p.h, m + 1), device=q.device, dtype=torch.bool).scatter_(1, ids, True)[:, :m]
    require((keep.sum(1) == count).all().item() and keep.any(1).all().item(), "compaction")
    expected = (ub >= lb[:, None] - p.tau + 1e-5 * (1 + lb[:, None].abs() + p.tau)) | (
        (n + 1) * bk > t - p.window
    )
    if bos:
        expected[:, 0] = True
    if p.grouped:
        expected = expected.view(p.hk, g, m).any(1).repeat_interleave(g, 0)
    require(
        ((expected == keep) | ((ub - lb[:, None] + p.tau).abs() < 1e-3)).all().item(),
        "selection mismatch",
    )
    require(
        (peak <= ball.view_as(peak) + 1e-5).all().item()
        and (peak <= ub + 1e-5).all().item()
        and (lb <= peak.amax(1) + 1e-5).all().item(),
        "invalid enclosure",
    )
    require((keep | (peak < peak.amax(1, keepdim=True) - p.tau)).all().item(), "unsafe drop")
    dense = a.softmax(1)
    restricted = a.masked_fill(~keep.repeat_interleave(bk, dim=1)[:, :t], -torch.inf).softmax(1)

    def output(w):
        return (w.reshape(p.hk, g, t) @ v).reshape(p.h, d)

    ref, kept = output(dense), output(restricted)
    trunc = (ref - kept).norm(dim=1)
    actual = (ref - p.out.view(p.h, d).double()).norm(dim=1)
    # Check a separate preselected numerical budget against the retained oracle.
    fp = (kept - p.out.view(p.h, d).double()).norm(dim=1)
    vm = v.norm(dim=-1).amax(1).repeat_interleave(g)
    # Independent analytic certificate uses dropped block maxima upper bounds.
    rho = (torch.exp((ub - lb[:, None]).masked_fill(keep, -torch.inf)) * sizes).sum(1)
    tight = 2 * vm * rho / (1 + rho)
    budget = (0.006 if p.grouped else 0.0001) * (1 + vm)
    require((fp <= budget).all().item(), "numerical budget")
    total = p.cert.double() + budget
    require(
        (trunc <= p.cert.double()).all().item()
        and (trunc <= tight + 1e-11 * (1 + vm)).all().item()
        and (actual <= total).all().item(),
        "output bound",
    )
    forced = a.clone()
    forced[:, :4] = -torch.inf
    ablation = (output(forced.softmax(1)) - ref).norm() / ref.norm().clamp_min(1e-20)
    eligible = (n > 0 if bos else n >= 0) & ((n + 1) * bk <= t - p.window)
    ideal = ((peak < peak.amax(1, keepdim=True) - p.tau) & eligible).sum()
    result = dict(
        ideal_drops=int(ideal),
        forced_no_first4_relative_l2=float(ablation),
        grouped=p.grouped,
        blocks=peak.numel(),
        heads=p.h,
        kept=int(keep.sum()),
        worst_ub_gap=float((peak - ub).max()),
        max_truncation=float(trunc.max()),
        max_trunc_certificate=float(p.cert.max()),
        max_kernel_roundoff=float(fp.max()),
        max_error=float(actual.max()),
        max_total_certificate=float(total.max()),
        max_relative_l2=float((actual / ref.norm(dim=1).clamp_min(1e-20)).max()),
        mean_first4_mass=float(dense[:, :4].sum(1).mean()),
        first_block_drops=int((~keep[:, 0]).sum()),
    )
    if needle is not None:
        hits = keep[:, needle // bk] & (a.argmax(1) == needle)
        require(hits.all().item(), "missing planted maximum")
        result.update(
            needle_hits=int(hits.sum()),
            needle_trials=p.h,
            window_hits=int(needle >= t - p.window) * p.h,
            centroid_top1_hits=int(((query @ mu.transpose(1, 2)).argmax(2) == needle // bk).sum()),
            marker_retrieved=int((p.out[..., 0] > 0.99).sum()),
        )
        require(result["marker_retrieved"] == p.h, "retrieval failed")
    return result


def fixture(t, kind, d=128, b=1, h=32, hk=8, bk=64, fp16=False):
    import torch

    torch.manual_seed(1789 + t + b + d)
    dtype = torch.float16 if fp16 else torch.bfloat16

    def rand(*shape):
        return torch.randn(*shape, device="cuda")

    q = rand(b, h, 1, d)
    k, v = rand(b, hk, t, d), rand(b, hk, t, d)
    needle = None
    if kind != "gaussian":
        # Unit keys and shared GQA direction, with small per-query perturbations.
        u = torch.nn.functional.normalize(rand(b, hk, 1, d), dim=-1)
        q = u.repeat_interleave(h // hk, 1) * math.sqrt(d) * 36 + q * 0.1
        k *= 0.004
        centers = torch.nn.functional.normalize(rand(b, hk, t // bk, d), dim=-1)
        centers -= (centers * u).sum(-1, keepdim=True) * u
        if kind == "cluster":
            centers[:, :, 7::20] = u
            if t // bk < 8:
                centers[:, :, 0] = u
        elif kind in ("needle", "opposite"):
            needle = (t // bk // 3) * bk + 13
            # A weaker, coherent decoy yields a high anchor without revealing the needle.
            centers[:, :, t // bk // 2] = 0.8 * u[:, :, 0] + centers[:, :, t // bk // 2]
            if kind == "opposite":
                centers[:, :, needle // bk] = -u[:, :, 0]
        else:
            raise ValueError(kind)
        k += centers.repeat_interleave(bk, dim=2)
        if needle is not None:
            k[:, :, needle] = u[:, :, 0]
            v[..., 0] = 0
            v[:, :, needle, 0] = 1
        k = torch.nn.functional.normalize(k, dim=-1)
    return *(x.to(dtype) for x in (q, k, v)), needle


def gpu():
    from triton_wd_csd_attn import Plan

    results = []
    for grouped in (False, True):
        for t in (8192, 16384, 32768):
            for kind in ("cluster", "gaussian", "needle", "opposite"):
                q, k, v, needle = fixture(t, kind)
                p = Plan(k, v, q.size(1), grouped=grouped)
                p.decode(q)
                row = oracle(p, q, needle=needle)
                if kind == "gaussian":
                    require(row["kept"] == row["blocks"], "null pruned")
                results.append(dict(t=t, case=kind, **row))
                print(t, kind, row)
    for grouped in (False, True):
        for b, d, bk, t in [
            (2, 64, 32, 1024),
            (3, 128, 32, 2048),
            (4, 64, 64, 4096),
            (1, 128, 32, 32768),
        ]:
            q, k, v, _ = fixture(t, "cluster", d, b, 8, 2, bk, True)
            p = Plan(k, v, 8, bk, length=t - bk - 1, grouped=grouped)
            for n in (t - bk, t - bk + 1, t - bk + 2):
                p.decode(q, bos=False, length=n)
                results.append(dict(t=n, case="append_fp16", b=b, d=d, bk=bk, **oracle(p, q, False)))
    Path("verification.json").write_text(json.dumps(results, indent=2) + "\n")


def stress():
    """Near-tight tails, strict margin equality, union and policy controls."""
    import torch
    from triton_wd_csd_attn import Plan

    results = []
    for grouped in (False, True):
        for case in ("near", "tie", "mixed", "protect", "unprotect"):
            q = torch.zeros((1, 4, 1, 64), device="cuda", dtype=torch.bfloat16)
            k = torch.zeros((1, 1, 4096, 64), device=q.device, dtype=q.dtype)
            v = torch.zeros_like(k)
            q[..., 0] = 8.0
            v[..., 0] = -1.0
            if case in ("protect", "unprotect"):
                k[:, :, -64:, 0] = 20.0
                v[:, :, -64:, 0] = 1.0
            else:
                k[:, :, 0, 0] = 18.0 if case == "tie" else 18.125
                v[:, :, 0, 0] = 1.0
                if case == "mixed":
                    q[:, 1, 0, 0] *= -1.0
            p = Plan(k, v, 4, grouped=grouped)
            bos = case != "unprotect"
            p.decode(q, bos=bos)
            row = oracle(p, q, bos)
            if case == "near":
                require(
                    row["max_truncation"] > 0.85 * row["max_trunc_certificate"] > 0.0,
                    "insufficient certificate stress",
                )
            if case == "tie" or (case == "mixed" and grouped):
                require(row["blocks"] == row["kept"], "tie or union dropped")
            if case == "mixed" and not grouped:
                require(row["kept"] == 64 + 3 * 3, "per-head selection")
            require(row["first_block_drops"] == (0 if bos else 4), "BOS control")
            results.append(dict(case=case, t=4096, **row))
    Path("stress.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    if "--stress" in sys.argv:
        from safe_run import run

        run(stress)
    elif "--gpu" in sys.argv:
        from safe_run import run

        run(gpu)
    else:
        cpu()
