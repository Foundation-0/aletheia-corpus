"""Joint 16-coordinate normal equations, with all cross-group terms."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import torch

from common import (
    RES,
    calibration,
    install,
    path,
    ref,
    run,
    save,
    slots,
    store,
    student,
    teacher,
    val,
)
from lut4 import GAUSSIAN, NORM, check, fwht
from march import march
from preflight import sha


def normal(p, x, y, token=None, row=None):
    r, k = p.out_features, p.in_features
    # U = X D H. B[i,c,j] = scale[i,j//64] * 1[code[i,j]==c].
    # The design at output i is U B_i^T. Form its Gram without a token x row x 16 buffer.
    u = fwht(x.reshape(-1, k).float() * p.signs).reshape(-1, k)
    v = y.reshape(-1, r).to(x.device).float()
    if token is not None:
        root = token.flatten().sqrt()[:, None]
        u.mul_(root)
        v = v * root
    g = u.T @ u
    cross = v.T @ u
    del u, v
    h = g.new_zeros(16, 16, dtype=torch.double)
    b = h.new_zeros(16)
    ix = torch.arange(16, device=x.device)[None, :, None]
    for left in range(0, r, 512):
        sl = slice(left, left + 512)
        packed = p.packed[sl]
        code = torch.stack((packed & 15, packed >> 4), -1).reshape(-1, 1, k)
        s = p.scales[sl].float().repeat_interleave(64, 1)
        B = (ix == code) * s[:, None, :]
        bg = (B.flatten(0, 1) @ g).view_as(B)
        hs = bg @ B.mT
        bs = (B @ cross[sl, :, None]).squeeze(-1)
        if row is not None:
            hs *= row[sl, None, None]
            bs *= row[sl, None]
        h += hs.sum(0, dtype=torch.double)
        b += bs.sum(0, dtype=torch.double)
        del B, bg
    return h.cpu(), b.cpu()


def solve(h, b, lam):
    c0 = torch.tensor(GAUSSIAN, dtype=h.dtype, device=h.device)
    h = (h + h.T) / 2
    reg = lam * h.diagonal().mean()
    check(reg > 0, "degenerate normal equations")
    a = h + reg * torch.eye(16, dtype=h.dtype, device=h.device)
    rhs = b + reg * c0
    c = torch.linalg.solve(a, rhs)
    check(torch.allclose(a @ c, rhs, rtol=1e-9, atol=1e-9), "linear residual")
    # Exact mirror in FP16, including negative centroids.
    delta = c - c0
    far = (c0.abs() + delta.abs()).half().double()
    out = (c0 + (far - c0.abs()) * delta.sign()).half()
    mirror = 2 * c0 - out.double()
    check(torch.equal(mirror, mirror.half().double()), "centroid mirror")
    check(torch.isfinite(out).all(), "levels")
    return out, dict(
        reg=float(reg),
        max_residual=float((a @ c - rhs).abs().max()),
        max_shift=float((out.double() - c0).abs().max()),
        rounding=float((c - out.double()).abs().max()),
        values=out.tolist(),
    )


def books(stats, kind, lam):
    stats = {k: v for k, v in stats.items() if k != NORM}
    if kind == "global":
        c, audit = solve(*(sum(col) for col in zip(*stats.values())), lam)
        return {k + ".lut": c.clone() for k in stats}, audit
    result = {k: solve(*v, lam) for k, v in stats.items()}
    return {k + ".lut": v[0] for k, v in result.items()}, {
        k: v[1] for k, v in result.items()
    }


def alternate(t, m, ids, first, stats, kind, lam, weights=None):
    lut, a1 = books(stats, kind, lam)
    install(m, first | lut)
    scales, cv = march(t, m, ids, update=True, weights=weights)
    h, _ = march(t, m, ids, centroid=True, weights=weights)
    lut, a2 = books(h, kind, lam)
    final = scales | lut
    install(m, final)
    return final, dict(first=a1, second=a2, ridge=cv)


def fit():
    _, ids = calibration()
    th = ref()
    t, m = teacher(), student()
    first = slots("S1")
    install(m, first)
    h, _ = march(t, m, ids, centroid=True)
    results = {}
    for kind in ("global", "perproj"):
        name = "C1_" + kind
        cv = {}
        for lam in (0.01, 1.0):
            print(name, lam)
            d, audit = alternate(t, m, ids, first, h, kind, lam)
            tag = name + "_" + str(lam)
            store(tag, d)
            save(RES / (tag + ".json"), audit)
            cv[lam] = val(m, ids, th, 48)
            print(tag, cv[lam])
        best = min(cv, key=cv.get)
        d = slots(name + "_" + str(best))
        store(name, d)
        install(m, d)
        results[name] = dict(
            hyper=cv, lam=best, selection=val(m, ids, th, 56), sha256=sha(path(name))
        )
        print(name, results[name])
    return results


if __name__ == "__main__":
    run("centroids", fit)
