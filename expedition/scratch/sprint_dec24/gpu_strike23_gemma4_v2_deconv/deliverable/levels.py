from engine import *
from families import source

GAUSSIAN = rt.GAUSSIAN


def fwht(x):
    for step in (1, 2, 4, 8, 16, 32):
        a, b = x.reshape(-1, 2, step).unbind(1)
        x = torch.stack((a + b, a - b), dim=1)
    return x / 8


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
    for left in range(0, r, 128):
        sl = slice(left, left + 128)
        packed = p.data[sl]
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


def solve(h, b, lam, symmetric):
    c0 = h.new_tensor(GAUSSIAN)
    h = (h + h.T) / 2
    reg = lam * h.diagonal().mean()
    check(reg > 0, "degenerate normal equations")
    a = h + reg * torch.eye(16, dtype=h.dtype, device=h.device)
    rhs = b + reg * c0
    # Project the regularised system onto the odd subspace before solving.
    if symmetric:
        a = (a + a.flip((0, 1))) / 2
        rhs = (rhs - rhs.flip(0)) / 2
    c = torch.linalg.solve(a, rhs)
    check(torch.allclose(a @ c, rhs, rtol=1e-9, atol=1e-9), "linear residual")
    if symmetric:
        c = (c - c.flip(0)) / 2
    delta = c - c0
    far = (c0.abs() + delta.abs()).half().double()
    out = (c0 + (far - c0.abs()) * delta.sign()).half()
    mirror = 2 * c0 - out.double()
    check(torch.equal(mirror, mirror.half().double()), "centroid mirror")
    check(torch.isfinite(out).all(), "levels")
    if symmetric:
        check(
            torch.equal(out, -out.flip(0)) and (out.diff() > 0).all(),
            "odd ordered table",
        )
    return out, dict(
        reg=float(reg),
        max_residual=float((a @ c - rhs).abs().max()),
        max_shift=float((out.double() - c0).abs().max()),
        changed=int((out != c0).sum()),
        rounding=float((c - out.double()).abs().max()),
    )


def books(mode, lam):
    stats = record("sweep_books")["stats"]
    stats = {
        k: [torch.tensor(x, dtype=torch.float64) for x in pair]
        for k, pair in stats.items()
    }
    if mode == "LUT_global":
        c, _ = solve(*(sum(col) for col in zip(*stats.values())), float(lam), True)
        return {k + ".lut": c.clone() for k in stats}
    return {k + ".lut": solve(*pair, float(lam), False)[0] for k, pair in stats.items()}
