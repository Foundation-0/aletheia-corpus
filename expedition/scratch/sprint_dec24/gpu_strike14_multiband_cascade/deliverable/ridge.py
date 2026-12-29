"""Window-level ridge selection. The final row in each batch uses all windows."""

import torch

ALPHAS = (0.05, 1.0, None)
ETAS = (0.25, 2.0, 16.0)
GRID = [(None, None), (0.05, None), (1.0, None)] + [
    (a, b) for b in ETAS for a in ALPHAS
]


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def fold(scale, gain):
    check(scale.shape == gain.shape and scale.dtype == torch.float16, "axes/storage")
    check(torch.isfinite(gain).all().item(), "nonfinite gain")
    value = (scale.float() * gain.float().clamp(0.75, 1.25)).half()
    check(torch.isfinite(value).all().item(), "invalid FP16 scale")
    tiny = torch.finfo(torch.float16).tiny
    return torch.where((scale.abs() < tiny) | (value.abs() < tiny), scale, value)


def shuffled(delta, rng):
    x = delta.flatten()
    y = x[torch.randperm(x.numel(), generator=rng).to(x.device)]
    check(torch.equal(x.sort().values, y.sort().values), "multiset")
    return y.view_as(delta)


def groups(x, w):
    """[window, position, feature] -> [window, row, position, group]."""
    n, t, k = x.shape
    g = k // 64
    a = x.reshape(n * t, g, 64).transpose(0, 1).float()
    b = w.reshape(-1, g, 64).permute(1, 2, 0).float()
    return torch.bmm(a, b).view(g, n, t, -1).permute(1, 3, 2, 0).contiguous()


def exclusions(stat):
    # Independent sums avoid subtracting a large held-out observation from the total.
    n, r = stat.shape[:2]
    check(n == 8, "eight windows")
    mask = torch.ones(n + 1, n, device=stat.device, dtype=stat.dtype)
    mask.diagonal().zero_()
    return (mask @ stat.view(n, -1)).view(-1, *stat.shape[2:])


def solve(gram, cross):
    """Return [9*rows, G, candidates]. One Cholesky per finite eta."""
    g = gram.size(-1)
    tau = gram.sum((1, 2)).clamp_min(1.0e-20).view(-1, 1)
    scalar = cross.sum(1, keepdim=True) / tau
    candidates = [torch.zeros_like(cross)] + [
        (scalar / (1 + a)).expand_as(cross) for a in ALPHAS[:-1]
    ]
    rhs = torch.stack([cross, (tau / g).expand_as(cross)], -1)
    for eta in ETAS:
        m = gram.clone()
        m.diagonal(dim1=-2, dim2=-1).add_(tau * (eta / g))
        L, info = torch.linalg.cholesky_ex(m)
        check(not info.any().item(), "nonpositive system")
        z = torch.linalg.solve_triangular(L, rhs, upper=False)
        v, h = torch.linalg.solve_triangular(L.mT, z, upper=True).unbind(-1)
        vh = v.mean(1, keepdim=True)
        hh = h.mean(1, keepdim=True)
        for a in ALPHAS:
            factor = vh / hh if a is None else vh * (a - eta) / (1 + hh * (a - eta))
            candidates.append(v - h * factor)
        del L, m
    return torch.stack(candidates, -1)


def cv_chunk(z, target):
    n, c, t, g = z.shape
    # The linear model uses the sum of the decoded group contributions.
    e = target.transpose(1, 2).float() - z.sum(-1)
    z = z.view(-1, t, g)
    gram = z.mT @ z
    cross = (z.mT @ e.reshape(-1, t, 1)).squeeze(-1)
    d = solve(exclusions(gram.view(n, c, g, g)), exclusions(cross.view(n, c, g)))
    held = d[:-c].clamp(-0.25, 0.25)
    losses = (held * (gram @ held - 2 * cross.unsqueeze(-1))).sum(1)
    return (
        losses.view(n, c, -1).sum(1, dtype=torch.float64),
        d[-c:].clone(),
        e.square().sum(dtype=torch.float64),
    )


def multiband(mod, x, target, gate):
    q, s, d, lut = mod.parts
    c, g = s.shape
    chunk = 64 if g == 192 else 256
    costs = []
    choices = []
    errors = []
    for i in range(0, c, chunk):
        sl = slice(i, i + chunk)
        w = mod.expand(q[sl], s[sl], d, lut, x.dtype)
        z = groups(x, w)
        if gate is not None:
            z.mul_(gate[:, sl].T[None, :, :, None].repeat_interleave(256, dim=2))
        loss, delta, error = cv_chunk(z, target[:, :, sl])
        del z
        costs.append(loss)
        choices.append(delta)
        errors.append(error)
    scores = torch.stack(costs).sum(0)
    energy = torch.stack(errors).sum()
    idx = int(scores.sum(0).argmin())
    change = torch.cat(choices)[:, :, idx].contiguous()
    check(torch.isfinite(scores).all() and torch.isfinite(change).all(), "ridge output")
    return (1 + change).clamp(0.75, 1.25), dict(
        pair=GRID[idx],
        index=idx,
        base_sse=energy.item(),
        cv_sse=(scores.sum(0) + energy).tolist(),
        cv_delta_by_window=scores[:, idx].tolist(),
        clip_fraction=(change.abs() > 0.25).float().mean().item(),
    )
