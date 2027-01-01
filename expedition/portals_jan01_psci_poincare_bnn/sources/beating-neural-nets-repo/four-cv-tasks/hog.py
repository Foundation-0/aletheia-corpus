"""A spatial HOG + colour baseline using the same input views."""

import torch
from torch.nn import functional as F


def features(u):
    v = F.avg_pool2d(u.float().permute(0, 3, 1, 2) / 255.0, 4)
    n, d, h, w = v.shape
    p = F.pad(v, (1, 1, 1, 1), mode="replicate")
    dx = p[:, :, 1:-1, 2:] - p[:, :, 1:-1, :-2]
    dy = p[:, :, 2:, 1:-1] - p[:, :, :-2, 1:-1]
    k = (dx.square() + dy.square()).argmax(1, keepdim=True)
    x, y = dx.gather(1, k), dy.gather(1, k)
    m = torch.sqrt(x * x + y * y)
    t = torch.atan2(y, x) * (9 / torch.pi)
    lo = t.floor().long()
    a = t - lo
    hist = v.new_zeros(n, 9, h, w)
    hist.scatter_add_(1, lo % 9, m * (1 - a))
    hist.scatter_add_(1, (lo + 1) % 9, m * a)
    out = []
    for cells in (6, 12):
        z = F.adaptive_avg_pool2d(hist, cells)
        block = F.unfold(z, 2)
        block = F.normalize(F.normalize(block).clamp(max=0.2)).flatten(1)
        out.append(F.normalize(block))
        mean = F.adaptive_avg_pool2d(v, cells)
        std = (F.adaptive_avg_pool2d(v * v, cells) - mean.square()).clamp(min=0).sqrt()
        rgb = torch.cat([mean - 0.5, std * 2], 1).flatten(1)
        out.append(F.normalize(rgb))
    return F.normalize(torch.cat(out, 1))


def mirrored(u):
    a, b = features(torch.cat([u, u.flip(2)])).chunk(2)
    return F.normalize(a + b)
