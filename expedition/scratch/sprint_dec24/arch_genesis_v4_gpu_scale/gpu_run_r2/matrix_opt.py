"""Capturable Muon update for the four hidden matrix families, stacked over depth."""

import math
import torch


class MatrixUpdates:
    def __init__(self, model):
        self.groups = []
        for name in ("qkv", "out_proj", "gate_up", "down_proj"):
            params = [getattr(layer, name).weight for layer in model.layers]
            self.groups.append((params, torch.zeros_like(torch.stack(params))))
        self.steps = torch.zeros((), device="cuda", dtype=torch.int64)

    @torch.no_grad()
    def step(self, lr):
        self.steps.add_(1)
        for params, buf in self.groups:
            grad = torch.stack([p.grad for p in params])
            buf.lerp_(grad, 0.05)
            x = grad.lerp(buf, 0.95).bfloat16()
            m, n = x.shape[1:]
            if m > n:
                x = x.mT
            x = x / x.norm(dim=(1, 2), keepdim=True).clamp_min(1e-7)
            for _ in range(5):
                a = x @ x.mT
                b = torch.baddbmm(a, a, a, beta=-4.775, alpha=2.0315)
                x = torch.baddbmm(x, b, x, beta=3.4445)
            delta = (x.mT if m > n else x).float() * (lr * math.sqrt(max(1, m / n)))
            for p, change in zip(params, delta.unbind(), strict=True):
                p.mul_(1 - 0.02 * lr).sub_(change)
