"""Same ridge objective. Recompute NYU's small HOG system in double precision."""

import torch
import maps
from map_ridge import Local


class Precise(Local):
    def fit(self, y):
        if self.name != "local_hog":
            return super().fit(y)
        x = torch.cat([v for _, v in self.stream("train")]).double()
        mean = x.mean(0)
        base = y.double().mean(0)
        c = (x - mean).flatten(0, 2)
        h = c.T @ c
        reg = 1.5 * h.diagonal().mean()
        h.diagonal().add_(reg)
        target = (y - base).flatten(0, 2)
        cross = c.T @ target
        w = torch.cholesky_solve(cross, torch.linalg.cholesky(h))
        centered = c @ w
        residual = c.T @ (centered - target) + w * reg
        rel = float(residual.norm() / cross.norm())
        assert rel < 1e-6
        self.w = w.float()
        self.prior = base.float()
        self.mu = mean.float()
        self.intercepts = (base - mean @ w).float()
        return (centered.view_as(y) + base).float(), dict(
            normal_equations=rel, regularization=float(reg)
        )


if __name__ == "__main__":
    torch.set_float32_matmul_precision("highest")
    maps.Local = Precise
    maps.run()
