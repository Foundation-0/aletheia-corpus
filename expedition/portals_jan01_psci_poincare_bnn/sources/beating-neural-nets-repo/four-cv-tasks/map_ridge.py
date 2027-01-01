"""Stream the large pixel-task design. Minimize squared error by Cholesky,
using a separate unpenalized intercept per grid position.
"""

import torch
from heads import mapped, SCALE
from shared import log


def solve(gram, target):
    """In-place blocked Cholesky with simultaneous triangular solves."""
    n = len(gram)
    bs = 8192
    rhs = target.clone()
    for a in range(0, n, bs):
        cut = min(n, a + bs)
        j = slice(a, cut)
        diag = torch.linalg.cholesky(gram[j, j])
        gram[j, j] = diag
        rhs[j] = torch.linalg.solve_triangular(diag, rhs[j], upper=False)
        if cut == n:
            break
        panel = torch.linalg.solve_triangular(
            diag, gram[cut:, j].T, upper=False
        ).T.contiguous()
        gram[cut:, j] = panel
        rhs[cut:] -= panel @ rhs[j]
        for b in range(cut, n, bs):
            k = slice(b, b + bs)
            gram[k, cut : b + bs] -= (
                panel[b - cut : b + bs - cut] @ panel[: b + bs - cut].T
            )
        del panel
    for a in reversed(range(0, n, bs)):
        j = slice(a, a + bs)
        c = a + bs
        if c < n:
            rhs[j] -= gram[c:, j].T @ rhs[c:]
        rhs[j] = torch.linalg.solve_triangular(gram[j, j].T, rhs[j], upper=True)
    return rhs


class Local:
    def __init__(self, name, grid):
        self.name = name
        self.grid = grid
        self.d = mapped("train", name).shape[1]

    def stream(self, split):
        r = mapped(split, self.name)
        im = r.reshape(-1, *self.grid, r.shape[1])
        for i in range(0, len(im), 32):
            x = torch.as_tensor(im[i : i + 32], device="cuda").half()
            if im.dtype.kind == "i":
                x /= SCALE
            yield i, x

    def fit(self, y):
        d = self.d
        n = len(y)
        self.prior = y.mean(0)
        self.mu = y.new_zeros(*self.grid, d)
        gram = y.new_zeros(d, d)
        target = y.new_zeros(d, y.shape[-1])
        for i, x in self.stream("train"):
            self.mu += x.sum(0, dtype=torch.float) / n
            v = (y[i : i + len(x)] - self.prior).flatten(0, 2)
            x = x.flatten(0, 2)
            target += x.float().T @ v
            for j in range(0, d, 8192):
                k = j + 8192
                gram[j:k, :k] += torch.mm(x[:, j:k].T, x[:, :k], out_dtype=torch.float)
        del x
        m = self.mu.flatten(0, 1)
        for j in range(0, d, 8192):
            k = j + 8192
            gram[j:k, :k] -= n * (m[:, j:k].T @ m[:, :k])
        reg = 1.5 * gram.diagonal().mean()
        gram.diagonal().add_(reg)
        log(self.name, "regularization", float(reg))
        self.w = solve(gram, target)
        del gram
        self.intercepts = self.prior - self.mu @ self.w
        # Independently check the normal equations on the full training set.
        fit = torch.empty_like(y)
        grad = self.w * reg
        for i, x in self.stream("train"):
            z = x.float() - self.mu
            p = z @ self.w + self.prior
            fit[i : i + len(x)] = p
            grad += z.flatten(0, 2).T @ (p - y[i : i + len(x)]).flatten(0, 2)
        rel = float(grad.norm() / target.norm())
        assert rel < 1e-3, (self.name, rel)
        log("relative residual of normal equations", rel)
        return fit, dict(normal_equations=rel, regularization=float(reg))

    def test(self, split, n):
        out = self.mu.new_empty(n, *self.prior.shape)
        for i, x in self.stream(split):
            out[i : i + len(x)] = x.float() @ self.w
        return out + self.intercepts, out.flip(2) + self.intercepts
