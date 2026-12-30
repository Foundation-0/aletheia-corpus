"""Shared operator-matched causal model with implicit differentiation."""

import torch
from torch import nn
from torch.nn import functional as F

from common import EPS, WAVES, C, need

D = 128
DT = 2 * C
FIXED_EVAL = 32


class Monitor:
    def __init__(self, fixed=False):
        self.data = {}
        self.fixed = fixed

    def tick(self, adj, k, norm, err, done, rescued=False):
        need(0 <= norm < 4 and 0 <= err < 4, "unstable solve")
        rec = self.data.setdefault(
            "adjoint" if adj else "forward",
            dict(
                ticks=0,
                solves=0,
                hist={},
                max_ratio=[],
                max_residual=[],
                worst_exit=0.0,
                rescued=0,
            ),
        )
        for tag, x in (("max_ratio", norm), ("max_residual", err)):
            if len(rec[tag]) < k:
                rec[tag].append(0.0)
            rec[tag][k - 1] = max(rec[tag][k - 1], x)
        rec["ticks"] += 1
        if done:
            need(err < EPS, "unconverged exit")
            rec["solves"] += 1
            rec["rescued"] += int(rescued)
            rec["worst_exit"] = max(rec["worst_exit"], err)
            rec["hist"][str(k)] = rec["hist"].get(str(k), 0) + 1


def shift(x, d, adj=False):
    d = min(d, x.size(1))
    return F.pad(x[:, d:], (0, 0, 0, d)) if adj else F.pad(x[:, :-d], (0, 0, d, 0))


def optimum(a, b):
    q = C * C * (a.square() + b.square())
    u = (1 + q) / q
    return -b * u / (a + torch.sqrt(a.square() + b.square() * u))


def gyro(arm, a, b):
    if arm in ("Base", "BlockBase"):
        return 0.0
    if arm == "Fixed":
        return -2.0
    g = optimum(a, b)
    return g if arm == "Adaptive" else -g


def factors(a, b, d, adj):
    # I+cL = diag(1+ca) (I-P). P is a weighted shift, P^Tseq=0.
    # (I-P)^-1 = product_j (I+P^(2^j)), with the time axis reversed for L^T.
    inv = (1 + C * a).reciprocal()
    w = C * inv * (shift(b, d, True) if adj else b)
    product = []
    while d < b.size(1):
        product.append((d, w))
        if 2 * d < b.size(1):
            w = w * shift(w, d, adj)
        d *= 2
    return inv, product


def solve(rhs, a, b, arm, d, regime, adj, mon):
    x = torch.zeros_like(rhs)
    denom = rhs.norm().clamp_min(1e-30) if mon is not None else None
    block = arm not in WAVES[1:]
    rescue = arm == "WrongSign" and regime == "H"
    if block:
        g = gyro(arm, a, b)
        K = torch.complex(a, -b if adj else b)
        B = 1 + (-1j if adj else 1j) * g
        z = C * B * K
        M = (1 - z) / (1 + z)
        f = DT * B * rhs / (1 + z)
    else:

        def op(y):
            return a * y - (shift(b * y, d, True) if adj else b * shift(y, d))

        if arm == "DilatedDiff":
            inv, product = factors(a, b, d, adj)
        else:
            eta = (1.4 if arm == "DilatedUnderdamped" else 2.0) * a.sqrt()
            drag = torch.exp(-eta * DT)
            v = torch.zeros_like(x)
            res = rhs
    fixed = mon is None or mon.fixed
    last = 2 if rescue else FIXED_EVAL if fixed else 64
    for k in range(1, last + 1):
        if block:
            # For unstable H/WrongSign keep the raw first step and then perform
            # one explicitly labelled direct residual correction. Never time as
            # a converged WrongSign iterative solve.
            x = x + res / K if rescue and k == 2 else M * x + f
            res = rhs - K * x
        elif arm == "DilatedDiff":
            u = (2 * x + DT * rhs) * inv
            for distance, w in product:
                u = torch.addcmul(u, w, shift(u, distance, adj))
            x = u - x
            if mon is not None:
                res = rhs - op(x)
        else:
            v = v + C * res
            x = x + C * v
            v = drag * v
            x = x + C * v
            res = rhs - op(x)
            v = v + C * res
        if mon is not None:
            mag, err = (torch.stack((x.norm(), res.norm())) / denom).tolist()
            done = k == last if fixed or rescue else err < EPS
            mon.tick(adj, k, mag, err, done, rescue)
            if done:
                return x
    if mon is None:
        return x
    raise RuntimeError("64-tick censor")


class Equilibrium(torch.autograd.Function):
    @staticmethod
    def forward(ctx, r, a, b, arm, d, regime, monitor):
        x = solve(r, a, b, arm, d, regime, False, monitor)
        ctx.save_for_backward(x, a, b)
        ctx.args = arm, d, regime, monitor
        return x

    @staticmethod
    def backward(ctx, g):
        x, a, b = ctx.saved_tensors
        arm, d, regime, mon = ctx.args
        y = solve(g, a, b, arm, d, regime, True, mon)
        grad = y.conj() * x
        db = (y.conj() * shift(x, d)).real if arm in WAVES[1:] else grad.imag
        return y, -grad.real, db, None, None, None, None


class Block(nn.Module):
    def __init__(self, d):
        super().__init__()
        self.d = d
        self.norm = nn.LayerNorm(D)
        self.qkv = nn.Linear(D, 3 * D)
        self.mix = nn.Linear(D, D)
        self.coef = nn.Linear(D, D)
        self.out = nn.Linear(D, D)

    def forward(self, x, arm, regime, mon, diag):
        h = self.norm(x)
        n, t, _ = x.shape
        q, k, v = self.qkv(h).view(n, t, 3, 4, 32).permute(2, 0, 3, 1, 4).unbind()
        context = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        r = self.mix(h + context.transpose(1, 2).reshape_as(h))
        a, b = self.coef(h).tanh().chunk(2, -1)
        a = (1 + 0.05 * a[:, :1]).expand_as(b)
        b = a * (1.55 + 0.95 * b) if regime == "H" else 0.19 + 0.07 * b
        if diag is not None:
            ratio = b / a
            data = dict(
                a=a.mean().item(),
                b=b.mean().item(),
                ratio=ratio.mean().item(),
                low=ratio.min().item(),
                high=ratio.max().item(),
            )
            if arm not in WAVES[1:]:
                g = gyro(arm, a, b)
                z = C * (1 + 1j * g) * torch.complex(a, b)
                rho = ((1 - z) / (1 + z)).abs()
                data.update(
                    gamma=g if isinstance(g, float) else g.mean().item(),
                    rho=rho.mean().item(),
                    rho_max=rho.max().item(),
                    noncontracting=(rho >= 1).float().mean().item(),
                )
            diag.append(data)
        r = torch.view_as_complex(r.view(n, t, -1, 2))
        sol = Equilibrium.apply(r, a, b, arm, self.d, regime, mon)
        return x + self.out(F.silu(torch.view_as_real(sol).reshape_as(h)))


class Model(nn.Module):
    def __init__(self, arm, regime):
        super().__init__()
        self.arm, self.regime = arm, regime
        self.embedding = nn.Embedding(260 if regime == "wave" else 288, D)
        self.layers = nn.ModuleList(Block(d) for d in (1, 2, 4, 8))
        self.norm = nn.LayerNorm(D)
        self.head = nn.Linear(D, 256)
        self.aux = nn.Linear(D, 2 if regime == "wave" else 32)

    def forward(self, ids, mon=None, diag=None):
        h = self.embedding(ids)
        for layer in self.layers:
            h = layer(h, self.arm, self.regime, mon, diag)
        return self.norm(h)

    def logits(self, ids):
        return self.head(self(ids))


def audit(arm, regime):
    """CPU FP64, directly differentiated recurrence, all three VJP arguments."""
    gen = torch.Generator().manual_seed(16001)
    r = torch.randn(2, 17, 3, generator=gen, dtype=torch.complex128, requires_grad=True)
    a = (
        0.95 + 0.1 * torch.rand(r.shape, generator=gen, dtype=torch.float64)
    ).requires_grad_()
    lo, width = (0.65, 1.6) if regime == "H" else (0.12, 0.14)
    b = (
        lo + width * torch.rand(r.shape, generator=gen, dtype=torch.float64)
    ).requires_grad_()
    g = torch.randn(r.shape, generator=gen, dtype=r.dtype)
    x = Equilibrium.apply(r, a, b, arm, 2, regime, Monitor())
    if arm in WAVES[1:]:
        v = []
        for i in range(17):
            v.append((r[:, i] + (b[:, i] * v[i - 2] if i >= 2 else 0)) / a[:, i])
        ref = torch.stack(v, 1)
    else:
        ref = r / torch.complex(a, b)

    def grad(z):
        return torch.autograd.grad(z, (r, a, b), g)

    errors = [float((u - v).norm() / v.norm()) for u, v in zip(grad(x), grad(ref))]
    need(max(errors) < 0.001, "VJP")
    return errors
