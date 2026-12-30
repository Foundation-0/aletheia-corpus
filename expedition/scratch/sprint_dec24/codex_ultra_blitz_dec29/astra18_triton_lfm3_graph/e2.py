"""True residual stopping for the paired and spatial skew operators."""

import math, gc, torch
from torch import nn
from torch.nn import functional as F
from training import configure, fit, tensor_sha, scores
from protocol import SEEDS, TWO, T, A16, read, need, C


def spatial(x):
    return 0.5 * (F.pad(x[..., :-1], (1, 0)) - F.pad(x[..., 1:], (0, 1)))


def basis(n=128):
    # Q[j,k] = i^j * normalized sine((j+1)(k+1) pi / (n+1))
    j = torch.arange(n, dtype=torch.float64)
    theta = (j + 1) * (math.pi / (n + 1))
    q = (
        torch.exp(0.5j * math.pi * j[:, None])
        * torch.sin(torch.outer(j + 1, theta))
        * math.sqrt(2 / (n + 1))
    )
    return q.to(torch.complex64), -theta.cos().float()


def gamma(a, b):
    q = C * C * (a.square() + b.square())
    u = 1 + q.reciprocal()
    return -b * u / (a + torch.sqrt(a.square() + b.square() * u))


def solve(r, a, b, arm, adj, mon, q, lam):
    coupled = arm.startswith("C-")
    direction = "adjoint" if adj else "forward"
    b = -b if adj else b
    if coupled:
        rhs = r.to(torch.complex64) @ q.conj()
        w = b * lam
    else:
        rhs, w = r, b

    def physical(x):
        return (x @ q.T).real if coupled else x

    if arm in (TWO[2], "C-Direct"):
        x = rhs * torch.complex(a.expand_as(w), -w) / (a.square() + w.square())
        if mon is not None:
            mon[direction].append([0, None])
        return physical(x)
    tol = 1e-6 if arm in (TWO[1], TWO[5]) else 1e-4
    K = torch.complex(a.expand_as(w), w)
    pre = 1 if arm in (TWO[0], TWO[4]) else 1 + 1j * gamma(a, w)
    z = C * pre * K
    M = (1 - z) / (1 + z)
    f = (2 * C) * pre * rhs / (1 + z)
    norm = r.norm().clamp_min(1e-30)
    x = torch.zeros_like(rhs)
    for k in range(1, 65):
        x = M * x + f
        err = ((rhs - K * x).norm() / norm).item()
        if err < tol:
            out = physical(x)
            if coupled:
                err = ((r - a * out - b * spatial(out)).norm() / norm).item()
                if err >= tol:
                    continue
            if mon is not None:
                mon[direction].append([k, err])
            return out
    raise RuntimeError((arm, direction, err))


class Implicit(torch.autograd.Function):
    @staticmethod
    def forward(ctx, r, a, b, arm, mon, q, lam):
        x = solve(r, a, b, arm, False, mon, q, lam)
        ctx.save_for_backward(x, a, b, q, lam)
        ctx.args = arm, mon
        return x

    @staticmethod
    def backward(ctx, g):
        x, a, b, q, lam = ctx.saved_tensors
        arm, mon = ctx.args
        y = solve(g, a, b, arm, True, mon, q, lam)
        if arm.startswith("H-"):
            prod = y.conj() * x
            da, db = -prod.real, prod.imag
        else:
            da = -(y * x).sum(-1, keepdim=True)
            db = -(y * spatial(x)).sum(-1, keepdim=True)
        return y, da, db, None, None, None, None


class Block(nn.Module):
    def __init__(self):
        super().__init__()
        self.norm = nn.LayerNorm(128)
        self.qkv = nn.Linear(128, 384)
        self.mix = nn.Linear(128, 128)
        self.coef = nn.Linear(128, 128)
        self.out = nn.Linear(128, 128)

    def forward(self, x, arm, mon, Q, lam, diag):
        h = self.norm(x)
        n, t, _ = x.shape
        q, k, v = self.qkv(h).view(n, t, 3, 4, 32).permute(2, 0, 3, 1, 4).unbind()
        context = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        r = self.mix(h + context.transpose(1, 2).reshape_as(h))
        a, b = self.coef(h).tanh().chunk(2, -1)
        a = (1 + 0.05 * a[:, :1]).expand_as(b)
        coupled = arm.startswith("C-")
        if coupled:
            a = a.mean(-1, keepdim=True)
            b = a * (1.63 + 0.2 * b.mean(-1, keepdim=True))
        else:
            b = a * (1.55 + 0.95 * b)
            r = torch.view_as_complex(r.view(n, t, 64, 2))
        if diag is not None:
            w = b * lam if coupled else b
            opt = gamma(a, w)
            diag.append(
                [
                    (b / a).mean().item(),
                    opt.abs().mean().item(),
                    opt.min().item(),
                    opt.max().item(),
                ]
            )
        sol = Implicit.apply(r, a, b, arm, mon, Q, lam)
        if not coupled:
            sol = torch.view_as_real(sol).reshape_as(h)
        return x + self.out(F.silu(sol))


def monitor():
    return dict(forward=[], adjoint=[])


class Model(nn.Module):
    def __init__(self, arm):
        super().__init__()
        self.arm = arm
        self.mon = monitor()
        self.embedding = nn.Embedding(288, 128)
        self.layers = nn.ModuleList(Block() for _ in range(4))
        self.norm = nn.LayerNorm(128)
        self.head = nn.Linear(128, 256)
        self.aux = nn.Linear(128, 32)
        q, lam = basis()
        self.register_buffer("q", q)
        self.register_buffer("lam", lam)

    def forward(self, ids, diag=None):
        h = self.embedding(ids)
        for layer in self.layers:
            h = layer(h, self.arm, self.mon, self.q, self.lam, diag)
        return self.norm(h)


def data(seed):
    vals = {
        k: torch.tensor([list(bytes.fromhex(h)) for _, _, h in rows])
        for k, rows in read(A16 / "windows.json").items()
        if k.startswith("wiki")
    }
    gen = torch.Generator().manual_seed(seed + 10000)

    def osc(n, t):
        z = (
            torch.randint(32, (n, 1), generator=gen)
            + (2 * torch.randint(8, (n, 1), generator=gen) + 1) * torch.arange(t + 1)
        ) % 32
        return z[:, :-1] + 256, z[:, 1:]

    order = torch.cat([torch.randperm(2048, generator=gen) for _ in range(4)])
    vals["train"] = vals["wiki_train"][order]
    vals["ox"], vals["oy"] = osc(8192, 64)
    for t in T[:3]:
        vals["x" + str(t)], vals["y" + str(t)] = osc(512, t)
    return {k: v.cuda() for k, v in vals.items()}, tensor_sha(
        vals[k] for k in sorted(vals)
    )


@torch.no_grad()
def evaluate(net, vals, diag):
    result = {}
    for t in T[:3]:
        ids = vals["wiki_test" + (str(t) if t > 64 else "")]
        for typ, x, y, head in [
            ("wiki", ids[:, :-1], ids[:, 1:], net.head),
            ("osc", vals[f"x{t}"], vals[f"y{t}"], net.aux),
        ]:
            losses = []
            for u, v in zip(x.split(32), y.split(32)):
                h = net(u, diag if diag is not None and not diag else None)
                losses += scores(head(h), v)
            result[typ + str(t)] = losses
    return result


def study(board, p):
    configure()
    out = []
    for idx, seed in enumerate(SEEDS):
        vals, pin = data(seed)

        def objective(net, i):
            s = slice(16 * i, 16 * (i + 1))
            ids = vals["train"][s]
            h = net(torch.cat((ids[:, :-1], vals["ox"][s])))
            return [
                F.cross_entropy(net.head(h[:16]).flatten(0, 1), ids[:, 1:].reshape(-1)),
                F.cross_entropy(net.aux(h[16:]).flatten(0, 1), vals["oy"][s].flatten()),
            ]

        for arm in TWO[idx:] + TWO[:idx]:
            key = f"{seed}/{arm}"
            net, row = fit(board, key, seed, Model, arm, objective, 512)
            row.update(data=pin, train=net.mon, diag=[])
            net.mon = monitor()
            row.update(test=evaluate(net, vals, row["diag"]), eval=net.mon)
            net.mon = None
            net.arm = "C-Direct" if arm.startswith("C-") else TWO[2]
            row.update(rescore=evaluate(net, vals, None))
            out.append(row)
            m = board.meters[key]
            print(
                key,
                m["s"] * 1000 / 512,
                m["units"] / m["j"],
                sum(x[0] for v in row["train"].values() for x in v),
                [round(sum(v) / len(v), 6) for v in row["test"].values()],
            )
            del net
            gc.collect()
            torch.cuda.empty_cache()
    return out
