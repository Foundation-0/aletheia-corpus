"""Independent optimizers vectorized over seeds and initialization/supervision arms."""

import sys, itertools, json, time, hashlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from meter import t, finish
import numpy as np
from torch.nn import functional as F

cfg = json.loads(Path("prereg.json").read_text())
B, S, N = cfg["batch"], cfg["updates"], cfg["test_n"]
variants = ["prefix", "final", "curriculum", "oracle"]
seeds = cfg["seeds"]
D = "cuda"


def depth():
    prior = Path(__file__).resolve().parent.parent / "strike3_orthogonal_primitives"
    sys.path.insert(0, str(prior))
    import learned as old

    rows = []
    for seed in seeds:
        train, tests = old.data(seed, "s5", 1600, 32, N)
        old.setup(seed)
        m = old.Model("so4", 120, 120).cuda()
        opt = t.optim.AdamW(m.parameters(), lr=0.00045, fused=True)
        for offset, n in [(0, 400), (400, 1200)]:
            sched = t.optim.lr_scheduler.OneCycleLR(opt, 0.00045, total_steps=n, pct_start=0.1)
            m.train()
            for step in range(offset, offset + n):
                x, y = [a[step * 32 : (step + 1) * 32] for a in train]
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(m(x).flatten(0, 1), y.flatten())
                loss.backward()
                t.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
                opt.step()
                sched.step()
            m.eval()
            with t.no_grad():
                row = dict(seed=seed, step=offset + n, loss=loss.item(), params=old.params(m))
                for L in ("32", "128"):
                    x, y = tests[L]
                    pred = t.cat([m(a)[:, -1].argmax(1) for a in x.split(32)])
                    row[L] = int((pred == y[:, -1]).sum())
            print(row, flush=True)
            rows.append(row)
    finish(
        "depth",
        dict(
            rows=rows,
            prior_sha256={
                p: hashlib.sha256((prior / p).read_bytes()).hexdigest() for p in ("common.py", "learned.py")
            },
        ),
    )


if sys.argv[1:] == ["depth"]:
    depth()
    sys.exit()

# An ordinary Cayley transform excludes eigenvalue -1. Squaring it covers
# SO(d): take a half-angle rotation on each plane, then inverse Cayley.
full = sys.argv[1:] == ["full"]
chart = sys.argv[1:] == ["chart"]
if chart:
    variants = ["sd12", "sd50", "near", "oracle"]


def inverse_chart(R):
    I = np.eye(len(R))
    lam, V = np.linalg.eigh((R + R.T) / 2)
    regular = lam > -1 + 1e-6
    U = V[:, regular]
    c = np.sqrt((1 + lam[regular]) / 2)
    half = (U * c) @ U.T + (R - R.T) @ (U / c) @ U.T / 4
    minus = V[:, ~regular]
    for k in range(0, minus.shape[1], 2):
        a, b = minus[:, k : k + 2].T
        half += np.outer(a, b) - np.outer(b, a)
    A = np.linalg.solve(I + half, I - half)
    A = (A - A.T) / 2
    C = np.linalg.solve(I + A, I - A)
    if np.max(abs(C @ C - R)) > 1e-5:
        raise ValueError("inverse Cayley square")
    return A[np.triu_indices(len(R), 1)]


def scan(r):
    if r.shape[-3] == 1:
        return r
    end = scan(r[..., 1::2, :, :] @ r[..., ::2, :, :])
    first = t.cat((r[..., :1, :, :], r[..., 2::2, :, :] @ end[..., :-1, :, :]), -3)
    return t.stack((first, end), -3).flatten(-4, -3)


def group(v):
    p = np.array(list(itertools.permutations(range(5))))
    sign = (-1) ** sum((p[:, i] > p[:, j]).astype(int) for i in range(5) for j in range(i + 1, 5))
    if v == 60:
        p, sign = p[sign == 1], sign[sign == 1]
    idx = {tuple(a): i for i, a in enumerate(p)}
    mul = np.array([[idx[tuple(a[b])] for b in p] for a in p])
    q = np.linalg.qr(np.eye(5)[:, :4] - np.eye(5)[:, 4:])[0]
    std = q.T @ np.eye(5)[p].transpose(0, 2, 1) @ q

    def words(n, L, offset):
        X = np.stack(
            [np.random.default_rng(seed * 10000 + offset).integers(v, size=(n, L)) for seed in seeds]
        )
        Y = np.empty_like(X)
        state = np.zeros((3, n), int)
        for i in range(L):
            state = mul[X[:, :, i], state]
            Y[:, :, i] = state
        return tuple(t.tensor(a, device=D) for a in (X, Y))

    return std, sign, t.tensor(mul, device=D), words(S * B, 16, 0), [words(N, L, L) for L in cfg["eval"]]


def trial(v, arm, data):
    std, sign, mul, (X, Y), tests = data
    d = 5 if arm == "SO5" else 4
    eye = t.eye(d, device=D)
    base = np.broadcast_to(np.eye(d), (4, 3, v, d, d)).copy()
    base[3, :, :, :4, :4] = std
    if d == 5:
        base[3, :, :, 4, 4] = sign
    if arm == "SO4":
        base[3, :, :, 3, :] *= sign[:, None]
    base = t.tensor(base, dtype=t.float, device=D)
    # O4 = H^bit Cayley(A) R0, with R0 in SO4 also at oracle init.
    if arm == "O4":
        base[3, :, :, 3, :] *= t.tensor(sign, device=D)[:, None]
    i, j = t.triu_indices(d, d, 1)
    E = t.eye(d * d)[i * d + j].view(-1, d, d)
    skew = (E - E.mT).flatten(1).to(D)
    proj = t.tensor(
        np.linalg.qr(np.random.default_rng(1).normal(size=(10, 10)))[0], device=D, dtype=t.float
    )

    def normal(n):
        return t.stack(
            [t.randn(v, n, generator=t.Generator().manual_seed(seed + 100 * n)) for seed in seeds]
        ).to(D)

    z = normal(10) * 0.12
    oracle = t.zeros_like(z)
    if arm == "O4":
        oracle[:] = t.tensor(sign, device=D)[:, None] * proj[:, 6]
    if chart:
        inverses = np.stack([inverse_chart(r) for r in base[3, 0].double().cpu().numpy()])
        oracle += t.tensor(inverses, device=D, dtype=t.float) @ proj[:, : len(i)].T
        codes = t.nn.Parameter(t.stack((z, z * (0.5 / 0.12), oracle + z * 0.25, oracle)))
    else:
        codes = t.nn.Parameter(t.stack((z, z, z, oracle)))
    W = t.nn.Parameter((normal(16) * 0.12).repeat(4, 1, 1, 1))
    if full:
        W = t.nn.Parameter(F.pad(W.detach().unflatten(-1, (4, 4)), (0, 1, 0, 1)).flatten(-2))
    opt = t.optim.Adam([codes, W], lr=0.03, fused=True)
    # Scale optimizer steps by arm after Adam normalization.
    rate = t.tensor([0.01, 0.01, 0.01, 0.0003], device=D)[:, None, None, None] / 0.03
    if chart:
        rate.fill_(0.003 / 0.03)
    seedrow = t.arange(3, device=D)[:, None, None]

    def matrices():
        a = codes @ proj
        A = (a[..., : len(i)] @ skew).view(4, 3, v, d, d)
        R = t.linalg.solve_ex(eye + A, eye - A)[0]
        R = R @ R if chart else R @ base
        if arm == "O4":
            g = a[..., 6]
            s = t.where(g >= 0, 1.0, -1.0) + (g - g.detach())
            R = t.cat((R[..., :3, :], R[..., 3:, :] * s[..., None, None]), -2)
        return R

    def logits(r, k):
        features = r.flatten(-2) if full else r[..., :4, :4].flatten(-2)
        return (features.flatten(2, -2) @ W[k].mT).view(*features.shape[:-1], v)

    @t.no_grad()
    def evaluate(step):
        R = matrices()
        # All pairs, including the identity.
        error = (
            (R[:, :, :, None] @ R[:, :, None, :] - R[:, :, mul])
            .square()
            .sum((-1, -2))
            .mean((-1, -2))
            .sqrt()
        )
        det = t.linalg.det(R)
        bad = (det.sign() != t.tensor(sign, device=D) if arm == "O4" else det < 0).sum(-1)
        stats = dict(
            step=step,
            law_rms=error.tolist(),
            parity_errors=bad.tolist(),
            orth_max=float((R.mT @ R - eye).abs().max()),
            det_abs_err=float((det.abs() - 1).abs().max()),
        )
        for x, y in tests:
            counts = t.zeros(4, 3, device=D, dtype=t.long)
            nearest = t.zeros(3, device=D, dtype=t.long)
            for a, b in zip(x.split(128, 1), y.split(128, 1)):
                r = R[:, seedrow, a]
                while r.shape[-3] > 1:
                    r = r[..., 1::2, :, :] @ r[..., ::2, :, :]
                r = r.squeeze(-3)
                counts += (logits(r, slice(None)).argmax(-1) == b[None, :, :, -1]).sum(-1)
                if step == 0:
                    nearest += ((r[3].flatten(-2) @ R[3].flatten(-2).mT).argmax(-1) == b[:, :, -1]).sum(-1)
            stats[str(x.shape[-1])] = counts.tolist()
            if step == 0:
                stats["oracle_template_" + str(x.shape[-1])] = nearest.tolist()
        print(v, arm, step, stats["16"], stats["64"], time.monotonic(), flush=True)
        return stats

    out = dict(
        v=v,
        arm=arm,
        variants=variants,
        trainable_per_model=(10 + W.shape[-1]) * v,
        history=[evaluate(0)],
        trace=[],
    )
    t.cuda.synchronize()
    start = time.monotonic_ns()
    for step in range(S):
        x, y = X[:, step * B : (step + 1) * B], Y[:, step * B : (step + 1) * B]
        R = matrices()
        r = scan(R[:, seedrow, x])
        L = min(16, 2 ** (step // 200))
        # Mean over supervised positions separately for each independent model.
        pred = logits(r, slice(None))
        ce = F.cross_entropy(
            pred.flatten(0, -2), y.expand(4, -1, -1, -1).reshape(-1), reduction="none"
        ).view(4, 3, B, 16)
        loss = t.stack(
            [ce[0].mean((1, 2)), ce[1, :, :, -1].mean(1), ce[2, :, :, :L].mean((1, 2)), ce[3].mean((1, 2))]
        )
        if chart:
            loss = ce.mean((2, 3))
        opt.zero_grad(set_to_none=True)
        loss.sum().backward()
        if step in (0, 399, S - 1):
            out["trace"].append(
                dict(
                    update=step + 1,
                    ce=loss.detach().tolist(),
                    code_grad_norm=codes.grad.norm(dim=(-1, -2)).tolist(),
                    head_grad_norm=W.grad.norm(dim=(-1, -2)).tolist(),
                )
            )
        prev = codes.detach().clone()
        opt.step()
        with t.no_grad():
            codes.copy_(prev + rate * (codes - prev))
        if step + 1 in (400, S):
            out["history"].append(evaluate(step + 1))
    out["train_and_eval_ns"] = time.monotonic_ns() - start
    return out


name = "full" if full else "chart" if chart else "scan"
rows = []
for v in (60, 120):
    data = group(v)
    for arm in ("SO5",) if full else ("SO4", "O4", "SO5"):
        rows.append(trial(v, arm, data))
        Path(name + ".partial").write_text(json.dumps(rows, allow_nan=False))
finish(
    name,
    dict(
        prereg_sha256=hashlib.sha256(
            Path("full_plan.json" if full else "followup.json" if chart else "prereg.json").read_bytes()
        ).hexdigest(),
        cells=rows,
    ),
)
Path(name + ".partial").unlink()
