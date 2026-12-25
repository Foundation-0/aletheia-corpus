#!/usr/bin/env python3
"""LPI-345. No model, files or network needed for the default CPU oracle (NumPy).
--live-l6 also checks the sibling L6 CPU source on initialized weights (PyTorch).
"""

import os

os.environ["CUDA_VISIBLE_DEVICES"] = ""
for variable in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[variable] = "1"
import itertools
import math
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np

np.seterr(all="raise")
checks = 0
groups = 0


def require(condition, label):
    global checks
    if not condition:
        raise ArithmeticError(label)
    checks += 1


def equal(actual, expected, label):
    require(np.array_equal(actual, expected), label)


def near(actual, expected, label, tol=2e-12):
    a, b = np.asarray(actual), np.asarray(expected)
    require(
        a.shape == b.shape
        and np.isfinite(a).all()
        and np.isfinite(b).all()
        and np.max(np.abs(a - b)) <= tol,
        label,
    )


def passed(label):
    global groups
    groups += 1
    print("PASS", label)


def rat(rows):
    return np.vectorize(F, otypes=[object])(np.array(rows, dtype=object))


def eye(n):
    return rat(np.eye(n, dtype=int))


def op(x):
    return np.linalg.norm(x, 2)


def quant(x, step, lo, hi):
    return min(hi, max(lo, round(x / step))) * step


def contraction():
    # Exact support of a scalar error ball, with both signs and aligned errors.
    for r in (F(0), F(3, 4), F(-3, 4), F(1), F(5, 4)):
        q = abs(r)
        for delta in (F(1, 254), F(1, 65536)):
            for n in range(1, 7):
                reachable = [F(1, 8)]
                for _ in range(n):
                    reachable = [r * x + s * delta for x in reachable for s in (-1, 1)]
                bound = q**n / 8 + delta * sum(q**j for j in range(n))
                equal(max(map(abs, reachable)), bound, "finite sharp ISS")
    for radius in (F(1, 4), F(1, 16)):
        for delta in (radius / 8, radius / 4, radius / 2):
            equal(3 * radius / 4 + delta <= radius, delta <= radius / 4, "minimax seam")
    for step, lo, hi in ((F(1, 127), -127, 127), (F(1, 32768), -32768, 32767)):
        for j in range(-201, 202):
            x = step * F(j, 4)
            require(abs(quant(x, step, lo, hi) - x) <= step / 2, "RNE")
        for code in range(-30, 31):
            z = quant(step * code * F(3, 4), step, lo, hi)
            equal(z == code * step, abs(code) <= 2, "grid sticking including even tie")
        equal(quant(step * F(1, 2), step, lo, hi), 0, "half-to-even")
    equal(F(1) - quant(F(1), F(1, 32768), -32768, 32767), F(1, 32768), "+pole")
    # W8A8 with nonzero cross term, no clipping.
    w, x = F(7, 13), F(4, 7)
    dw, dx = (quant(z, F(1, 127), -127, 127) - z for z in (w, x))
    equal((w + dw) * (x + dx) - w * x, w * dx + dw * x + dw * dx, "interaction")
    require(dw * dx != 0, "dropped interaction")
    # Clock, Lyapunov and energy mutants.
    equal(F(2) * F(1, 4), F(1, 2), "contracting return can first expand")
    equal(F(1, 4) + 2 * F(3, 4), F(7, 4), "q=1/4 frozen; derivative of x/4+3x²/4 at 1")
    for q in (F(1, 2), F(-1, 2)):
        x0 = F(0)
        stored = x0
        err = F(0)
        for b in (F(3, 7), F(1, 5), F(-2, 7), F(1, 6)):
            x0 = q * x0 + b
            raw = q * stored + b + q * err
            stored = quant(raw, F(1, 127), -127, 127)
            err = raw - stored
            equal(stored - x0, -err, "transported residue")
    # A ball invariant over a K-step product need not survive inside the block.
    x = F(1, 8)
    for gain in (F(2), F(1, 4)):
        x = gain * x + F(1, 32)
    equal(x, F(13, 128), "ordered disturbance weights")
    require(x < F(1, 8) and 2 * F(1, 8) + F(1, 32) > F(1, 8), "interior violation")
    # Fresh scalar sufficient weight-noise test, including worst aligned sign.
    equal(
        max(abs(F(3, 4) + s * F(1, 4)) for s in (-1, 1)), 1, "multiplicative threshold"
    )
    # RNE cancellation: transported and unchanged residues differ already at step two.
    step = F(1, 127)
    first = step * F(2, 5)
    equal(quant(first, step, -127, 127), 0, "start sub-cell")
    equal(quant(first + step * F(1, 5), step, -127, 127), step, "unchanged residue")
    equal(quant(first / 2 + step * F(1, 5), step, -127, 127), 0, "transported residue")
    passed("A1 sharp error tube, W8/Q15 endpoints, grid lock and transported residue")


def sphere():
    # In a fixed stereographic chart. Check all grid pairs, both poles and cap limit.
    def hopf(z):
        return np.array([2 * z.real, 2 * z.imag, 1 - abs(z) ** 2]) / (1 + abs(z) ** 2)

    r = 0.5
    z = [0j, 0.25j, -0.5, 0.6 + 0.8j, 1j, 1 + 0j, (1 - 1e-6) * 1j]
    for a, b in itertools.combinations(z, 2):
        factor = r * math.sqrt(
            (1 + abs(a) ** 2)
            * (1 + abs(b) ** 2)
            / ((1 + abs(r * a) ** 2) * (1 + abs(r * b) ** 2))
        )
        near(
            np.linalg.norm(hopf(r * 1j * a) - hopf(r * 1j * b)),
            factor * np.linalg.norm(hopf(a) - hopf(b)),
            "Hopf chord",
        )
        require(factor <= 0.8 + 1e-14, "cap Lipschitz")
    require(
        np.linalg.norm(hopf(r * 1j) - hopf(r * (1 - 1e-6) * 1j))
        / np.linalg.norm(hopf(1j) - hopf((1 - 1e-6) * 1j))
        > 0.79999,
        "cap sharp",
    )
    require(
        np.linalg.norm(hopf(1.5) - hopf(-1.5)) > np.linalg.norm(hopf(3) - hopf(-3)),
        "south expansion",
    )
    # Tangency to radius-3/5 ball around (4/5,3/5), hemisphere z>=0.
    clean = rat([F(4, 5), F(3, 5)])
    tangent = rat([F(4, 5), 0])
    equal((clean - tangent) @ (clean - tangent), F(9, 25), "angular radius")
    require((clean - rat([0, F(61, 100)]))[1] < 0, "cap escape")
    rotation = np.array([[0.6, -0.8], [0.8, 0.6]])
    near(rotation.T @ rotation, np.eye(2), "isometric null")
    near(np.linalg.det(rotation), 1.0, "symplectic in 2D")
    near(op(rotation), 1.0, "no strict symplectic contraction")
    # A partial polar factor bounds step norm, but admits concentrated outputs.
    U, _, Vh = np.linalg.svd(np.diag([4.0, 1.0, 0.5]))
    near(op(U @ Vh), 1.0, "polar")
    near(np.max(abs(U @ Vh @ np.eye(3)[0])) * math.sqrt(3), math.sqrt(3), "crest")
    passed("A2 fixed-field cap q=4/5, sharp normalized noise 3/5, south expansion")


def scale_leak():
    c = 1 + F(1, 2**22)

    def w8(row, suffix_peak):
        return quant(row[1], c * max(*row, suffix_peak) / 127, -127, 127)

    p = (F(3, 5), F(4, 5), F(0))
    equal(w8(p, F(4, 5)), F(4, 5) * c, "W8 prefix")
    equal(w8(p, 1), F(102, 127) * c, "W8 changed prefix")

    def pow2(x, suffix):
        scale = F(1, 32768)
        while max(x, suffix) > scale * F(32767, 32768):
            scale *= 2
        return quant(x, scale / 32768, -32768, 32767)

    a = quant(p[0], F(1, 16384), -32768, 32767) / 4
    equal(a, F(4915, 32768), "Q2.14 sphere then exact dot")
    equal(pow2(a, F(1, 4)), a, "Q15 small suffix")
    equal(pow2(a, F(5, 4)), F(4916, 32768), "Q15 large suffix")
    for eps in (-F(1, 100), F(1, 100)):
        equal(pow2(a, F(5, 4) + eps), pow2(a, F(5, 4)), "locally flat leak")
    equal([pow2(a, 0) for _ in range(2)], [a, a], "row scale")
    passed("A3 suffix-only leak with zero clipping, Q15 prefix 4915 -> 4916 ULP")


def replay():
    R = rat([[3, -4], [4, 3]]) / 5
    x, b = rat([1, 0]), rat([F(2, 5), 0])

    def rnd(a):
        return np.array([round(i) for i in a])

    equal(R @ (x + b), R @ x + R @ b, "rotated split")
    require(not np.array_equal(rnd(R @ x), R @ rnd(x)), "rotation vs grid")
    require(
        not np.array_equal(rnd(R @ (2 * b)), rnd(R @ b) + R @ b), "translation vs grid"
    )
    H = rat([[2, 1], [1, 2]])
    W = rat([2, -1])
    a = F(1)
    for gamma in (F(0), F(1, 2), F(1)):
        Z = W @ (H + gamma * eye(2)) @ rat([[3, -1], [-1, 3]]) / 8
        equal(Z @ (H + eye(2)), W @ (H + gamma * eye(2)), "normal equation")

        def cost(z, gamma=gamma):
            d = z - W
            b0 = z - gamma * W
            return d @ H @ d + a * (b0 @ b0)

        for d in (rat([1, 2]), rat([-3, 5])):
            equal(cost(Z + d) - cost(Z), d @ (H + eye(2)) @ d, "ridge excess")
    # Reversible two-state chains, enumerated joint law, no Monte Carlo.
    for mu, nu in ((F(1, 2), F(0)), (F(1, 2), F(1, 2)), (F(1), F(1)), (F(0), F(1))):
        for r in (F(-1, 2), F(1, 2)):

            def G(t, r=r):
                return 1 + r * r + 2 * r * t

            opt = G(nu) / G(mu)
            if mu == F(1, 2) and nu == 0:
                equal(opt, F(5, 7) if r > 0 else F(5, 3), "phase-specific optimum")
            if mu == nu:
                equal(opt, 1, "matched autocorrelation")

            def risk(a, mu=mu, nu=nu, G=G):
                return (G(mu) * a * a + G(nu)) / (1 + a) ** 2

            for a in (F(0), F(1), opt, F(9, 4)):
                exact = F(0)
                for w0, w1, e0, e1 in itertools.product([-1, 1], repeat=4):
                    prob = (1 + mu * w0 * w1) * (1 + nu * e0 * e1) / 16
                    y = r * (w0 + e0) + (w1 + e1)
                    exact += prob * (y / (1 + a) - (r * w0 + w1)) ** 2
                equal(exact, risk(a), "enumerated Markov replay")
                equal(
                    exact - risk(opt),
                    G(mu) * (a - opt) ** 2 / ((1 + a) ** 2 * (1 + opt)),
                    "excess",
                )
    for phase in (0, 0.64, math.pi):
        g = (0.5 * np.exp(1j * phase)) ** np.arange(80)
        for t in (-0.5, 0.0, 0.5, 1.0):
            cov = t ** np.abs(np.subtract.outer(np.arange(80), np.arange(80)))
            near(
                g @ cov @ g.conj(),
                (1 - 0.25 * t * t) / (0.75 * (1 - t * math.cos(phase) + 0.25 * t * t)),
                "infinite lag",
            )
    passed("A4/E1 rotated bias, ridge replay optimum 5/7 vs 5/3, matched 1")


def live_l6():
    """Extra integration test. Import only CPU paths of the read-only sibling model."""
    root = Path(__file__).resolve().parent
    for name in ("XDG_CACHE_HOME", "TRITON_CACHE_DIR", "TORCHINDUCTOR_CACHE_DIR"):
        os.environ[name] = str(root / ".cache")
    os.environ["TMPDIR"] = str(root)
    sys.path.insert(0, str(root.parent / "crystalspinor_v0"))
    import run_stage2b_rtx3080 as stage
    import torch
    from crystalspinor_l6_split import CrystalSpinorL6

    torch.set_num_threads(1)
    torch.random.default_generator.manual_seed(101)
    net = CrystalSpinorL6().eval()
    require(all(p.device.type == "cpu" for p in net.parameters()), "CPU model")
    require(sum(p.numel() for p in net.parameters()) == 813700, "L6 size")
    ids = torch.arange(24).reshape(1, 24)
    alt = ids.clone()
    alt[:, 6:] += 73
    anchor = net.embed(ids).detach().requires_grad_(True)
    s = anchor
    for _ in range(4):
        s = net.refine(s, anchor)
    logits = net.readout(s)
    maximum, active = 0.0, 0
    for t in range(23):
        coeff = torch.sin(torch.arange(256, dtype=logits.dtype) + t)
        (grad,) = torch.autograd.grad(
            (logits[:, t] * coeff).sum(), anchor, retain_graph=t < 22
        )
        require(bool(torch.isfinite(grad).all()), "live gradient")
        maximum = max(maximum, grad[:, t + 1 :].abs().max().item())
        active += int(grad[:, t].abs().max().item() > 0)
    require(maximum == 0 and active == 23, "live FP32 causality")
    print("LIVE CPU seed=101 K=4 T=24 FP32 23 active VJPs max_future_grad=0")

    @torch.no_grad()
    def run(batch, name, schedule):
        p = stage.Precision(name)

        def linear(module, x, *, weight=None):
            if schedule == "archive":
                return p.linear(module, x, weight=weight)
            # Same GEMM shape and archived weights. Change only activation scale axes.
            if module not in p.weights:
                p.linear(module, x, weight=weight)
            quantized, bias = p.weights[module]
            dim = -1 if schedule == "row" else None
            if name == "w8a8":
                peak = x.abs().amax(dim=dim, keepdim=True)
                step = torch.where(peak > 0, (peak / 127) * (1 + 2**-22), 1)
                tmp = (x / step).round().clamp(-127, 127) * step
                return torch.nn.functional.linear(tmp, quantized, bias)
            tmp = stage.model.pow2_q115(x, dim)[0]
            raw = torch.nn.functional.linear(tmp, quantized, bias)
            return stage.model.pow2_q115(raw, dim)[0]

        mode = stage.MODES[name]
        a = net.embed(batch, p.boundary)
        work = a
        for _ in range(4):
            work = net.refine(
                work, a, linear, p.boundary, mode=mode, audit=p.audit if mode else None
            )
        ans = net.readout(work, None, linear, p.boundary)
        require(bool(torch.isfinite(ans).all()), "finite live output")
        return ans

    for name in ("fp32", "w8a8", "q115_nearest"):
        a, b = [run(batch, name, "archive") for batch in (ids, alt)]
        delta = (a - b)[:, :6]
        nz = delta.count_nonzero().item()
        flips = int((a[:, :6].argmax(-1) != b[:, :6].argmax(-1)).sum().item())
        require(
            (nz == 0) == (name == "fp32"), "archived scale suffix sensitivity " + name
        )
        if name != "fp32":
            for batch, ref in ((ids, a), (alt, b)):
                require(
                    torch.equal(run(batch, name, "global"), ref), "global reproduction"
                )
            fix, fix_alt = [run(batch, name, "row") for batch in (ids, alt)]
            require(torch.equal(fix[:, :6], fix_alt[:, :6]), "row suffix")
            require(not torch.equal(fix[:, 6:], fix_alt[:, 6:]), "nontrivial suffix")
            # Change the other sample, retaining all of row zero.
            duo = torch.cat((ids, ids))
            mixed = torch.cat((ids, alt))
            require(
                torch.equal(run(duo, name, "row")[0], run(mixed, name, "row")[0]),
                "batch isolation",
            )
        print(
            f"LIVE {name} archived changed={nz}/1536 max={delta.abs().max().item():.10g}"
            f" winner_flips={flips}/6"
            + (" row_scale_changed=0/1536 batch_changed=0" if name != "fp32" else "")
        )
    require(not torch.cuda.is_initialized(), "CUDA context")
    passed("LIVE L6 suffix and row-scale control, untrained fixture")


def adj(a):
    return a.conj().T


def outer(a, b):
    return np.outer(a, b.conj())


def ident(a):
    return eye(len(a)) if a.dtype == object else np.eye(len(a))


def factor(u, beta):
    return ident(u) - beta * outer(u, u)


def wy(pairs):
    # Written product, packed by upper triangular extension, also for singular factors.
    u0 = pairs[0][0]
    dt = object if u0.dtype == object else np.complex128
    V = np.zeros((len(u0), 0), dtype=dt)
    T = np.zeros((0, 0), dtype=dt)
    for j, (u, b) in enumerate(pairs):
        tmp = np.zeros((j + 1, j + 1), dtype=dt)
        tmp[:j, :j] = T
        tmp[:j, j] = -b * (T @ (adj(V) @ u))
        tmp[j, j] = b
        V, T = np.column_stack((V, u)), tmp
    return ident(u0) - V @ T @ adj(V)


def combine(later, earlier):
    L, R, B = later
    prev_l, r, b = earlier
    return L @ prev_l, r @ R, L @ b @ R + B


def apply(triple, M):
    L, R, B = triple
    return L @ M @ R + B


def balanced(u, v, s, phase=1):
    return factor(v, 1 - s), factor(u, 1 - s), phase * (1 - s * s) * outer(v, u)


def pack(events):
    left = wy([(v, 1 - s) for u, v, s, z in events[::-1]])
    right = wy([(u, 1 - s) for u, v, s, z in events])
    # Each innovation is transported only by the strictly later suffix.
    bias = 0
    for i, (u, v, s, z) in enumerate(events):
        col, row = v, u
        for uu, vv, ss, _ in events[i + 1 :]:
            col = factor(vv, 1 - ss) @ col
            row = factor(uu, 1 - ss) @ row
        bias = bias + z * (1 - s * s) * outer(col, row)
    return left, right, bias


def overwrite():
    e, f = eye(2)
    u, v = rat([3, 4]) / 5, rat([5, 12]) / 13
    M = rat([[0, -1], [1, 0]])
    w = rat([4, -3]) / 5
    t = rat([12, -5]) / 13

    def sq(x):
        return np.sum(x * x)

    for g in (F(0), F(1, 3), F(1)):
        delta = g * outer(v - M @ u, u)
        equal((M + delta) @ u - v, (1 - g) * (M @ u - v), "delta rule")
        equal(sq(delta), g * g * sq(v - M @ u), "rank-one energy")
        equal(delta[0, 0] * delta[1, 1], delta[1, 0] * delta[0, 1], "rank at most one")
        additive = M + g * outer(v, u)
        equal(sq(additive - (M + delta)), g * g * sq(M @ u), "BTSP discrepancy")
        equal((M + delta) @ w, M @ w, "orthogonal key")
    P = apply(balanced(u, v, 0), M)
    equal(P @ u, v, "hard write")
    equal(P.T @ v, u, "forced adjoint")
    for c in range(-5, 6):
        N = outer(v, u) + F(c, 5) * outer(t, w)
        equal(sq(M - N), sq(M - P) + sq(P - N), "nearest feasible")
    for a, b in itertools.product((F(0), F(3, 5), F(4, 5), F(1)), repeat=2):
        g = 1 - a * b
        T = factor(e, 1 - a) @ rat([[0, 1], [1, 0]]) @ factor(e, 1 - b) + g * outer(
            e, e
        )
        G = eye(2) - T.T @ T
        equal(G[0, 0] * G[1, 1] - G[0, 1] ** 2, -((a - b) ** 2), "sharp balance mutant")
        N = apply(balanced(u, v, a), M)
        equal(apply(balanced(u, v, b), N), apply(balanced(u, v, a * b), M), "semigroup")
        equal(
            sq(N - P),
            a**4 * (v @ M @ u - 1) ** 2 + a * a * ((v @ M @ w) ** 2 + (t @ M @ u) ** 2),
            "soft distance",
        )
    one = eye(2) + outer(f - e, e)
    two = apply(balanced(e, f, 0), eye(2))
    equal(sq(one.T @ f), 2, "one-sided amplification")
    equal(sq(two.T @ f), 1, "two-sided bound")
    equal(two @ f, 0 * f, "duplicate erase")
    equal(one @ f, f, "duplicate null")
    # Exact occupancy DP, independent of the indicator proof.
    ways = [1] + [0] * 8
    for _ in range(8):
        ways = [i * ways[i] + ((17 - i) * ways[i - 1] if i else 0) for i in range(9)]
    total = 16**8
    equal(sum(ways), total, "occupancy")
    survival = F(sum(i * c for i, c in enumerate(ways)), 8 * total)
    equal(survival, 2 * (1 - F(15, 16) ** 8), "last writer")
    equal(ways[8], math.prod(range(9, 17)), "survive all")
    for k in (2, 4, 8):
        V = np.zeros((16, k))
        V[0, :] = 1
        near(op(V), math.sqrt(k), "sharp read price")
        near(op(V / math.sqrt(k)), 1.0, "scaled repair")
    passed(
        f"B1 nearest contractive overwrite, unique balance, R8 survival={survival} all={F(ways[8], total)}"
    )


def scans():
    e, f = eye(2)
    u = rat([3, 4]) / 5
    events = [(e, u, F(1, 2), 1), (u, f, F(0), -1), (f, e, F(3, 5), 1)]
    exact = [balanced(*a) for a in events]
    chain = combine(exact[2], combine(exact[1], exact[0]))
    alt = combine(combine(exact[2], exact[1]), exact[0])
    for a, b, c in zip(chain, alt, pack(events)):
        equal(a, b, "associative")
        equal(b, c, "rational WY+affine drive")
    require(not np.array_equal(chain[1], chain[1].T), "order mutant")
    require(np.any(chain[2] != 0), "lost bias")
    equal(wy([(e, 2), (f, 2)]), -eye(2), "paired true reflections")
    # Left convention GDP vs transposed L6. Decay once before the three marks.
    M = rat([[1, 2], [4, 1], [-1, 1]]) / 9
    prior = M * F(7, 8)
    S = prior.T.copy()
    terms = []
    for j, (k, _, _, _) in enumerate(events):
        b, v = F(j + 1, 4), eye(3)[j]
        prior = prior + b * outer(v - prior @ k, k)
        S = factor(k, b) @ S + b * outer(k, v)
        terms.append((k, b))
    equal(S.T, prior, "GDP transpose")
    equal(
        wy(terms),
        factor(e, F(1, 4)) @ factor(u, F(1, 2)) @ factor(f, F(3, 4)),
        "GDP WY",
    )
    G = np.random.default_rng(345)

    def unit(d):
        v = G.normal(size=d) + 1j * G.normal(size=d)
        return v / np.linalg.norm(v)

    events = [
        (unit(4), unit(3), s, np.exp(0.4j * j))
        for j, s in enumerate((0.5, 0.0, 1.0, 0.8, 0.2, 0.5, 0.4))
    ]
    M = np.zeros((3, 4), dtype=complex)
    for n, (u, v, s, z) in enumerate(events, 1):
        A, B, C = balanced(u, v, s, z)
        g = 1 - s * s
        L = np.column_stack((A, math.sqrt(g) * v))
        R = np.vstack((B, math.sqrt(g) * u.conj()))
        near(L @ adj(L), np.eye(3), "coisometry")
        near(adj(R) @ R, np.eye(4), "isometry")
        big = np.zeros((4, 5), dtype=complex)
        big[:3, :4], big[3, 4] = M, z
        M = A @ M @ B + C
        near(M, L @ big @ R, "soft dilation")
        require(op(M) <= 1 + 1e-12, "norm")
        near(M, pack(events[:n])[2], "all complex prefixes")
    m0 = outer(unit(3), unit(4))
    single = apply(pack(events), m0)
    near(single, apply(pack(events[3:]), apply(pack(events[:3]), m0)), "stream seam")
    near(single, apply(combine(pack(events[3:]), pack(events[:3])), m0), "rejoin")
    require(op(single - pack(events)[2]) > 1e-6, "lost initial state")
    phases = [(u, 1 - z) for u, _, s, z in events]
    U = wy(phases)
    near(adj(U) @ U, np.eye(4), "phase WY")
    near(np.linalg.det(U), np.prod([z for _, _, _, z in events]), "determinant")
    require(
        np.linalg.matrix_rank(np.eye(4) - wy([(x, 1) for x in np.eye(4)])) == 4,
        "rank growth",
    )
    require(
        quant(F(3, 5) + F(3, 5), F(1), -5, 5)
        != quant(quant(F(3, 5), F(1), -5, 5) + F(3, 5), F(1), -5, 5),
        "intermediate rounding",
    )
    # One exact 2x2 minor on the outer update is allowed even with rank-one terms.
    diff = apply(balanced(e, f, 0), eye(2)) - eye(2)
    equal(diff[0, 0] * diff[1, 1] - diff[0, 1] * diff[1, 0], 1, "rank two cost")
    # With frozen factors, the gain of the two-sided map is attained on a dyad.
    L, R, _ = pack(events)
    _ll, ls, lr = np.linalg.svd(L)
    rl, rs, _rr = np.linalg.svd(R)
    near(op(L @ outer(lr[0].conj(), rl[:, 0]) @ R), ls[0] * rs[0], "block gain")
    passed(
        "B2 Fraction WY, GDP transpose, complex affine prefixes, phase, chunk, rollback seam"
    )


def jacobian():
    # Exact forward differentiation of every coordinate, including both projectors,
    # gate and read. Direction parameterization traces the unit circle rationally.
    def vec(x):
        d = 1 + x * x
        return rat([1 - x * x, 2 * x]) / d, rat([-4 * x, 2 * (1 - x * x)]) / (d * d)

    def process(xs, j, leaky=False):
        M = eye(2) * 0
        dM = M.copy()
        result = []
        for t, x in enumerate(xs):
            h = int(t == j)
            u, du = vec(x)
            v, dv = vec(x + 1)
            q, dq = vec(2 * x)
            s = (1 + x) / 2
            ds = F(h, 2)
            L, R, C = balanced(u, v, s)

            def diff(z, dz, ds=ds, s=s, h=h):
                return ds * outer(z, z) + (s - 1) * h * (outer(dz, z) + outer(z, dz))

            dC = -2 * s * ds * outer(v, u) + (1 - s * s) * h * (
                outer(dv, u) + outer(v, du)
            )
            dM = diff(v, dv) @ M @ R + L @ dM @ R + L @ M @ diff(u, du) + dC
            M = L @ M @ R + C
            y = M @ q
            dy = dM @ q + M @ (2 * h * dq)
            if leaky and t + 1 < len(xs):
                y = y + xs[t + 1]
                dy = dy + int(t + 1 == j)
            result.append((y, dy))
        return np.stack([a for a, b in result]), np.stack([b for a, b in result])

    xs = [F(i, 10) for i in range(1, 7)]
    J = np.stack([process(xs, j)[1] for j in range(6)], axis=1)
    r, c = np.triu_indices(6, 1)
    equal(max(abs(J[r, c].ravel())), 0, "future gradient")
    require(np.all(J[range(6), range(6), 0] != 0) and J[-1, 0, 0] != 0, "live past")
    equal(process(xs, 2, True)[1][1, 0], 1, "future mutant")
    for j in range(6):
        eps = F(1, 10**6)
        x, y = xs.copy(), xs.copy()
        x[j] += eps
        y[j] -= eps
        a, b = process(x, -1)[0], process(y, -1)[0]
        equal(a[:j], b[:j], "suffix substitution")
        near(
            np.array((a - b) / (2 * eps), float),
            np.array(J[:, j], float),
            "central difference",
            1e-9,
        )
    passed("B3 exact 12x6 Jacobian max_future_grad=0 planted_future_grad=1")


def carrier():
    j = 1j
    k = np.array([1, j]) / math.sqrt(2)
    q = np.array([1, -j]) / math.sqrt(2)
    require(abs(k @ q) > 0.99 and abs(np.vdot(k, q)) < 1e-14, "bilinear mutant")
    V = np.array([1.0, 0.0])
    A = outer(V, k)
    require(op(A - adj(A)) > 0.1, "ket-bra not self adjoint")
    h = np.block([[np.zeros((2, 2)), A], [adj(A), np.zeros((2, 2))]])
    near(h, adj(h), "Hermitian dilation")
    require(np.linalg.matrix_rank(h) == 2, "rank cost")
    near((h @ np.r_[0.0, 0.0, k])[:2], A @ k, "read dilation")
    bank = np.zeros((2, 2), complex)
    demod = np.zeros_like(bank)
    for n, (u, v) in enumerate(((k, V), (q, k), (V, q), (q, V)), 1):
        z = np.exp(-0.73j * n)
        bank = 0.8 * bank + outer(v, z * u)
        demod = 0.8 * np.exp(-0.73j) * demod + outer(v, u)
        near(bank @ (z * k), demod @ k, "carrier sign")
        near(outer(z * v, z * u), outer(v, u), "common phase invisible")
    require(op(bank - demod) > 1e-2, "basis matters")
    near(outer(V, k) @ k, V * np.vdot(k, k), "Dirac")
    near(
        np.linalg.det(np.array([[1, 0], [math.cos(0.6), -math.sin(0.6)]])),
        -math.sin(0.6),
        "observability",
    )
    require(F(1, 2) ** 2 + 1 != F(1, 2) + 1, "same count unequal timing even real")
    # A scalar exact elimination of imaginary state, nonzero hidden initial value.
    a, b = F(3, 5), F(4, 5)
    x0, y0 = F(2, 3), F(-3, 5)
    x, y = x0, y0
    hist = []
    for n in range(1, 9):
        hist.append(x)
        x, y = a * x - b * y, b * x + a * y
        equal(
            x,
            a * hist[-1]
            - b
            * (
                a ** (n - 1) * y0
                + sum(a ** (n - 1 - i) * b * hist[i - 1] for i in range(1, n))
            ),
            "eliminated memory",
        )
    # Loss of scalar Markov property; realification null.
    require(a * x0 - b * y0 != a * x0 + b * y0, "projection ambiguity")
    z = complex(x0, y0)
    near(
        np.array([float(x), float(y)]),
        np.array([(z * (0.6 + 0.8j) ** 8).real, (z * (0.6 + 0.8j) ** 8).imag]),
        "real pair",
    )
    # Deliberate interpolation of the synthetic family to a real residual.
    for eps in (0.1, 0.01, 0.001):
        T = np.array([[0.7, -eps], [eps, 0.7]])
        z = np.array([1.0, -2.0])
        require(
            abs((np.linalg.matrix_power(T, 5) @ z)[0] - 0.7**5)
            <= 5 * eps * np.linalg.norm(z),
            "telescoping limit",
        )
    # Two representations of the SU(2) action, including sign cancellation.
    A = np.array([[0.6, 0.8j], [0.8j, 0.6]])
    near(np.linalg.det(A), 1.0, "SU determinant")
    near(adj(A) @ A, np.eye(2), "SU norm")
    near(outer(A @ k, A @ k), outer(-A @ k, -A @ k), "double cover")
    near(outer(A @ k, A @ k), A @ outer(k, k) @ adj(A), "rank-one projective action")
    # One measured quadrature is blind at exact multiples of pi.
    equal(np.linalg.matrix_rank(np.array([[1.0, 0.0], [-1.0, 0.0]])), 1, "clock alias")
    passed("B4 conjugate carrier, Hermitian rank cost, real projection and pulse null")


def decision():
    # Fisher sphere projections and omitted tail.
    r = rat([6, 3, 2]) / 7
    equal(r @ r, 1, "sqrt probability")
    gap = (r[0] - r[1]) ** 2 / 2
    equal(gap, F(9, 98), "tie radius")
    target = rat([F(9, 2), F(9, 2), 2])
    projected = target * target / (target @ target)
    equal(projected, rat([81, 81, 16]) / 178, "nearest tie")
    equal((r @ target) ** 2 / (target @ target), 1 - gap, "fidelity")
    require((r[0] - r[2]) ** 2 / 2 > gap, "runner up")
    p = rat([4, 3, 2, 1]) / 10
    for v in (rat([0, 0, 1, -2]), rat([0, 0, 0, 0]), rat([3, 1, 2, 2])):
        a = v - p @ v
        T = p[:2] @ (a[:2] ** 2)
        s, t = p[:2] @ a[:2], sum(p[2:])
        lower, u = min(a[2:]), max(a[2:])
        var = p @ (a * a)
        equal(var, T - (lower + u) * s - t * lower * u, "sharp tail secant")
        require(T + s * s / t <= var, "tail lower")
        if v[2] == 1:
            equal([T, s, var], [0, 0, F(3, 5)], "top-only blind")
    # TV, path length, categorical Fisher degeneracy, change of coordinates.
    y = np.array([0.2, 0.7, 0.1])
    x = np.array([0.6, 0.1, 0.3])
    dot = np.sqrt(x) @ np.sqrt(y)
    require(0.5 * sum(abs(x - y)) <= math.sqrt(1 - dot**2), "TV bound")
    z = np.log(x)
    w = np.log(y) - z

    def prob(t):
        e = np.exp(z + t * w)
        return e / e.sum()

    def speed(t):
        p0 = prob(t)
        return math.sqrt(p0 @ ((w - p0 @ w) ** 2))

    mid = prob(0.5)
    near(
        speed(0.5),
        np.linalg.norm(
            2 * (np.sqrt(prob(0.500001)) - np.sqrt(prob(0.499999))) / 0.000002
        ),
        "Fisher speed",
        1e-8,
    )
    require(
        sum(speed(t / 2048) for t in range(2048)) / 2048 + 1e-3 >= 2 * math.acos(dot),
        "path length sample",
    )
    near(
        mid @ (w + 3 - mid @ (w + 3)) ** 2,
        mid @ (w - mid @ w) ** 2,
        "constant logit direction",
    )
    W = rat([[1, 2], [-1, 3], [2, 0]])
    G = rat([[2, 1], [0, 1]])
    Gi = rat([[F(1, 2), F(-1, 2)], [0, 1]])
    h = rat([1, 1])
    equal(W @ Gi @ (G @ h), W @ h, "GL logits")
    require((G @ h) @ (G @ h) != h @ h, "GL residual")
    # Predictable finite remainder in an affine h map, margin with strict inequality.
    x = F(1)
    q = F(3, 4)
    equal(x - q**4 * x, (x - q * x) * sum(q**j for j in range(4)), "finite residual")
    equal(F(1, 2) - F(1, 4), F(1, 4), "tie at equality")

    # Same residual & current state, different terminal schedule or hidden carry.
    def scheduled(sign):
        states = [F(0)]
        for u in (0, 0, sign):
            states.append(states[-1] / 2 + u)
        return abs(states[2] - states[1]), int(states[-1] + F(1, 4) > 0)

    equal(scheduled(-1), (0, 0), "schedule left")
    equal(scheduled(1), (0, 1), "schedule right")
    # Box support is sharp when a pair of independent logits move oppositely.
    for margin in (F(3, 8), F(1, 2), F(5, 8)):
        gap = min(
            margin + a - b for a, b in itertools.product([F(-1, 4), F(1, 4)], repeat=2)
        )
        equal(gap > 0, margin > F(1, 2), "strict logit certificate")
    # The exact pairwise dual bound can ignore common logit shifts.
    equal((W[0] - W[1]) @ h, (W @ h)[0] - (W @ h)[1], "pairwise dual")

    # Strictly increasing transform preserves AUROC, clipping can kill all pairs.
    def auc(pos, neg):
        return sum(F(int(a > b)) + F(int(a == b), 2) for a in pos for b in neg) / (
            len(pos) * len(neg)
        )

    equal(auc([3, 4], [1, 2]), auc([9, 16], [1, 4]), "monotone")
    equal(auc([1, 1], [1, 1]), F(1, 2), "clipping")
    passed("C1 Fisher tie sin^2=9/98, hidden tail variance=3/5, GL and residual nulls")


def sampler():
    # Exhaustive tiny laws, including support holes and fractional eligibility.
    laws = [rat([i, j, 4 - i - j]) / 4 for i in range(5) for j in range(5 - i)]
    for p, q in itertools.product(laws, repeat=2):
        for gates in itertools.product((F(0), F(1, 2), F(1)), repeat=3):
            avail = q * np.array(gates, object)
            keep = np.minimum(p, avail)
            m = sum(keep)
            gap = sum(np.maximum(np.minimum(p, q) - avail, F(0)))
            equal(m, 1 - sum(abs(p - q)) / 2 - gap, "reuse")
            probs = np.array(
                [a / b if b else F(0) for a, b in zip(keep, avail)], object
            )
            require(all(0 <= a <= 1 for a in probs), "eligibility")
            fallback = (p - keep) / (1 - m) if m < 1 else 0 * p
            equal(avail * probs + (1 - m) * fallback, p, "corrected draw")
    equal(F(1, 2) + F(1, 2) ** 2, F(3, 4), "naive gate bias")

    # Equal terminal token, distinct next decision via missing carry.
    def step(carry):
        return int(carry > 0)

    require(step(1) == step(2) and step(1 - F(3, 2)) != step(2 - F(3, 2)), "cache seam")

    # Occupancy shift: each policy matches one of two equally weighted actions.
    def evaluate(policy):
        offline = F(sum(policy), 2)
        # Each correct action wins immediately, each incorrect action loses.
        return offline, policy[0]

    equal(evaluate((1, 0)), (F(1, 2), 1), "win from initial state")
    equal(evaluate((0, 1)), (F(1, 2), 0), "lose from initial state")
    passed(
        "C2 exact gated sampler 6075 laws/gates; naive 3/4 vs target 1/2, cache seam"
    )


def docks():
    Q = rat([[1, 0, 0], [0, 1, 0]])
    s = rat([1, 2])
    x = rat([1, 2, 5])
    equal(Q @ Q.T, eye(2), "wide right inverse")
    equal((x - Q.T @ s) @ (x - Q.T @ s), 25, "lost component")
    require(not np.array_equal(Q.T @ Q @ x, x), "tall miss")
    # H-norm minimum lift with non-diagonal geometry.
    H = rat([[2, 0, 1], [0, 2, 0], [1, 0, 2]])
    lift = rat([1, 2, F(-1, 2)])
    equal(Q @ lift, s, "weighted lift")
    equal((H @ lift)[2], 0, "KKT nullspace")
    for a in (-4, 0, 3):
        z = x + rat([0, 0, a])
        equal(z @ H @ z, lift @ H @ lift + (z - lift) @ H @ (z - lift), "weighted cost")
    # Rectangular least-squares counterexample for cross-SVD without whitening.
    X = rat([[10, 0], [0, 1]])
    Y = rat([1, 0])
    require(
        sum((X @ rat([0, 1]) - Y) ** 2) < sum((X @ rat([1, 0]) - Y) ** 2),
        "nonwhite SVD",
    )
    # Invariant dock and counterfactual null.
    near(op(np.array(Q, float)), 1.0, "nonexpansive")
    equal(Q @ (x + rat([0, 0, 100])), Q @ x, "blind slot")
    # Commutant restriction on paired whitened features.
    I = eye(2)
    J = np.block([[0 * I, -I], [I, 0 * I]])
    C = rat(np.diag([1, 1, -1, -1]))
    equal(J @ J, -eye(4), "complex structure")
    equal(C.T @ C, eye(4), "whitened reflection pair")
    equal((C - J @ C @ J) / 2, eye(4) * 0, "anti-linear penalty")
    equal((eye(4) - J @ J) / 2, eye(4), "linear null")
    near(np.linalg.det(np.array(C, float)), 1.0, "chirality control")
    J = np.array(J, float)
    G = np.random.default_rng(346)
    for _ in range(8):
        C = G.normal(size=(4, 4)) / 8
        P = (C - J @ C @ J) / 2
        Z = P[:2, :2] + 1j * P[2:, :2]
        u, _, vt = np.linalg.svd(Z)
        U = u @ vt
        R = np.block([[U.real, -U.imag], [U.imag, U.real]])
        near(R @ J, J @ R, "intertwining")
        near(R.T @ R, np.eye(4), "orthogonal")
        near(np.sum(C * R), np.linalg.svd(P, compute_uv=False).sum(), "polar optimum")
    passed("C3/E2 weighted transpose, chirality-preserving anti-linear cost=8 vs 0")


def views():
    # Symmetric finite positive law, gap and nuisance threshold under product views.
    def kernel(t):
        return rat([[1 + t, 1 - t], [1 - t, 1 + t]]) / 2

    for beta in (F(0), F(1, 4), F(1, 2), F(3, 4)):
        K = np.kron(kernel(F(1, 2)), kernel(beta))
        z, n = rat([1, 1, -1, -1]), rat([1, -1, 1, -1])
        for vec, ev in ((z, F(1, 2)), (n, beta), (z * n, beta / 2)):
            equal(K @ vec, ev * vec, "positive modes")
        E = np.array(K, float)
        near(np.linalg.eigvalsh(E)[-2], float(max(beta, F(1, 2))), "nuisance crossover")
        equal(sum((z - n) ** 2) / 4, 2, "nuisance error")
        equal(z @ z / 2 - z @ K @ z / 2, 1, "whitened MSE")
    for v in range(2, 9):
        for signs in itertools.product((-1, 1), repeat=v):
            # observations z * signs for equiprobable states z = +/-1
            m = F(sum(signs), v)
            M = m * m
            W = sum((x - m) ** 2 for x in signs) / (v - 1)
            equal(M - W / v, (v * M - 1) / (v - 1), "pooled whitening")
            risk = min(F(sum((x - y) ** 2 for x in signs), v) for y in (-1, 1))
            equal(risk, 2 * (1 - abs(m)), "pooled bound sharp")
            if signs == (1, 1, 1, -1, -1):
                equal(
                    [M, M - W / v, risk],
                    [F(1, 25), F(-1, 5), F(8, 5)],
                    "clipped counterexample",
                )
                equal((signs[0] - 1) ** 2, 0, "first-view")
    # Full-rank nonscalar sharpness fixture.
    X = np.array([[1, 1], [1, -1], [-1, 1], [-1, -1]], float)
    sample = np.stack([X, X, X * np.array([1, -1])], axis=1)
    m = sample.mean(1)
    mat = m.T @ m / 4
    w, d = np.linalg.eigh(mat)
    Y = m @ d @ np.diag(w**-0.5) @ d.T
    near(Y.T @ Y / 4, np.eye(2), "sharp image whitening")
    near(
        ((sample - Y[:, None, :]) ** 2).sum() / 12,
        2 * (2 - np.sqrt(w).sum()),
        "matrix equality",
    )
    passed("E3 positive-pair spectrum, clipped proxy=2 pooled=8/5 first=0")


def determinant(A):
    # Fraction-free integer elimination. Every division must be exact.
    B = [[int(x) for x in row] for row in A]
    n = len(B)
    previous = sign = 1
    for i in range(n - 1):
        k = next((k for k in range(i, n) if B[k][i]), None)
        if k is None:
            return 0
        if i != k:
            B[i], B[k] = B[k], B[i]
            sign = -sign
        pivot = B[i][i]
        for row in range(i + 1, n):
            for j in range(i + 1, n):
                x = B[row][j] * pivot - B[row][i] * B[i][j]
                B[row][j], rem = divmod(x, previous)
                if rem:
                    raise ArithmeticError("Bareiss remainder")
        previous = pivot
    return sign * B[-1][-1]


def board():
    equal([1282 - 1266, 1282 - 771], [16, 2 * 16**2 - 1], "net counts")
    equal(F(72, 90), F(4, 5), "arena")
    equal(F("77.5") - F("63.3"), F("14.2"), "different opponent")
    for n, expected in ((6, [961, 452]), (8, [782, 915])):
        T = np.diag(np.ones(n - 1, dtype=int), 1)
        T = T + T.T
        I = np.eye(n, dtype=int)
        A = np.kron(T, I) + np.kron(I, T)
        D = np.kron(T, T)
        H = 4 * A + D - 20 * np.eye(n * n, dtype=int)
        N, J = 4 * n * (n - 1), 4 * (n - 1) ** 2
        equal(
            [np.sum(A * A), np.sum(D * D), np.sum(A * D)], [N, J, 0], "offset weights"
        )
        equal(A @ D, D @ A, "zero boundary joint basis")
        for k in range(4):
            perm = np.rot90(np.arange(n * n).reshape(n, n), k)
            for p in (perm.ravel(), perm.T.ravel()):
                equal(H[np.ix_(p, p)], H, "D4")
        # Determinants over the integers. Residues are compact output witnesses.
        m = n * (n + 1) // 2
        idx = np.triu_indices(n)
        x = np.zeros(n * n, dtype=object)
        x[0] = 1
        cols = []
        for _ in range(m):
            cols.append(x.reshape(n, n)[idx])
            x = H @ x
        b = A[:, 0].reshape(n, n)[idx]
        d = determinant(np.stack(cols, axis=1))
        r = determinant(np.stack(cols[:-1] + [b], axis=1))
        require(d != 0 and r != 0, "basis and top coefficient")
        equal([d % 1009, r % 1009], expected, "integer determinant residues")
        # Cramer coefficients. Check the entire operator by integer Horner evaluation.
        numer = [
            determinant(np.stack(cols[:i] + [b] + cols[i + 1 :], axis=1))
            for i in range(m)
        ]
        full = np.zeros((n * n, n * n), dtype=object)
        for a in reversed(numer):
            full = H @ full + a * np.eye(n * n, dtype=object)
        equal(full, d * A.astype(object), "integer Horner")
        U, V = rat([[1, 2], [0, 3]]), rat([[0, -1], [1, 2]])
        B = 16 * N + J
        G = (4 * N * U + J * V) / B

        def sq(x):
            return np.sum(x * x)

        scalar = np.trace(G) / 2
        for Q in (G, scalar * eye(2), U):
            equal(
                N * sq(U - 4 * Q) + J * sq(V - Q),
                F(N * J, B) * sq(U - 4 * V) + B * sq(Q - G),
                "stencil price",
            )
        for h in (scalar, F(0), F(1, 3)):
            equal(
                sq(G - h * eye(2)),
                sq(G - scalar * eye(2)) + 2 * (scalar - h) ** 2,
                "trace optimum",
            )
        u, s, vt = np.linalg.svd(np.array(G, float))
        near(
            np.linalg.norm(np.array(G, float) - s[0] * np.outer(u[:, 0], vt[0])) ** 2,
            s[1] ** 2,
            "rank tail",
        )
        print(f"BOARD n={n} min_degree={m - 1} det_mod_1009={d % 1009},{r % 1009}")
    # A nontrivial symmetric D4 convolution fails to be strictly autoregressive.
    S = np.diag(np.ones(5), -1)
    P = np.eye(6)[::-1]
    near(P @ S @ P, S.T, "reversal flips time")
    require(np.count_nonzero(np.triu(S + S.T, 1)) > 0, "symmetric leak")
    # Linear causal alternative with a nonexpansive shift.
    require(op(0.4 * np.eye(6) + 0.6 * S) <= 1, "causal shift")
    passed("D1 counts, D4 all actions, finite-degree obstruction, compression cost")


def extra_controls():
    # A full classifier head can directly couple otherwise disjoint branches.
    equal(rat([1, 1]) @ rat([1, -2]), -1, "shared loss")
    equal(rat([1, 0]) @ rat([0, -2]), 0, "private loss")
    # Competing hard writes to same key: exact reversal witness.
    e, f = eye(2)
    h1, h2 = balanced(e, e, 0), balanced(e, f, 0)
    equal(combine(h1, h2)[2] @ e, e, "last write 1")
    equal(combine(h2, h1)[2] @ e, f, "last write 2")
    for s in (F(1, 2), F(3, 5)):
        M = 0 * eye(4)
        for i, u in enumerate(eye(4)):
            M = apply(balanced(u, eye(4)[0], s), M)
            equal(M @ eye(4)[0], (1 - s * s) * s**i * eye(4)[0], "soft duplicates")
    # Soft gate rounding upward can violate the ball, with an exactly saturated input.
    s = F(3, 4)
    require((s * s + F(1, 2)) > 1, "gate rounding mutant")
    # 8 positions, repeated label vs all-distinct assignments.
    M = 0 * eye(8)
    for x in eye(8):
        M = apply(balanced(x, x, 0), M)
    equal(M, eye(8), "all distinct")
    # Bayes decision from stale state can be wrong even after perfect fixed points.
    left = rat([1, 0])
    right = rat([0, 1])
    equal(sum(np.minimum(left, right)), 0, "zero overlap")
    # Cross-coupled state gains: positive weights iff strict 2x2 gain inequality.
    for a, b, c, d in (
        (F(1, 2), F(1, 3), F(1, 3), F(1, 2)),
        (F(1, 2), F(2, 3), F(2, 3), F(1, 2)),
    ):
        equal((1 - a) * (1 - d) > b * c, a + b < 1, "feedback eigenvalue")
    # Exact differences between displayed values.
    equal(F("0.0053") - F("0.0044"), F(9, 10000), "M3 quantization change")
    equal(F("0.816") - F("0.823"), F("0.783") - F("0.790"), "parallel drifts")
    equal(F("0.589") - F("0.489"), F(1, 10), "AUROC change")
    passed("X1 repeated labels, gate rounding, comparator and causal controls")


def main():
    if sys.argv[1:] not in ([], ["--live-l6"]):
        raise SystemExit(
            "Usage: python3 -I -B verify_peer1224_astra_stage2b.py [--live-l6]"
        )
    for f in (
        contraction,
        sphere,
        scale_leak,
        replay,
        overwrite,
        scans,
        jacobian,
        carrier,
        decision,
        sampler,
        docks,
        views,
        board,
        extra_controls,
    ):
        f()
    if sys.argv[1:]:
        live_l6()
    print(f"PASS groups={groups} checks={checks} failures=0 CPU-only")


if __name__ == "__main__":
    main()
