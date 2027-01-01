#!/usr/bin/env python3
"""CPU checks for LPI-506. Run with uv run --no-project --with numpy astra_lpi506.py.
--reference adds the cached PyTorch ReDAPT implementation. No weights or network required.
"""

import argparse
import json
import re
import sys
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, hypot, log, sqrt
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent / "raw_t0"
norm = np.linalg.norm


def close(x, y, tol=2e-11):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def softmax(z):
    w = np.exp(z - np.max(z))
    return w / w.sum()


def read(values, direction, bias, eps=1e-6):
    # Remove masked entries altogether before calling.
    score = values @ direction / np.sqrt(np.mean(values**2, axis=1) + eps)
    return softmax(score + bias) @ values


def path_checks():
    # (positive mass, raw scalar value), i.e. logits are log masses.
    h, X, Y = (3, 4), [(2, 1), (5, -2)], [(7, 0), (1, 7)]
    z, r = {}, {}
    for a, b in product(range(2), repeat=2):
        items = (h, X[a], Y[b])
        z[a, b] = Q(sum(m for m, v in items))
        r[a, b] = sum(m * v for m, v in items) / z[a, b]
    err = r[1, 1] - r[0, 0] - sum(z[i] * (r[i] - r[0, 0]) / z[1, 1] for i in [(1, 0), (0, 1)])
    assert err == 0 and z[1, 0] + z[0, 1] > z[1, 1]
    # Eq. 14 with an actual log-softmax. Uniform read of (0, 3a, 3b).
    b = np.array([0.99, 0.01])
    target = softmax(np.log(b) + 0.5 * (np.log(0.5) - np.log(np.array([9801, 1]) / 9802)))
    close(target, [0.5, 0.5])
    e = [np.log(softmax(np.array([log(9) * j, 0])) / target) for j in range(3)]
    D = V = e[1] - e[0]
    H = e[2] - e[0] - D - V
    gains = [float(b @ (x * x - e[0] * e[0])) for x in e]
    align = 2 * (b * D) @ V
    interaction = gains[2] - 2 * gains[1]
    close(interaction, align + (b * H) @ (2 * (e[0] + D + V) + H))
    assert align > 0 > interaction
    # Agreement of both anchors with behavior need not persist at the optimum.
    assert Q(2, 3) * 4 == Q(8, 3) and Q(2, 3) * 24 == 4**2
    # Pseudo-query with no structural bias is permutation invariant.
    X = np.array([[1.0, 0.0], [0.0, 1.0]])
    u = np.array([0.4, -0.2])
    close(read(X, u, 0), read(X[::-1], u, 0))
    assert norm(read(X, u, [1, 0]) - read(X[::-1], u, [1, 0])) > 0.1

    # Issue 104 arms B/C. Deleting a residual before normalization differs
    # from suppressing only the numerator of the read.
    def masked(residual, leak=False):
        values = np.vstack([X, residual])
        if leak:
            logits = (values @ u) / np.sqrt((values**2).mean(axis=1) + 1e-6)
            return softmax(logits)[:2] @ values[:2]
        return read(values[:2], u, 0)

    close(masked(X[0]), masked(X[1]))
    assert norm(masked(X[0], True) - masked(X[1], True)) > 0.05
    return {
        "eq13_error": str(err),
        "coefficient_sum": str((z[1, 0] + z[0, 1]) / z[1, 1]),
        "G10": gains[1],
        "G11": gains[2],
        "alignment": align,
        "interaction": interaction,
    }


def loop_cube(projected=True, curved=False):
    # Two identical block states a+b*previous, plus a first-pass quadratic in curved case.
    # The update is shared. Each of 8 masks applies it to the indicated visits.
    theta = (Q(1), Q(0) if curved else Q(1, 2))
    d = (Q(0) if projected else Q(1, 4), Q(1, 4))
    exits, L = {}, {}
    for mask in product([0, 1], repeat=3):
        B = [Q(0)]
        for i, m in enumerate(mask):
            a, b = (w + m * v for w, v in zip(theta, d))
            B.append(a + b * B[-1] + (b * b if i == 0 and curved else 0))
        exits[mask] = ((1 + 2 * B[1]) / 3, (1 + 2 * B[2] + 2 * B[3]) / 5)
        L[mask] = (exits[mask][1] - Q(5, 2)) ** 2
    I = L[0, 0, 0] - L[1, 1, 1]
    edges = [L[0, i, j] - L[1, i, j] for i, j in product([0, 1], repeat=2)]
    assert I > 0
    if projected and not curved:
        assert not any(edges) and exits[1, 1, 1] == (Q(1), Q(73, 40))
    if projected and curved:
        assert exits[0, 0, 0][0] < Q(49, 48) < exits[1, 1, 1][0] and max(edges) > 0
    return {
        "before": list(map(str, exits[0, 0, 0])),
        "after": list(map(str, exits[1, 1, 1])),
        "I": str(I),
        "first_edges": list(map(str, edges)),
        "lambda_min": str(1 - max(edges) / I),
    }


def schur_step(d, A, M):
    """M-orthogonal projection of the proposed displacement. Small dense reference."""
    U = np.linalg.solve(M, A.T)
    return d - U @ np.linalg.pinv(A @ U, rcond=1e-12) @ (A @ d)


def spectrum(J, A, y, rate, steps):
    """Fixed-cache quadratic in Euclidean coordinates, zero initial displacement."""
    _, s, vt = np.linalg.svd(A, full_matrices=True)
    N = vt[np.count_nonzero(s > 1e-12) :].T
    B = J @ N
    U, s, _ = np.linalg.svd(B, full_matrices=False)
    U, s = U[:, s > 1e-12], s[s > 1e-12]
    c = U.T @ y
    floor = norm(y - U @ c) ** 2
    pred = floor + np.sum(c**2 * (1 - rate * s**2) ** (2 * steps))
    x = np.zeros(N.shape[1])
    for _ in range(steps):
        x += rate * B.T @ (y - B @ x)
    close(norm(y - B @ x) ** 2, pred)
    close(A @ (N @ x), 0.0)
    return {"squared_floor": floor, "squared_error": pred, "min_norm_to_floor": norm(c / s)}


def projection_checks():
    A = np.array([[1.0, 0.0], [2.0, 0.0]])
    d = np.array([0.25, 0.25])
    close(schur_step(d, A, np.eye(2)), [0, 0.25])
    M = np.array([[2.0, 1.0], [1.0, 2.0]])
    close(schur_step(d, A, M), [0, 0.375])
    J = np.array([[1.0, 0.1]])
    N = np.array([[0.0], [1.0]])
    ratio = norm(np.linalg.pinv(J @ N)) ** 2 / norm(np.linalg.pinv(J)) ** 2
    close(ratio, 101.0)
    fixed = spectrum(np.eye(2), A, np.ones(2), 0.5, 20)
    close(fixed["squared_floor"], 1)
    # Same singular values, orthogonal residual orientations.
    B = np.array([[0.0, 1.0], [0.0, 0.0]])
    hit = spectrum(B, A, np.array([1.0, 0.0]), 1.0, 1)
    miss = spectrum(B, A, np.array([0.0, 1.0]), 1.0, 1)
    assert hit["squared_error"] == 0 and miss["squared_error"] == 1
    return {
        "linear": loop_cube(),
        "full": loop_cube(False),
        "curved": loop_cube(True, True),
        "parameter_noise_ratio": ratio,
        "fixed_point_loss": fixed,
        "hit": hit,
        "miss": miss,
        "slow": spectrum(J, A, np.ones(1), 1.0, 200),
    }


def loop_logits(w):
    # h=0, two identical block values per pass, 16 distractors and two tail tokens.
    B = [0.0]
    for _ in range(3):
        B.append(w + 0.5 * B[-1])
    u = (2 * B[2] + 2 * B[3]) / 5
    return np.r_[-np.arange(16) / 100.0, -3 + u, -3 - u]


def opd_checks():
    # The anchors swap the tail. The 16 other logits and the partition function agree.
    minus, plus = np.r_[loop_logits(0)[:16], -6.0, 6.0], np.r_[loop_logits(0)[:16], 6.0, -6.0]
    slope = np.r_[np.zeros(16), 1.3, -1.3]
    close(loop_logits(1) - loop_logits(0), slope)

    def sft(w, n):
        for _ in range(n):
            w += 0.59 * (slope[16] - softmax(loop_logits(w)) @ slope)
        return w

    def opd(w, n):
        K = np.argsort(-loop_logits(w), kind="stable")[:16]
        tail = np.setdiff1d(np.arange(18), K)

        def row(w):
            p = softmax(loop_logits(w))
            s = slope - p @ slope
            return np.r_[p[K], p[tail].sum()], np.r_[s[K], p[tail] @ s[tail] / p[tail].sum()]

        b, s0 = row(w)
        reward = np.r_[(plus - minus)[K], 0.0]
        q = softmax(np.log(b) + reward / 2)
        y = np.sqrt(b) * np.log(q / b)
        close(y @ np.sqrt(b), -b @ np.log(b / q))
        initial = w
        for i in range(n):
            p, ds = row(w)
            assert p[-1] > 1e-8
            grad = 2 * (b * np.log(p / q)) @ ds / b[:-1].sum()
            if i == 0:
                g0 = grad
                close(grad, -(b * reward) @ s0 / b[:-1].sum())
            w -= 0.1 * grad
        return {
            "initial_w": initial,
            "target_in_K": bool(16 in K),
            "initial_gradient": g0,
            "end_w": w,
            "correct_before": bool(loop_logits(initial).argmax() == 16),
            "correct_after": bool(loop_logits(w).argmax() == 16),
        }

    direct, adapted = opd(0.0, 200), opd(sft(0.0, 3), 200)
    close(direct["end_w"], 0)
    assert not direct["target_in_K"] and adapted["target_in_K"]
    assert not adapted["correct_before"] and adapted["correct_after"]
    return {
        "direct": direct,
        "after_ce": adapted,
        "four_ce_only_correct": bool(loop_logits(sft(0.0, 4)).argmax() == 16),
    }


def quant(x, p=7, emin=-126, xmax=255.0 * 2**120):
    """RNE on representable real grid via float64 for these tests. Finite inputs, no FTZ."""
    x = np.asarray(x, dtype=float)
    if not np.all(np.isfinite(x)) or np.any(abs(x) > xmax):
        raise ValueError("range failure")
    _, e = np.frexp(abs(x))
    h = np.exp2(np.maximum(emin, e - 1) - p)
    return np.rint(x / h) * h


def merge_checks():
    close(quant([1 + 2**-8, 1 - 2**-9, 1 + 3 * 2**-8]), [1, 1, 1 + 2**-6])
    w = np.array([1.0, 4.0])
    d = np.array([0.005, -0.005])
    assert d.sum() == 0 and (quant(w + d) - w).sum() == 1 / 128
    assert quant(2**-20 * exp(-80)) == 0
    # Nonidentical tie behavior at the two sides of a binade boundary.
    close(quant([1 + 0.003, 1 - 0.003]), [1, 1 - 2**-8])
    close(quant([1 + 0.01, 1 + 0.07], 3, -6, 448), [1, 1.125])
    # Same relative norm, all entries nonzero in both cases.
    v = np.r_[1.0, np.full(99, 2**-12)]
    d1 = 0.001 * v
    d2 = np.r_[np.sqrt(norm(d1) ** 2 - 99 * (0.0001**2)), np.full(99, 0.0001)]
    close(norm(d1), norm(d2))
    assert np.all(quant(v + d1) == v) and np.count_nonzero(quant(v + d2) == v) == 1
    rng = np.random.default_rng(506)
    w = quant(rng.standard_normal(500000))
    x = rng.standard_normal(len(w))
    x *= norm(w) / norm(x)
    stats = {}
    for eta in (0.001, 0.0005, 0.0001):
        d = x * eta
        realized = quant(w + d) - w
        stats[str(eta)] = {
            "erased": np.mean(realized == 0),
            "cosine": d @ realized / (norm(d) * norm(realized)),
        }
    return {"normal": stats, "matched_norm_erased": [1.0, 0.01], "projected_leak": 1 / 128}


def energy_bound(defects, alpha, beta, key_sq):
    """Frobenius state error from value/triangular-solve defects with k, alpha, beta fixed."""
    a = np.max(alpha, axis=1)
    den = 2 / beta - key_sq
    if not (np.all(den > 0) and np.all((0 < alpha) & (alpha <= 1)) and np.all(beta > 0)):
        raise ValueError("uncertified recurrence")
    suffix = np.cumprod(np.r_[1.0, a[::-1]])[-2::-1]
    return hypot(*(defects * (suffix / np.sqrt(den))[:, None]).ravel())


def check_chunk(rng, C, scalar):
    d, dv = 5, 3
    X = rng.normal(size=(d, dv))
    K = rng.normal(size=(C, d))
    K /= norm(K, axis=1, keepdims=True)
    V = rng.normal(size=(C, dv))
    beta = rng.uniform(0.2, 1, C)
    alpha = np.broadcast_to(rng.uniform(0.78, 1, (C, 1 if scalar else d)), (C, d))
    pref = np.cumprod(alpha, axis=0)
    A, B = K * pref, K / pref
    R = B * pref[-1]
    D = np.diag(pref[-1])
    Glo = np.tril(A @ B.T, -1)
    key_sq = (K**2).sum(axis=1)
    G = Glo + Glo.T + np.diag(key_sq)
    assert np.linalg.eigvalsh(G).min() > -1e-12
    T = np.diag(1 / beta) + Glo
    H = np.linalg.solve(T, np.eye(C))
    assert norm(H, 2) <= 2 + 1e-10
    U = H @ (V - A @ X)
    final = D @ X + R.T @ U
    P = D - R.T @ H @ A
    serial, product_P = X, np.eye(d)
    for k, v, b, a in zip(K, V, beta, alpha):
        M = (np.eye(d) - b * np.outer(k, k)) * a
        serial = M @ serial + b * np.outer(k, v)
        product_P = M @ product_P
    close(P, product_P)
    close(final, serial)
    # Use BF16 for a residual read and an extra BF16 rounding of the solved rows.
    Xhat = X + rng.normal(size=X.shape) * 0.003
    e = quant(Xhat) - Xhat
    Uhat = quant(H @ (V - A @ quant(Xhat)))
    defect = T @ Uhat - (V - A @ quant(Xhat))
    difference = D @ Xhat + R.T @ Uhat - final
    bound = energy_bound(defect, alpha, beta, key_sq)
    close(difference, P @ (Xhat - X) + (P - D) @ e + R.T @ H @ defect)
    assert norm(R.T @ H @ defect) <= bound + 1e-12
    assert norm(P, 2) <= np.prod(alpha.max(axis=1)) + 1e-12
    return float(norm(final - serial)), float(norm(R.T @ H @ defect) / bound)


def factor_range(log_alpha, emin=-126, xmax=255.0 * 2**120, margin=0.0):
    """Both bare exponential factors normal, each channel, using natural logs."""
    g = np.asarray(log_alpha, dtype=float)
    if g.ndim != 2 or not g.size or not np.all(np.isfinite(g) & (g <= 0)) or margin < 0:
        raise ValueError("need nonpositive log-gates [tokens, channels]")
    return bool(np.max(-np.sum(g, axis=0)) + margin <= min(-emin * log(2), log(xmax)))


def chunk_checks():
    rng = np.random.default_rng(104)
    pairs = [check_chunk(rng, C, s) for C, s, _ in product((1, 2, 5, 16, 32), (False, True), range(15))]
    # Sharp last-token value perturbation. G=ones limit gives first-difference inverse.
    C = 16
    assert factor_range(np.full((17, 2), -5.0))
    assert not factor_range(np.full((18, 2), -5.0))
    assert not factor_range(np.full((1, 2), -5.0), -6, 448)
    U = np.diff(np.r_[0.0, (-1.0) ** np.arange(C)])
    close(norm(U) / sqrt(C), sqrt(4 - 3 / C))
    close(energy_bound(np.eye(C)[:, -1:], np.ones((C, 1)), np.ones(C), np.ones(C)), 1)
    return {
        "trials": len(pairs),
        "max_serial_error": max(x for x, y in pairs),
        "max_defect_to_bound": max(y for x, y in pairs),
        "normal_C_max_at_minus5": int(126 * log(2) / 5),
        "exp_neg80": exp(-80),
        "exp80": exp(80),
    }


def allocate(options, budget):
    """Finite reference solver. Each candidate is (label, cost, error per constraint, range_ok).
    Error budgets must bound simultaneous changes, not just single-module ablations.
    """
    budget = np.asarray(budget, dtype=float)
    if budget.ndim != 1 or not budget.size or not np.all(np.isfinite(budget) & (budget >= 0)):
        raise ValueError("invalid budget")
    best = None
    for selection in product(*options):
        if not all(o[3] for o in selection):
            continue
        errors = np.asarray([o[2] for o in selection], dtype=float)
        if (
            errors.shape != (len(selection), budget.size)
            or not np.isfinite(errors).all()
            or np.any(errors < 0)
        ):
            raise ValueError("invalid error bound")
        # Exact feasibility test for supplied binary64 bounds. Callers must
        # still round input bounds outwards for a rigorous certificate.
        total = [sum(Q(float(x)) for x in column) for column in errors.T]
        if all(t <= Q(float(b)) for t, b in zip(total, budget)):
            candidate = (
                sum(o[1] for o in selection),
                [o[0] for o in selection],
                list(map(float, total)),
            )
            if best is None or candidate[0] < best[0]:
                best = candidate
    return best


def value_transfer(inputs, keys, alpha, beta):
    """Exact endpoint operator L for a shared linear value group, with the prefix fixed.

    Inputs [tokens, group], keys [tokens, key], positive alpha [tokens, key] or
    [tokens, 1], beta [tokens]. Endpoint error = L @ (decoded - ideal).T .
    Cost O(tokens * key * group) by exploiting the rank-one write.
    """
    inputs, keys, alpha, beta = (np.asarray(x, dtype=float) for x in (inputs, keys, alpha, beta))
    if inputs.ndim != 2 or keys.ndim != 2 or not keys.size or not inputs.size:
        raise ValueError("expected nonempty time-major input and key matrices")
    count, width = keys.shape
    if (
        inputs.shape[0] != count
        or alpha.shape not in (keys.shape, (count, 1))
        or beta.shape != (count,)
    ):
        raise ValueError("mismatched projection shapes")
    if not all(np.isfinite(x).all() for x in (inputs, keys, alpha, beta)):
        raise ValueError("nonfinite projection inputs")
    if not np.all((alpha > 0) & (alpha <= 1)) or np.any(beta < 0):
        raise ValueError("invalid gates")
    transfer = np.zeros((width, inputs.shape[1]))
    for x, k, a, b in zip(inputs, keys, alpha, beta, strict=True):
        transfer *= a[:, None]
        transfer += b * np.outer(k, x - k @ transfer)
    return transfer


def transfer_checks():
    rng = np.random.default_rng(128)
    ratios = []
    for count in (1, 4, 16, 64):
        keys = rng.normal(size=(count, 6))
        keys /= norm(keys, axis=1, keepdims=True)
        inputs = rng.normal(size=(count, 128))
        alpha = rng.uniform(0.90, 1.0, keys.shape)
        beta = rng.uniform(0.1, 1.0, count)
        lt = value_transfer(inputs, keys, alpha, beta)
        base = quant(rng.normal(size=(3, 128)))
        step = 0.001 * rng.normal(size=base.shape)
        ideal = base + step
        decoded = quant(ideal)
        diff = decoded - ideal

        def replay(w, inputs=inputs, keys=keys, alpha=alpha, beta=beta):
            state = np.zeros((6, 3))
            for x, k, a, b in zip(inputs, keys, alpha, beta, strict=True):
                state *= a[:, None]
                state += b * np.outer(k, w @ x - k @ state)
            return state

        observed = replay(decoded) - replay(ideal)
        close(lt @ diff.T, observed)
        bound = energy_bound(inputs @ diff.T, alpha, beta, (keys**2).sum(axis=1))
        assert norm(observed) <= bound + 1e-12
        ratios.append(float(norm(observed) / bound))
        q = rng.normal(size=6)
        direction = lt.T @ q
        worst = direction / norm(direction)
        close(abs(q @ lt @ worst), norm(direction))
    return {"endpoint_error_to_bound": ratios}


def allocation_check():
    # Two equal groups of 128. Only one component active on each of 16 fixed inputs.
    # The first group writes v, the second contributes to the endpoint logit once.
    w = np.zeros(128)
    w[:2] = (1.0, 0.054)
    grid = 1 / 7
    C = 16
    a, b, k = 0.999, 1.0, 0.25
    rho = a * (1 - b * k * k)
    inputs = np.zeros((C, 128))
    inputs[:, 1] = 1.0
    gain = value_transfer(inputs, np.full((C, 1), k), np.full((C, 1), a), np.full(C, b))[0, 1]
    close(gain, b * k * (1 - rho**C) / (1 - rho))
    options = [[], []]
    for name, cost, decoded in [
        ("W4", 128 * 4 + 16, grid * np.clip(np.rint(w / grid), -7, 7)),
        ("E4M3", 128 * 8, quant(w, 3, -6, 448)),
        ("BF16", 128 * 16, quant(w)),
    ]:
        error = abs(decoded[1] - w[1])
        for i, factor in enumerate([gain, 1.0]):
            options[i].append((name, cost, [factor * error], True))
    best = allocate(options, np.array([0.056]))
    assert best[1] == ["E4M3", "W4"]
    assert allocate([[("x", 1, [1.0], True)], [("y", 1, [2.0**-55], True)]], [1.0]) is None
    assert allocate([[("x", 1, [0.0], False)]], [1.0]) is None
    return {"write_gain": gain, "choices": options, "optimum": best}


def serving_checks():
    # Exact dyadic recurrence k=1. Compare a per-token RNE store to one endpoint store.
    alpha, beta = Q(1023, 1024), Q(1, 16)
    rho = alpha * (1 - beta)
    d = Q(1, 1024)
    exact, rounded = Q(1), Q(1)
    for _ in range(16):
        exact = rho * exact + (1 - rho) + d
        rounded = Q(float(quant(float(rho * rounded + (1 - rho) + d))))
    assert exact == 1 + d * (1 - rho**16) / (1 - rho)
    assert 1 + Q(1, 256) < exact < 1 + Q(3, 256)
    stored = float(quant(float(exact)))
    assert rounded == 1 and stored == 1 + 1 / 128
    # Thresholds deliberately straddle the state gap on three of ten tasks.
    thresholds = np.array([0.90, 0.99, 1.002, 1.004, 1.006, 1.1, 1.2, 1.3, 1.4, 1.5])
    wins = [int((t > thresholds).sum()) for t in (float(rounded), stored)]
    assert wins == [2, 5]
    pvals = {}
    for overlap in range(3):
        n = 7 - 2 * overlap
        pvals[overlap] = 2 * sum(comb(n, i) for i in range(3 - overlap)) / 2**n
    return {
        "per_token": float(rounded),
        "exact_end": float(exact),
        "end_RNE": stored,
        "constructed_wins": wins,
        "paired_p_by_overlap": pvals,
    }


def ptx_checks():
    # A tiny two-lane phase model. Detect schedules where lane 1 reads before lane 0 writes.
    def stale_orders(keep):
        # lane 0 writes, lane 1 reads. Both run private work between A and B.
        programs = [list("WAPB"), list("APBR")]
        programs = [[c for c in p if c not in "AB" or c in keep] for p in programs]

        def count(i, j, written):
            a = programs[0][i] if i < len(programs[0]) else None
            b = programs[1][j] if j < len(programs[1]) else None
            if b == "R" and not written:
                return 1
            if a == b and a in ("A", "B"):
                return count(i + 1, j + 1, written)
            return (count(i + 1, j, written or a == "W") if a in ("W", "P") else 0) + (
                count(i, j + 1, written) if b in ("P", "R") else 0
            )

        return count(0, 0, False)

    stale = {k: stale_orders(k) for k in ("AB", "A", "B", "")}
    assert stale[""] > 0 and not any(stale[k] for k in ("AB", "A", "B"))
    x = np.arange(65536, dtype=np.uint32)
    y = x | np.uint32(0x10000)
    pred = x % 3 == 2
    close(np.where(pred, x, y) & 65535, np.where(pred, x & 65535, y & 65535))
    assert np.all((x >> 16) != (y >> 16))
    hi = 2**31 - 1 - 2**20
    base = (2**21 - 1) * 1024
    assert hi < base < 2**31 and base + 1024 == 2**31 and hi + 1024 < 2**31
    # Absolute term bound for a signed i32 accumulation with four i8 products per k.
    kmax = (2**31 - 1) // (4 * 128**2)
    assert kmax == 32767 and (kmax + 1) * 4 * (-128) * (-128) == 2**31
    root = ROOT / "ftlc/repo"
    inc = (root / "src/cuda/ptx/all.cpp").read_text().splitlines()
    counts = [sum(line.startswith("#include") for line in lines) for lines in (inc, inc[5:40])]
    assert counts == [53, 35]
    rows = (root / "docs/cuda-benchmarks.md").read_text().splitlines()[6:18]
    ratios = np.array([[float(x) for x in re.findall(r"(\d+(?:\.\d+)?)x", r)[-2:]] for r in rows])
    assert ratios.shape == (12, 2)

    def gm(r):
        return np.exp(np.mean(np.log(r), axis=0))

    speeds = [(1302, 1640, 2107, 2195), (1597, 2014, 2934, 3327)]
    saved = [
        [1000 * n * (1 / u - 1 / v) for n, u, v in ((512, a, b), (2048, c, d))] for a, b, c, d in speeds
    ]
    return {
        "stale_possible": {k or "neither": bool(v) for k, v in stale.items()},
        "low16_pairs": len(x),
        "assumed_hi": hi,
        "last_block_base": base,
        "includes": counts,
        "four_product_signed_i8_kmax": kmax,
        "build_speed_geomeans": gm(ratios).tolist(),
        "no_quicksilver": gm(ratios[:-1, 1]),
        "prompt_savings_ms": saved,
    }


def reference_checks():
    """Execute the cached reader, cache builder and loss on CPU, with synthetic inputs only."""
    sys.dont_write_bytecode = True
    import torch
    import transformers

    sys.path.insert(0, str(ROOT / "n4/p5_arxiv44397/redapt_src"))
    import distillation
    import model

    torch.manual_seed(506)
    torch.set_num_threads(1)
    reader = model._Read(6, 1e-6, passes=3)
    X = torch.randn(5, 2, 4, 6)
    keys = torch.randn(5, 6)
    sources = list(zip(X, keys))
    y = reader(sources, 2)
    torch.testing.assert_close(y, X.mean(dim=0))
    head = torch.randn(6, 23)
    logits = y.reshape(-1, 6) @ head
    cache = distillation.build_cache(logits, torch.randn_like(logits), torch.randn_like(logits))
    loss = distillation.opd_loss(logits, cache).mean()
    loss.backward()
    gradients = [float(p.grad.norm()) for p in (reader.loop_key[2], reader.content_key[2])]
    assert min(gradients) > 0
    with torch.no_grad():
        for p in (reader.loop_key[2], reader.content_key[2], reader.content_norm):
            p.normal_()
        y = reader(sources, 2)
        attn = torch.nn.functional.rms_norm(X, (6,), reader.content_norm, 1e-6) @ reader.content_key[2]
        expected = torch.einsum(
            "sbt,sbtd->btd", (attn + (keys @ reader.loop_key[2])[:, None, None]).softmax(0), X
        )
        torch.testing.assert_close(y, expected, rtol=1e-5, atol=2e-6)
        err = float((y - expected).abs().max())
        reader.loop_key[2].zero_()
        torch.testing.assert_close(
            reader(sources, 2), torch.einsum("sbt,sbtd->btd", attn.softmax(0), X), rtol=1e-5, atol=2e-6
        )
    return {
        "torch": str(torch.__version__),
        "transformers": transformers.__version__,
        "max_biased_read_gap": err,
        "init_opd_query_grad_norms": gradients,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so all invariants are checked")
    checks = [
        path_checks,
        projection_checks,
        opd_checks,
        merge_checks,
        chunk_checks,
        transfer_checks,
        allocation_check,
        serving_checks,
        ptx_checks,
    ]
    if args.reference:
        checks.append(reference_checks)
    result = {f.__name__: f() for f in checks}
    print(json.dumps(dict(numpy=np.__version__, **result), allow_nan=False, indent=2))


if __name__ == "__main__":
    main()
