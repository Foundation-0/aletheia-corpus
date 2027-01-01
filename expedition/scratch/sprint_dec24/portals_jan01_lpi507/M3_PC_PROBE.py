#!/usr/bin/env python3
"""Stdlib-only numerical checks for the M3 ScalingPCtoLLMs discovery map."""
import json
import math
import struct
from fractions import Fraction as F


def solve_exact(a, b):
    a = [list(map(F, row)) for row in a]
    b = list(map(F, b))
    n = len(b)
    for k in range(n):
        pivot = next(i for i in range(k, n) if a[i][k] != 0)
        a[k], a[pivot] = a[pivot], a[k]
        b[k], b[pivot] = b[pivot], b[k]
        q = a[k][k]
        a[k] = [x / q for x in a[k]]
        b[k] /= q
        for i in range(n):
            if i == k:
                continue
            q = a[i][k]
            a[i] = [x - q * y for x, y in zip(a[i], a[k])]
            b[i] -= q * b[k]
    return b


def matvec(a, x):
    return [sum((v * w for v, w in zip(row, x)), F(0)) for row in a]


def precision_probe():
    # D = I-J for a two-vertex chain, with edge Jacobian a=2.
    a = F(2)
    d = [[F(1), F(0)], [-a, F(1)]]
    dt = [[F(1), -a], [F(0), F(1)]]
    grad = [F(3), F(4)]
    beta = F(1, 10)
    expected = [-beta * (grad[0] + a * grad[1]), -beta * grad[1]]
    rows = []
    for p1, p2 in [(F(1), F(1)), (F(2), F(5)), (F(1, 7), F(11, 3))]:
        pd = [[p1 * d[0][0], p1 * d[0][1]], [p2 * d[1][0], p2 * d[1][1]]]
        h = [[sum(dt[i][k] * pd[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        dx = solve_exact(h, [-beta * g for g in grad])
        eps = matvec(d, dx)
        weighted = [p1 * eps[0], p2 * eps[1]]
        assert weighted == expected
        rows.append({
            "precisions": [str(p1), str(p2)],
            "displacement": [str(x) for x in dx],
            "weighted_errors": [str(x) for x in weighted],
        })
    return {"expected_weighted_errors": [str(x) for x in expected], "runs": rows}


def eigenvalues_symmetric(matrix):
    a = [list(map(float, row)) for row in matrix]
    n = len(a)
    for _ in range(200):
        p, q = max(((i, j) for i in range(n) for j in range(i + 1, n)), key=lambda ij: abs(a[ij[0]][ij[1]]))
        if abs(a[p][q]) < 1e-14:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        theta = (aqq - app) / (2.0 * apq)
        t = (1.0 if theta >= 0 else -1.0) / (abs(theta) + math.sqrt(theta * theta + 1.0))
        c = 1.0 / math.sqrt(t * t + 1.0)
        s = t * c
        for k in range(n):
            if k in (p, q):
                continue
            akp, akq = a[k][p], a[k][q]
            a[k][p] = a[p][k] = c * akp - s * akq
            a[k][q] = a[q][k] = s * akp + c * akq
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = a[q][p] = 0.0
    return sorted(a[i][i] for i in range(n))


def conditioning_probe():
    L = 4
    d = [[F(int(i == j)) - (F(1) if i == j + 1 else F(0)) for j in range(L)] for i in range(L)]
    h = [[sum(d[k][i] * d[k][j] for k in range(L)) for j in range(L)] for i in range(L)]
    eig = eigenvalues_symmetric(h)
    kappa = eig[-1] / eig[0]
    assert eig[0] >= 1.0 / L**2 - 1e-12
    assert eig[-1] <= 4.0 + 1e-12
    assert kappa <= 4.0 * L**2 + 1e-12

    gains = [F(10), F(1, 10), F(5)]
    raw_scales = [F(1)]
    for gain in gains:
        raw_scales.append(raw_scales[-1] * gain)
    scales = [s / raw_scales[-1] for s in raw_scales]
    rescaled_gains = [gains[i] * scales[i] / scales[i + 1] for i in range(3)]
    assert rescaled_gains == [F(1), F(1), F(1)]
    return {
        "unit_chain_L": L,
        "eigenvalues": eig,
        "lambda_min_bound": 1.0 / L**2,
        "lambda_max_bound": 4.0,
        "kappa": kappa,
        "kappa_bound": 4.0 * L**2,
        "nonunit_gain_example": {
            "gains": [str(x) for x in gains],
            "normalised_scales": [str(x) for x in scales],
            "precisions": [str(1 / x**2) for x in scales],
            "rescaled_gains": [str(x) for x in rescaled_gains],
        },
    }


def heavy_ball_probe():
    lmin, lmax, tau = 0.1, 8.0, 1e-4
    kappa = lmax / lmin
    alpha = 4.0 / (math.sqrt(lmax) + math.sqrt(lmin))**2
    mu = ((math.sqrt(kappa) - 1.0) / (math.sqrt(kappa) + 1.0))**2
    rho = math.sqrt(mu)

    def gd_steps(lam):
        rate = 1.0 - lam / lmax
        if rate == 0.0:
            return 1
        return math.ceil(math.log(tau) / math.log(rate))

    def hb_steps(lam):
        previous = current = 1.0
        peak = 1.0
        for t in range(1, 100000):
            new = (1.0 + mu - alpha * lam) * current - mu * previous
            previous, current = current, new
            peak = max(peak, abs(current))
            if abs(current) < tau:
                return t, peak
        raise RuntimeError("heavy ball did not converge")

    modes = {}
    for name, lam in [("lambda_min", lmin), ("midpoint", (lmin + lmax) / 2), ("lambda_max", lmax)]:
        steps, peak = hb_steps(lam)
        modes[name] = {"lambda": lam, "gd_steps": gd_steps(lam), "hb_steps": steps, "hb_peak_abs_error": peak}
    bound_t = 1
    while bound_t < 0.5 * math.sqrt(kappa) * (math.log(1.0 / tau) + math.log(2 * bound_t + 1)):
        bound_t += 1
    return {
        "band": [lmin, lmax], "kappa": kappa, "alpha": alpha, "mu": mu,
        "rho": rho, "rho_squared_equals_mu": abs(rho * rho - mu) < 1e-15,
        "tau": tau, "modes": modes, "strict_bound_T": bound_t,
    }


def f32(x):
    return struct.unpack("=f", struct.pack("=f", x))[0]


def rounding_probe():
    rows = []
    for dx in [2.0**-24, 2.0**-23, 1e-8, 1e-7]:
        combined = f32(1.0 + dx)
        recovered = f32(combined - 1.0)
        separate = f32(dx)
        rows.append({"dx": dx, "combined_state": combined, "recovered_displacement": recovered, "separate_displacement": separate})
    assert rows[0]["recovered_displacement"] == 0.0
    assert rows[0]["separate_displacement"] == rows[0]["dx"]
    return {"unit_roundoff_2^-24": 2.0**-24, "runs": rows}


def nudged_scalar(u, w1, w2, y, beta, p1, p2):
    x1 = w1 * u

    def value(x):
        t = math.tanh(x)
        x2 = (p2 * w2 * t + beta * y) / (p2 + beta)
        e2 = x2 - w2 * t
        residual = p1 * (x - w1 * u) - p2 * e2 * w2 * (1.0 - t * t)
        return residual, x2

    for _ in range(100):
        residual, x2 = value(x1)
        if abs(residual) < 1e-14:
            break
        h = 1e-6
        derivative = (value(x1 + h)[0] - value(x1 - h)[0]) / (2.0 * h)
        step = residual / derivative
        scale = 1.0
        while scale > 1e-8:
            candidate = x1 - scale * step
            if abs(value(candidate)[0]) < abs(residual):
                x1 = candidate
                break
            scale *= 0.5
        else:
            raise RuntimeError("Newton line search failed")
    else:
        raise RuntimeError("Newton did not converge")
    residual, x2 = value(x1)
    t = math.tanh(x1)
    e1 = x1 - w1 * u
    e2 = x2 - w2 * t
    return {
        "x1": x1, "x2": x2,
        "g_w1": -(p1 * e1 / beta) * u,
        "g_w2": -(p2 * e2 / beta) * t,
    }


def finite_nudge_probe():
    u, w1, w2, y = 0.7, 0.8, 1.1, -0.4
    x1_free = w1 * u
    x2_free = w2 * math.tanh(x1_free)
    delta = x2_free - y
    bp = {
        "g_w1": delta * w2 * (1.0 - math.tanh(x1_free)**2) * u,
        "g_w2": delta * math.tanh(x1_free),
    }
    precisions = [(1.0, 1.0), (4.0, 0.25), (20.0, 5.0)]
    rows = []
    for beta in [0.5, 0.1, 0.01, 0.001]:
        runs = [nudged_scalar(u, w1, w2, y, beta, p1, p2) for p1, p2 in precisions]
        spread = {}
        for key in ("g_w1", "g_w2"):
            values = [r[key] for r in runs]
            spread[key] = (max(values) - min(values)) / max(abs(bp[key]), 1e-30)
        rows.append({"beta": beta, "runs": runs, "relative_precision_spread": spread})
    assert rows[-1]["relative_precision_spread"]["g_w2"] < rows[0]["relative_precision_spread"]["g_w2"] * 0.01
    return {"free_backpropagation_gradient": bp, "precisions": precisions, "runs": rows}


def main():
    result = {
        "precision_invariance_exact_tangent": precision_probe(),
        "equilibrated_conditioning": conditioning_probe(),
        "heavy_ball": heavy_ball_probe(),
        "float32_rounding": rounding_probe(),
        "finite_nudge_precision_dependence": finite_nudge_probe(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
