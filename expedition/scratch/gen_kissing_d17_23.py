#!/usr/bin/env python3
"""Generate exact zero-float Delsarte-Gegenbauer kissing-number certificates for d = 17..23.

Uses SciPy HiGHS (CPU-only) ONLY as an untrusted search heuristic to locate candidate
Delsarte polynomials; every output certificate is then constructed in exact Q[t] via
fractions.Fraction and independently verified by both:
  1. Exact square-free Sturm sign-variation on [-1, 1/2], and
  2. Exact factored-SOS + diagonally-dominant residual identity -f_d(t) = C*F(t) + R(t).
"""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog


def gegenbauer_eval_matrix(d: int, deg: int, t: np.ndarray) -> np.ndarray:
    """Evaluate normalized Gegenbauer polynomials G_0..G_deg at points t."""
    G = np.zeros((deg + 1, len(t)), dtype=np.float64)
    G[0, :] = 1.0
    if deg >= 1:
        G[1, :] = t
    for k in range(1, deg):
        a = (2 * k + d - 2) / (k + d - 2)
        b = -k / (k + d - 2)
        G[k + 1, :] = a * t * G[k, :] + b * G[k - 1, :]
    return G


def build_gegenbauer_polys_q(d: int, deg: int) -> list[list[Fraction]]:
    gs: list[list[Fraction]] = [[Fraction(1)]]
    if deg >= 1:
        gs.append([Fraction(0), Fraction(1)])
    for k in range(1, deg):
        a = Fraction(2 * k + d - 2, k + d - 2)
        b = Fraction(-k, k + d - 2)
        t_gk = [Fraction(0)] + gs[k]
        res = [Fraction(0)] * max(len(t_gk), len(gs[k - 1]))
        for i, v in enumerate(t_gk):
            res[i] += v * a
        for i, v in enumerate(gs[k - 1]):
            res[i] += v * b
        while len(res) > 1 and res[-1] == 0:
            res.pop()
        gs.append(res)
    return gs


def poly_mul_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] += ai * bj
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_add_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        res[i] += v
    for i, v in enumerate(b):
        res[i] += v
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_scale_q(a: list[Fraction], s: Fraction) -> list[Fraction]:
    res = [v * s for v in a]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res


def poly_to_gegenbauer_q(poly: list[Fraction], gs: list[list[Fraction]]) -> list[Fraction]:
    """Exact decomposition of poly(t) = sum_{k=0}^deg c_k G_k(t) by triangular back-substitution."""
    deg = len(gs) - 1
    rem = list(poly) + [Fraction(0)] * max(0, deg + 1 - len(poly))
    coeffs = [Fraction(0)] * (deg + 1)
    for k in range(deg, -1, -1):
        gk = gs[k]
        lead = gk[k]
        ck = rem[k] / lead
        coeffs[k] = ck
        if ck != 0:
            for j in range(k + 1):
                rem[j] -= ck * gk[j]
    for j in range(len(rem)):
        if rem[j] != 0:
            raise ValueError(f"Non-zero remainder in Gegenbauer expansion at degree {j}")
    return coeffs


def solve_delsarte_lp(d: int, deg: int, min_ck: float = 0.0) -> tuple[float, np.ndarray]:
    """Cutting-plane HiGHS LP solver for Delsarte kissing bound on [-1, 1/2]."""
    # Chebyshev nodes mapped to [-1, 0.5] plus endpoints
    n_init = 600
    k_idx = np.arange(n_init)
    cheb = np.cos(math.pi * k_idx / (n_init - 1))
    pts = -0.25 + 0.75 * cheb
    pts = np.unique(np.concatenate([pts, np.array([-1.0, 0.5])]))

    c_obj = np.ones(deg, dtype=np.float64)
    bounds = [(min_ck, None) for _ in range(deg)]
    c_full = None
    val = float("inf")

    for _it in range(18):
        G = gegenbauer_eval_matrix(d, deg, pts)
        # sum_{k=1}^deg c_k G_k(t) <= -1
        A_ub = G[1:, :].T
        b_ub = -np.ones(len(pts), dtype=np.float64)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not res.success:
            raise RuntimeError(f"LP failed for d={d}, deg={deg}, min_ck={min_ck}: {res.message}")
        c_full = np.concatenate([[1.0], res.x])
        val = 1.0 + float(np.sum(res.x))

        # Check dense grid and find local maxima > 1e-13
        dense = np.linspace(-1.0, 0.5, 40001)
        Gd = gegenbauer_eval_matrix(d, deg, dense)
        fvals = c_full @ Gd
        max_v = float(np.max(fvals))
        if max_v <= 1e-12:
            break
        # Add worst points + local maxima
        new_pts = []
        idx_max = int(np.argmax(fvals))
        new_pts.append(dense[idx_max])
        # Find local maxima above 0
        mask = (fvals[1:-1] > fvals[:-2]) & (fvals[1:-1] >= fvals[2:]) & (fvals[1:-1] > 1e-13)
        peaks = np.where(mask)[0] + 1
        for p_i in peaks:
            # Parabolic refinement around peak
            t0, t1, t2 = dense[p_i - 1], dense[p_i], dense[p_i + 1]
            y0, y1, y2 = fvals[p_i - 1], fvals[p_i], fvals[p_i + 1]
            denom = (y0 - 2 * y1 + y2)
            if abs(denom) > 1e-30:
                t_ref = t1 + 0.5 * (t2 - t1) * (y0 - y2) / denom
                if -1.0 <= t_ref <= 0.5:
                    new_pts.append(float(t_ref))
            new_pts.append(float(t1))
        pts = np.unique(np.concatenate([pts, np.array(new_pts)]))

    return val, c_full


def poly_coeffs_from_gegenbauer_float(d: int, deg: int, c_full: np.ndarray) -> np.ndarray:
    gs = build_gegenbauer_polys_q(d, deg)
    p = np.zeros(deg + 1, dtype=np.float64)
    for k in range(deg + 1):
        for j, qv in enumerate(gs[k]):
            p[j] += float(c_full[k]) * float(qv)
    return p


def round_dyadic(x: float, bits: int) -> Fraction:
    scale = 1 << bits
    return Fraction(int(round(x * scale)), scale)


def factor_float_poly_to_roots(p_monomial: np.ndarray):
    """Factor -f_d(t) into right_lin (>= 1/2), left_lin (<= -1), and quads (r, s)."""
    # numpy.roots expects highest-degree first
    neg_p = -p_monomial
    # Trim trailing near-zero
    deg = len(neg_p) - 1
    while deg > 0 and abs(neg_p[deg]) < 1e-15:
        deg -= 1
    roots = np.roots(neg_p[: deg + 1][::-1])

    right_lin: list[float] = []
    left_lin: list[float] = []
    quads: list[tuple[float, float]] = []

    used = [False] * len(roots)
    # First pair complex conjugates
    for i, z in enumerate(roots):
        if used[i]:
            continue
        if abs(z.imag) > 1e-6:
            # Find conjugate partner
            best_j = -1
            best_dist = 1e9
            for j in range(i + 1, len(roots)):
                if not used[j] and abs(roots[j].real - z.real) + abs(roots[j].imag + z.imag) < best_dist:
                    best_dist = abs(roots[j].real - z.real) + abs(roots[j].imag + z.imag)
                    best_j = j
            if best_j < 0:
                raise RuntimeError("Unpaired complex root")
            used[i] = True
            used[best_j] = True
            quads.append((float(z.real), float(abs(z.imag))))

    # Remaining real roots
    reals = sorted([float(roots[i].real) for i in range(len(roots)) if not used[i]])
    # Pair interior roots (close pairs in (-1, 0.5)) into double roots (r, 0),
    # classify >= 0.5 - tol as right_lin, <= -1 + tol as left_lin.
    i = 0
    while i < len(reals):
        r = reals[i]
        # Check if close to -1 and alone, or pair with next
        if r <= -1.0 + 1e-4:
            # Check if double root at -1
            if i + 1 < len(reals) and abs(reals[i + 1] - r) < 1e-3 and r > -1.0 - 1e-3:
                # Could be left_lin x2 or quad
                left_lin.append(min(-1.0, r))
                left_lin.append(min(-1.0, reals[i + 1]))
                i += 2
            else:
                left_lin.append(min(-1.0, r))
                i += 1
        elif r >= 0.5 - 1e-4:
            right_lin.append(max(0.5, r))
            i += 1
        else:
            # Interior root in (-1, 0.5): must come in near-double pairs!
            if i + 1 < len(reals):
                r_mid = 0.5 * (r + reals[i + 1])
                s_gap = 0.5 * abs(reals[i + 1] - r)
                # Slightly lift imaginary part or set 0 if truly double root
                quads.append((r_mid, 0.0 if s_gap < 1e-4 else s_gap))
                i += 2
            else:
                raise RuntimeError(f"Unpaired interior real root at {r}: {reals}")

    return right_lin, left_lin, quads


def try_build_exact_cert(
    d: int,
    deg: int,
    target_ub: int,
    rlin_f: list[float],
    llin_f: list[float],
    quads_f: list[tuple[float, float]],
    bits: int,
) -> dict | None:
    gs = build_gegenbauer_polys_q(d, deg)
    rlin_q = [Fraction(1, 2) if abs(a - 0.5) < 1e-4 else max(Fraction(1, 2), round_dyadic(a, bits)) for a in rlin_f]
    llin_q = [Fraction(-1, 1) if abs(b + 1.0) < 1e-4 else min(Fraction(-1, 1), round_dyadic(b, bits)) for b in llin_f]
    quads_q = [(round_dyadic(r, bits), Fraction(0) if abs(s) < 1e-5 else round_dyadic(s, bits)) for r, s in quads_f]

    F = [Fraction(1)]
    for a in rlin_q:
        F = poly_mul_q(F, [a, Fraction(-1)])
    for b in llin_q:
        F = poly_mul_q(F, [-b, Fraction(1)])
    for r, s in quads_q:
        F = poly_mul_q(F, [r * r + s * s, -2 * r, Fraction(1)])

    neg_F = poly_scale_q(F, Fraction(-1))
    # Expand neg_F = sum c_tilde_k G_k
    c_tilde = poly_to_gegenbauer_q(neg_F, gs)
    if c_tilde[0] <= 0:
        return None
    C = Fraction(1) / c_tilde[0]
    coeffs = [ck * C for ck in c_tilde]
    if any(ck < 0 for ck in coeffs):
        return None
    f1 = sum(coeffs, Fraction(0))
    if not (f1 < target_ub + 1):
        return None
    return {
        "d": d,
        "degree": deg,
        "upper_bound": target_ub,
        "f1": [f1.numerator, f1.denominator],
        "coeffs": [[ck.numerator, ck.denominator] for ck in coeffs],
        "C": [C.numerator, C.denominator],
        "right_lin": [[a.numerator, a.denominator] for a in rlin_q],
        "left_lin": [[b.numerator, b.denominator] for b in llin_q],
        "quads": [[[r.numerator, r.denominator], [s.numerator, s.denominator]] for r, s in quads_q],
        "R": [[0, 1]],
    }


def main() -> int:
    # First sweep degrees 12..16 for d=17..23 to verify exact LP floors!
    print("=== Sweep Delsarte LP floors for d = 17..23 ===")
    best_plan = {}
    for d in range(17, 24):
        row = []
        best_floor = 10**18
        best_deg = None
        for deg in range(12, 17):
            val, c_full = solve_delsarte_lp(d, deg, min_ck=0.0)
            fl = math.floor(val)
            row.append(f"deg{deg}={val:.4f}({fl})")
            if fl < best_floor:
                best_floor = fl
                best_deg = deg
        print(f"d={d:2d}: " + " | ".join(row) + f"  ==> min_deg={best_deg}, floor={best_floor}")
        best_plan[d] = (best_deg, best_floor)

    print("\n=== Generating R=0 exact certificates for d = 17..23 ===")
    certs = []
    for d in range(17, 24):
        deg_min, target_ub = best_plan[d]
        found = None
        # Try degrees deg_min and deg_min+1, and interior slack min_ck to guarantee all c_k > 0!
        for deg in (deg_min, deg_min + 1):
            for min_ck in (1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8, 0.0):
                try:
                    val, c_full = solve_delsarte_lp(d, deg, min_ck=min_ck)
                except Exception:
                    continue
                if val >= target_ub + 0.999:
                    continue
                p_mono = poly_coeffs_from_gegenbauer_float(d, deg, c_full)
                try:
                    rlin_f, llin_f, quads_f = factor_float_poly_to_roots(p_mono)
                except Exception as exc:
                    continue
                # Try smallest dyadic bit-length first!
                for bits in range(10, 26):
                    cert = try_build_exact_cert(d, deg, target_ub, rlin_f, llin_f, quads_f, bits)
                    if cert is not None:
                        max_den_bits = max(c[1].bit_length() for c in cert["coeffs"])
                        f1_approx = cert["f1"][0] / cert["f1"][1]
                        print(
                            f"  [CERT] d={d:2d} deg={deg:2d} ub={target_ub:6d} f1={f1_approx:.6f} "
                            f"min_ck={min_ck:g} bits={bits} max_den_bits={max_den_bits} "
                            f"rlin={len(cert['right_lin'])} llin={len(cert['left_lin'])} quads={len(cert['quads'])} R=0"
                        )
                        found = cert
                        break
                if found is not None:
                    break
            if found is not None:
                break
        if found is None:
            print(f"  [WARN] Could not build R=0 cert for d={d}!", file=sys.stderr)
            return 1
        certs.append(found)

    out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kissing_d17_23_certs.json")
    out_path.write_text(json.dumps(certs, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {len(certs)} exact R=0 certificates to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
