#!/usr/bin/env python3
"""Inverse Root-First Exact Rational Delsarte Kissing-Number Certificate Builder (d=3..16,24)."""
from fractions import Fraction
import math
import numpy as np
from scipy.optimize import linprog

from cert_kissing_test import (
    gegenbauer_polys_q, poly_add, poly_sub, poly_mul, poly_scale,
    poly_eval, expand_in_gegenbauer, eval_gegenbauer_expansion,
    verify_nonneg_sturm,
)


def solve_delsarte_lp_high_prec(d: int, deg: int):
    G_q = gegenbauer_polys_q(d, deg)
    G_f = [np.array([float(x) for x in p], dtype=np.float64) for p in G_q]

    def eval_basis(ts: np.ndarray) -> np.ndarray:
        M = np.zeros((len(ts), deg), dtype=np.float64)
        for k in range(1, deg + 1):
            acc = np.zeros_like(ts)
            for c in reversed(G_f[k]):
                acc = acc * ts + c
            M[:, k - 1] = acc
        return M

    theta = np.linspace(0.0, math.pi, 2001)
    ts = np.unique(np.concatenate([-0.25 + 0.75 * np.cos(theta), np.linspace(-1.0, 0.5, 1001)]))
    c_obj = np.ones(deg, dtype=np.float64)
    bounds = [(0.0, None)] * deg

    for _ in range(12):
        A_ub = eval_basis(ts)
        b_ub = -np.ones(len(ts), dtype=np.float64)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        ck = res.x
        probe = np.linspace(-1.0, 0.5, 50001)
        vals = 1.0 + eval_basis(probe) @ ck
        max_val = float(np.max(vals))
        if max_val <= 1e-12:
            break
        local_max = np.where((vals[1:-1] > vals[:-2]) & (vals[1:-1] >= vals[2:]) & (vals[1:-1] > 1e-12))[0] + 1
        add_pts = np.unique(np.concatenate([probe[local_max], [probe[int(np.argmax(vals))]]]))
        ts = np.unique(np.concatenate([ts, add_pts]))

    return ck, 1.0 + float(np.sum(ck))


def build_root_first_cert(d: int, deg: int):
    if d == 8:
        P = poly_mul([Fraction(1, 2), Fraction(-1)], [Fraction(1), Fraction(1)])
        for r in (Fraction(-1, 2), Fraction(0)):
            fac = [-r, Fraction(1)]
            P = poly_mul(P, poly_mul(fac, fac))
        c = expand_in_gegenbauer(8, [-x for x in P])
        c0 = c[0]
        cnorm = [x / c0 for x in c]
        P_norm = poly_scale(P, Fraction(1) / c0)
        ok_s, info_s = verify_nonneg_sturm(P_norm, Fraction(-1), Fraction(1, 2))
        return {
            "d": 8, "deg": 6, "coeffs": cnorm, "f1": sum(cnorm), "bound": 240,
            "C": Fraction(1) / c0, "right_lin": [Fraction(1, 2)], "left_lin": [Fraction(-1)],
            "quads": [(Fraction(-1, 2), Fraction(0)), (Fraction(0), Fraction(0))],
            "R": [Fraction(0)], "sturm_ok": ok_s, "denom_pow": 1,
        }
    if d == 24:
        P = poly_mul([Fraction(1, 2), Fraction(-1)], [Fraction(1), Fraction(1)])
        for r in (Fraction(-1, 2), Fraction(-1, 4), Fraction(0), Fraction(1, 4)):
            fac = [-r, Fraction(1)]
            P = poly_mul(P, poly_mul(fac, fac))
        c = expand_in_gegenbauer(24, [-x for x in P])
        c0 = c[0]
        cnorm = [x / c0 for x in c]
        P_norm = poly_scale(P, Fraction(1) / c0)
        ok_s, info_s = verify_nonneg_sturm(P_norm, Fraction(-1), Fraction(1, 2))
        return {
            "d": 24, "deg": 10, "coeffs": cnorm, "f1": sum(cnorm), "bound": 196560,
            "C": Fraction(1) / c0, "right_lin": [Fraction(1, 2)], "left_lin": [Fraction(-1)],
            "quads": [(Fraction(-1, 2), Fraction(0)), (Fraction(-1, 4), Fraction(0)), (Fraction(0), Fraction(0)), (Fraction(1, 4), Fraction(0))],
            "R": [Fraction(0)], "sturm_ok": ok_s, "denom_pow": 2,
        }

    ck, f1_lp = solve_delsarte_lp_high_prec(d, deg)
    target = int(math.floor(f1_lp))

    # Build float polynomial P_lp = -f_lp(t) + tiny_shift so roots separate cleanly off [-1, 1/2]
    # Trim tiny trailing coefficients
    eff_deg = deg
    while eff_deg > 1 and ck[eff_deg - 1] < 1e-8:
        eff_deg -= 1
    G_q = gegenbauer_polys_q(d, eff_deg)
    f_lp_poly = np.zeros(eff_deg + 1, dtype=np.float64)
    f_lp_poly[0] = 1.0
    for k in range(1, eff_deg + 1):
        for i, v in enumerate(G_q[k]):
            f_lp_poly[i] += ck[k - 1] * float(v)
    P_lp = -f_lp_poly
    # Add tiny positive constant so all interior double roots split into complex conjugate pairs
    shift = 1e-6 * max(1.0, float(abs(P_lp[-1]))) / (1000.0 if d >= 12 else 10.0)
    # Better: shift by 1e-5 so P_lp(t) >= 1e-5 on [-1, 1/2]
    P_lp[0] += 1e-5

    roots = np.roots(P_lp[::-1])
    used = [False] * len(roots)
    quads = []
    right_lin = []
    left_lin = []
    for i in range(len(roots)):
        if used[i]:
            continue
        z = roots[i]
        if abs(z.imag) > 1e-7:
            best_j = min((j for j in range(i + 1, len(roots)) if not used[j]),
                         key=lambda j: abs(roots[j] - np.conj(z)))
            used[i] = True
            used[best_j] = True
            quads.append((0.5 * (z.real + roots[best_j].real), abs(z.imag)))
        else:
            used[i] = True
            rv = float(z.real)
            if rv >= 0.5 - 1e-4:
                right_lin.append(max(rv, 0.5))
            elif rv <= -1.0 + 1e-4:
                left_lin.append(min(rv, -1.0))
            else:
                # Near double root on (-1, 1/2): pair with nearest remaining real root!
                best_j = min((j for j in range(i + 1, len(roots)) if not used[j] and abs(roots[j].imag) <= 1e-7),
                             key=lambda j: abs(roots[j].real - rv))
                used[best_j] = True
                quads.append((0.5 * (rv + float(roots[best_j].real)), 0.0))

    # Try smallest dyadic denominator 2^p so that exact inverse construction hits target bound!
    for p in range(6, 24):
        D = 1 << p
        r_lin_q = [max(Fraction(1, 2), Fraction(round(a * D), D)) for a in right_lin]
        l_lin_q = [min(Fraction(-1), Fraction(round(b * D), D)) for b in left_lin]
        quads_q = [(Fraction(round(r * D), D), abs(Fraction(round(s * D), D))) for r, s in quads]

        # Build monic-like exact F(t) (C = 1 before normalizing by gamma_0 - M)
        F = [Fraction(1)]
        for a in r_lin_q:
            F = poly_mul(F, [a, Fraction(-1)])
        for b in l_lin_q:
            F = poly_mul(F, [-b, Fraction(1)])
        for r, s in quads_q:
            F = poly_mul(F, [r * r + s * s, -2 * r, Fraction(1)])

        # Expand -F(t) in Gegenbauer basis
        gamma = expand_in_gegenbauer(d, [-x for x in F])
        if gamma[0] <= 0:
            continue
        # Repair any negative gamma_k (k >= 1) by adding E(t) = sum_{gamma_k < 0} (-gamma_k) G_k(t)
        E = [Fraction(0)]
        for k in range(1, len(gamma)):
            if gamma[k] < 0:
                E = poly_add(E, poly_scale(G_q[k], -gamma[k]))
        e0 = E[0]
        tail_l1 = sum(abs(c) for c in E[1:])
        M = e0 + tail_l1
        denom0 = gamma[0] - M
        if denom0 <= 0:
            continue

        # Normalized Gegenbauer coeffs c_cert
        c_cert = [Fraction(1)]
        for k in range(1, len(gamma)):
            c_cert.append(Fraction(0) if gamma[k] < 0 else gamma[k] / denom0)
        f1 = sum(c_cert)
        bound = int(f1.numerator // f1.denominator)
        if bound == target:
            # Verify exact algebraic identity: -f_cert(t) = (1/denom0)*F(t) + R(t)
            # where R(t) = (1/denom0)*(M - E(t))
            scale = Fraction(1) / denom0
            F_scaled = poly_scale(F, scale)
            R_poly = poly_scale(poly_sub([M], E), scale)
            f_cert = eval_gegenbauer_expansion(d, c_cert)
            P_cert = [-x for x in f_cert]
            if poly_add(F_scaled, R_poly) != P_cert:
                raise RuntimeError("Identity mismatch!")
            # Check diagonal dominance of R_poly
            q0 = R_poly[0]
            rl1 = sum(abs(x) for x in R_poly[1:])
            if q0 < rl1:
                raise RuntimeError("R not diagonally dominant!")
            # Independent exact Sturm verification!
            ok_s, info_s = verify_nonneg_sturm(P_cert, Fraction(-1), Fraction(1, 2))
            if not ok_s:
                raise RuntimeError(f"Sturm failed d={d}: {info_s}")
            return {
                "d": d, "deg": len(c_cert) - 1, "coeffs": c_cert, "f1": f1, "bound": bound,
                "C": scale, "right_lin": r_lin_q, "left_lin": l_lin_q, "quads": quads_q,
                "R": R_poly, "sturm_ok": ok_s, "denom_pow": p,
                "nz_neg_repaired": sum(1 for k in range(1, len(gamma)) if gamma[k] < 0),
                "max_bits_c": max(max(x.numerator.bit_length(), x.denominator.bit_length()) for x in c_cert),
            }
    raise RuntimeError(f"Could not certify d={d} at target={target}")


if __name__ == "__main__":
    # First check if deg=16 improves any bound in d=3..16
    degs = {3: 9, 4: 9, 5: 10, 6: 10, 7: 11, 8: 6, 9: 11, 10: 11, 11: 11, 12: 12, 13: 12, 14: 13, 15: 13, 16: 14, 24: 10}
    for d in [3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16]:
        _, f16 = solve_delsarte_lp_high_prec(d, 16)
        _, fd = solve_delsarte_lp_high_prec(d, degs[d])
        if int(math.floor(f16)) < int(math.floor(fd)):
            print(f"NOTE: d={d} improves with deg=16: {fd:.4f} -> {f16:.4f}")
            degs[d] = 16
    print("=== BUILDING ROOT-FIRST EXACT CERTIFICATES ===")
    for d in [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24]:
        cert = build_root_first_cert(d, degs[d])
        print(
            f"d={d:2d} deg={cert['deg']:2d} | tau<={cert['bound']:6d} (f1={float(cert['f1']):11.5f}) "
            f"| root_D=2^{cert['denom_pow']:2d} | R={len(cert['right_lin'])} L={len(cert['left_lin'])} Q={len(cert['quads'])} "
            f"| repaired={cert.get('nz_neg_repaired', 0)} | max_bits={cert.get('max_bits_c', 0):3d} | sturm={cert['sturm_ok']}"
        )
