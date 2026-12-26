#!/usr/bin/env python3
"""Generate and dual-certify (Factored-SOS + Exact Sturm) kissing-number certificates d=3..16,24."""
from fractions import Fraction
import json
import math
import numpy as np
from scipy.optimize import linprog


def gegenbauer_polys_q(d: int, max_k: int) -> list[list[Fraction]]:
    polys: list[list[Fraction]] = [[Fraction(1)]]
    if max_k >= 1:
        polys.append([Fraction(0), Fraction(1)])
    for k in range(1, max_k):
        denom = Fraction(k + d - 2)
        c1 = Fraction(2 * k + d - 2) / denom
        c2 = Fraction(k) / denom
        gk = polys[k]
        gkm1 = polys[k - 1]
        gkp1 = [Fraction(0)] * (k + 2)
        for i, v in enumerate(gk):
            gkp1[i + 1] += c1 * v
        for i, v in enumerate(gkm1):
            gkp1[i] -= c2 * v
        polys.append(gkp1)
    return polys


def poly_trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] += v
    return poly_trim(out)


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, v in enumerate(a):
        out[i] += v
    for i, v in enumerate(b):
        out[i] -= v
    return poly_trim(out)


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            if y != 0:
                out[i + j] += x * y
    return poly_trim(out)


def poly_scale(a: list[Fraction], s: Fraction) -> list[Fraction]:
    return poly_trim([x * s for x in a])


def poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv(p: list[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = poly_trim(a)
    b = poly_trim(b)
    if b == [Fraction(0)]:
        raise ZeroDivisionError("poly_divmod by zero")
    if len(a) < len(b):
        return [Fraction(0)], a
    rem = list(a)
    db = len(b) - 1
    lb = b[-1]
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        c = rem[i + db] / lb
        q[i] = c
        if c != 0:
            for j in range(db + 1):
                rem[i + j] -= c * b[j]
    return poly_trim(q), poly_trim(rem)


def poly_gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a = poly_trim(a)
    b = poly_trim(b)
    while b != [Fraction(0)]:
        _, r = poly_divmod(a, b)
        a, b = b, r
    if a != [Fraction(0)]:
        lead = a[-1]
        a = [c / lead for c in a]
    return a


def sturm_sign_changes(seq: list[list[Fraction]], x: Fraction) -> int:
    signs = []
    for p in seq:
        v = poly_eval(p, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    changes = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            changes += 1
    return changes


def sturm_count_distinct_roots(p: list[Fraction], a: Fraction, b: Fraction) -> int:
    """Count distinct real roots of square-free p in (a, b] assuming p(a)!=0, p(b)!=0."""
    p = poly_trim(p)
    if len(p) <= 1:
        return 0
    dp = poly_deriv(p)
    g = poly_gcd(p, dp)
    if len(g) > 1:
        p, r = poly_divmod(p, g)
        if r != [Fraction(0)]:
            raise RuntimeError("GCD division remainder nonzero")
        dp = poly_deriv(p)
    # Build primitive-scaled Sturm sequence (scale each poly by positive rational to keep sizes small)
    seq = [p, dp]
    while len(seq[-1]) > 1:
        _, r = poly_divmod(seq[-2], seq[-1])
        if r == [Fraction(0)]:
            break
        neg_r = [-c for c in r]
        # Scale by positive constant 1 / abs(lead) to keep bit sizes tiny while preserving sign!
        scale = abs(neg_r[-1])
        neg_r = [c / scale for c in neg_r]
        seq.append(neg_r)
    va = sturm_sign_changes(seq, a)
    vb = sturm_sign_changes(seq, b)
    return va - vb


def verify_nonneg_sturm(P: list[Fraction], lo: Fraction, hi: Fraction) -> tuple[bool, dict]:
    """Exact zero-float Sturm proof that P(t) >= 0 for ALL t in [lo, hi]."""
    # Factor out exact (t - lo) and (hi - t) multiplicities first
    rem = poly_trim(P)
    mult_lo = 0
    while poly_eval(rem, lo) == 0:
        q, r = poly_divmod(rem, [-lo, Fraction(1)])
        if r != [Fraction(0)]:
            raise RuntimeError("factor error lo")
        rem = q
        mult_lo += 1
    mult_hi = 0
    while poly_eval(rem, hi) == 0:
        q, r = poly_divmod(rem, [hi, Fraction(-1)])
        if r != [Fraction(0)]:
            raise RuntimeError("factor error hi")
        rem = q
        mult_hi += 1
    # Square-free decomposition of rem: rem = c * prod_m Q_m^m
    # Any odd-multiplicity factor Q_m MUST have 0 roots in [lo, hi] and same sign everywhere on [lo, hi]!
    # Even simpler: check square-free decomposition via Yun / repeated GCD!
    factors_odd = []
    cur = rem
    # Extract lead sign/value
    if poly_eval(rem, lo) <= 0 or poly_eval(rem, hi) <= 0:
        return False, {"reason": "endpoint_nonpos", "val_lo": str(poly_eval(rem, lo)), "val_hi": str(poly_eval(rem, hi))}
    # Full square-free factorization:
    # Let g = gcd(cur, cur'); w = cur / g (product of all distinct irreducible factors once)
    # Repeat to get multiplicities
    sf_factors = []
    tmp = cur
    while len(tmp) > 1:
        g = poly_gcd(tmp, poly_deriv(tmp))
        q, _ = poly_divmod(tmp, g)
        sf_factors.append(q)
        tmp = g
    # Exact multiplicity m factor is sf_factors[m-1] / sf_factors[m]
    mult_polys = []
    for i in range(len(sf_factors)):
        if i + 1 < len(sf_factors):
            fm, r = poly_divmod(sf_factors[i], sf_factors[i + 1])
            if r != [Fraction(0)]:
                raise RuntimeError("sf error")
        else:
            fm = sf_factors[i]
        if len(fm) > 1:
            mult_polys.append((i + 1, fm))
    # Verify every odd-multiplicity factor has 0 roots in (lo, hi)
    odd_roots = 0
    for m, fm in mult_polys:
        if m % 2 == 1:
            if poly_eval(fm, lo) == 0 or poly_eval(fm, hi) == 0:
                return False, {"reason": "odd_endpoint_root"}
            cnt = sturm_count_distinct_roots(fm, lo, hi)
            odd_roots += cnt
    # Check value at interior point (not a root)
    test_val = poly_eval(rem, lo)
    ok = (odd_roots == 0) and (test_val > 0)
    return ok, {
        "mult_lo": mult_lo,
        "mult_hi": mult_hi,
        "odd_roots_in_interval": odd_roots,
        "rem_at_lo_pos": test_val > 0,
        "mult_degrees": [(m, len(fm) - 1) for m, fm in mult_polys],
    }


def expand_in_gegenbauer(d: int, p: list[Fraction]) -> list[Fraction]:
    m = len(p) - 1
    G = gegenbauer_polys_q(d, m)
    rem = list(p)
    coeffs = [Fraction(0)] * (m + 1)
    for k in range(m, -1, -1):
        ck = rem[k] / G[k][k]
        coeffs[k] = ck
        for i in range(k + 1):
            rem[i] -= ck * G[k][i]
    return coeffs


def eval_gegenbauer_expansion(d: int, coeffs: list[Fraction]) -> list[Fraction]:
    G = gegenbauer_polys_q(d, len(coeffs) - 1)
    out = [Fraction(0)]
    for k, ck in enumerate(coeffs):
        if ck != 0:
            out = poly_add(out, poly_scale(G[k], ck))
    return out


def build_factored_sos_cert(P: list[Fraction], eps_margin: Fraction) -> dict:
    """Decompose P(t) = F(t) + R(t) with F(t) factored >=0 on [-1,1/2] and R(t) diag-dominant >=0 on [-1,1]."""
    # Shift down by eps_margin/2 before finding approximate roots
    H = list(P)
    H[0] -= eps_margin
    # np.roots expects highest degree first
    h_np = np.array([float(c) for c in reversed(H)], dtype=np.float64)
    lead = float(H[-1])
    roots = np.roots(h_np)
    # Pair complex roots and classify real roots
    used = [False] * len(roots)
    quads = []       # (r, s) representing (t - r)^2 + s^2
    right_lin = []   # alpha >= 1/2 representing (alpha - t)
    left_lin = []    # beta <= -1 representing (t - beta)

    # Sort roots so conjugate pairs are matched cleanly
    for i in range(len(roots)):
        if used[i]:
            continue
        z = roots[i]
        if abs(z.imag) > 1e-9:
            # Find conjugate partner
            best_j = -1
            best_dist = 1e9
            for j in range(i + 1, len(roots)):
                if not used[j]:
                    dist = abs(roots[j] - np.conj(z))
                    if dist < best_dist:
                        best_dist = dist
                        best_j = j
            if best_j < 0:
                raise RuntimeError("Unpaired complex root")
            used[i] = True
            used[best_j] = True
            r_val = 0.5 * (z.real + roots[best_j].real)
            s_val = abs(z.imag)
            quads.append((r_val, s_val))
        else:
            used[i] = True
            rv = float(z.real)
            if rv >= 0.5 - 1e-9:
                right_lin.append(max(rv, 0.5))
            elif rv <= -1.0 + 1e-9:
                left_lin.append(min(rv, -1.0))
            else:
                raise RuntimeError(f"Real root inside (-1, 1/2): {rv}")

    # Leading sign: prod (alpha - t) has (-1)^len(right_lin) sign on highest t power!
    expected_sign = -1 if (len(right_lin) % 2 == 1) else 1
    C_val = abs(lead)
    if (lead > 0 and expected_sign < 0) or (lead < 0 and expected_sign > 0):
        raise RuntimeError(f"Leading sign mismatch: lead={lead}, right_lin={len(right_lin)}")

    # Rationalize factors with progressively finer denominators until R is strictly diagonally dominant!
    for denom_pow in (10, 14, 18, 22, 26, 30):
        D = 1 << denom_pow
        C_q = Fraction(round(C_val * D), D)
        if C_q <= 0:
            continue
        r_lin_q = [max(Fraction(1, 2), Fraction(round(a * D), D)) for a in right_lin]
        l_lin_q = [min(Fraction(-1), Fraction(round(b * D), D)) for b in left_lin]
        quads_q = [(Fraction(round(r * D), D), abs(Fraction(round(s * D), D))) for r, s in quads]

        # Multiply exact factored polynomial F(t)
        F = [C_q]
        for a in r_lin_q:
            F = poly_mul(F, [a, Fraction(-1)])
        for b in l_lin_q:
            F = poly_mul(F, [-b, Fraction(1)])
        for r, s in quads_q:
            # (t - r)^2 + s^2 = (r^2 + s^2) - 2r t + t^2
            F = poly_mul(F, [r * r + s * s, -2 * r, Fraction(1)])

        R = poly_sub(P, F)
        q0 = R[0]
        tail_l1 = sum(abs(c) for c in R[1:])
        if q0 >= tail_l1:
            return {
                "denom_pow": denom_pow,
                "C": C_q,
                "right_lin": r_lin_q,
                "left_lin": l_lin_q,
                "quads": quads_q,
                "R": R,
                "q0": q0,
                "tail_l1": tail_l1,
                "margin": q0 - tail_l1,
            }
    raise RuntimeError("Could not achieve diagonally dominant residual")


def solve_and_certify(d: int, deg: int):
    # Special sharp anchors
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
        cert = {
            "d": 8, "deg": 6, "coeffs": cnorm, "f1": sum(cnorm), "bound": int(sum(cnorm)),
            "exact_sharp": True,
            "sos": {
                "C": Fraction(1) / c0,
                "right_lin": [Fraction(1, 2)],
                "left_lin": [Fraction(-1)],
                "quads": [(Fraction(-1, 2), Fraction(0)), (Fraction(0), Fraction(0))],
                "R": [Fraction(0)],
                "q0": Fraction(0), "tail_l1": Fraction(0), "margin": Fraction(0),
            },
            "sturm_ok": ok_s, "sturm_info": info_s,
        }
        return cert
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
        cert = {
            "d": 24, "deg": 10, "coeffs": cnorm, "f1": sum(cnorm), "bound": int(sum(cnorm)),
            "exact_sharp": True,
            "sos": {
                "C": Fraction(1) / c0,
                "right_lin": [Fraction(1, 2)],
                "left_lin": [Fraction(-1)],
                "quads": [(Fraction(-1, 2), Fraction(0)), (Fraction(-1, 4), Fraction(0)), (Fraction(0), Fraction(0)), (Fraction(1, 4), Fraction(0))],
                "R": [Fraction(0)],
                "q0": Fraction(0), "tail_l1": Fraction(0), "margin": Fraction(0),
            },
            "sturm_ok": ok_s, "sturm_info": info_s,
        }
        return cert

    # General dimension: untrusted LP oracle -> rationalize -> slack shift -> dual exact cert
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

    for _ in range(10):
        A_ub = eval_basis(ts)
        b_ub = -np.ones(len(ts), dtype=np.float64)
        res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        ck = res.x
        probe = np.linspace(-1.0, 0.5, 40001)
        vals = 1.0 + eval_basis(probe) @ ck
        max_val = float(np.max(vals))
        if max_val <= 1e-11:
            break
        local_max = np.where((vals[1:-1] > vals[:-2]) & (vals[1:-1] >= vals[2:]) & (vals[1:-1] > 1e-12))[0] + 1
        add_pts = np.unique(np.concatenate([probe[local_max], [probe[int(np.argmax(vals))]]]))
        ts = np.unique(np.concatenate([ts, add_pts]))

    f1_lp = 1.0 + float(np.sum(ck))
    target_bound = int(math.floor(f1_lp))
    slack_to_int = (target_bound + 1) - f1_lp

    # Rationalize c_k with small denominator (1024 or 4096) and add safe negative shift eps
    # Choose eps = min(0.25 * slack_to_int / target_bound, 1/2000) so f_new(1) < target_bound + 1
    # Use exact rational eps = 1 / 2^k
    # Wait: first round c_k to multiples of 1/2^14
    D_c = 1 << 14
    c_raw = [Fraction(1)] + [Fraction(max(0, round(float(v) * D_c)), D_c) for v in ck]
    # Trim trailing zero c_k
    while len(c_raw) > 1 and c_raw[-1] == 0:
        c_raw.pop()
    # Evaluate approximate max on [-1, 1/2]
    f_raw_poly = eval_gegenbauer_expansion(d, c_raw)
    f_raw_f = np.array([float(x) for x in reversed(f_raw_poly)], dtype=np.float64)
    probe = np.linspace(-1.0, 0.5, 50001)
    max_raw = float(np.max(np.polyval(f_raw_f, probe)))
    # Choose shift delta > max(0, max_raw) + safe_margin
    # Note: shifting f -> (f - delta)/(1 - delta) increases f(1) by approx delta*(f(1)-1)/(1-delta)
    # Max allowable delta: (f_raw(1) - delta)/(1 - delta) < target_bound + 1
    # => delta < (target_bound + 1 - f_raw(1)) / target_bound
    f1_raw = float(sum(c_raw))
    max_delta = (target_bound + 1.0 - f1_raw) / (target_bound + 1.0)
    # Pick delta = max(max_raw + 0.25*(max_delta - max_raw), 0.25*max_delta) rounded to clean binary fraction
    delta_f = 0.5 * max_delta
    if delta_f <= max_raw + 1e-6:
        # Need finer c_k rounding!
        D_c = 1 << 20
        c_raw = [Fraction(1)] + [Fraction(max(0, round(float(v) * D_c)), D_c) for v in ck]
        while len(c_raw) > 1 and c_raw[-1] == 0:
            c_raw.pop()
        f_raw_poly = eval_gegenbauer_expansion(d, c_raw)
        f_raw_f = np.array([float(x) for x in reversed(f_raw_poly)], dtype=np.float64)
        max_raw = float(np.max(np.polyval(f_raw_f, probe)))
        f1_raw = float(sum(c_raw))
        max_delta = (target_bound + 1.0 - f1_raw) / (target_bound + 1.0)
        delta_f = 0.5 * max_delta

    # Pick clean rational delta = 1 / N
    n_inv = max(2, int(math.ceil(1.0 / delta_f)))
    delta_q = Fraction(1, n_inv)
    # Apply exact renormalization: f_cert = (f_raw - delta_q) / (1 - delta_q)
    scale_q = Fraction(1) / (Fraction(1) - delta_q)
    c_cert = [Fraction(1)] + [v * scale_q for v in c_raw[1:]]
    f_cert = eval_gegenbauer_expansion(d, c_cert)
    P_cert = [-x for x in f_cert]
    f1_cert = sum(c_cert)
    bound_cert = int(f1_cert.numerator // f1_cert.denominator)
    if bound_cert != target_bound:
        raise RuntimeError(f"d={d}: bound_cert {bound_cert} != target {target_bound} (f1={float(f1_cert)})")

    ok_s, info_s = verify_nonneg_sturm(P_cert, Fraction(-1), Fraction(1, 2))
    if not ok_s:
        raise RuntimeError(f"d={d}: Sturm failed! {info_s}")

    # Compute exact min estimate of P_cert on [-1, 1/2] for SOS margin
    P_f = np.array([float(x) for x in reversed(P_cert)], dtype=np.float64)
    min_P = float(np.min(np.polyval(P_f, probe)))
    eps_margin = Fraction(1, max(10, int(math.ceil(2.0 / min_P))))
    sos = build_factored_sos_cert(P_cert, eps_margin)

    return {
        "d": d, "deg": len(c_cert) - 1, "coeffs": c_cert, "f1": f1_cert, "bound": bound_cert,
        "exact_sharp": False, "sos": sos, "sturm_ok": ok_s, "sturm_info": info_s,
    }


if __name__ == "__main__":
    degs = {3: 9, 4: 9, 5: 10, 6: 10, 7: 11, 8: 6, 9: 11, 10: 11, 11: 11, 12: 12, 13: 12, 14: 13, 15: 13, 16: 14, 24: 10}
    for d in [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24]:
        cert = solve_and_certify(d, degs[d])
        sos = cert["sos"]
        print(
            f"CERT d={d:2d} deg={cert['deg']:2d} | bound={cert['bound']:6d} (f1={float(cert['f1']):11.5f}) "
            f"| sturm={cert['sturm_ok']} | SOS: R={len(sos['right_lin'])} L={len(sos['left_lin'])} Q={len(sos['quads'])} "
            f"denom=2^{sos.get('denom_pow', 0)} margin={float(sos['margin']):.2e}"
        )
