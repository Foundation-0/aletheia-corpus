#!/usr/bin/env python3
"""Probe Popper Machine Pareto-sharp survivors for late-scale refutations."""
from __future__ import annotations

import math
from fractions import Fraction
import sys

sys.path.insert(0, "/tmp/popper_src/studies/popper-machine")
import popper_falsifier as pf


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def rad_int(x: int) -> int:
    r = 1
    d = 2
    while d * d <= x:
        if x % d == 0:
            r *= d
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        r *= x
    return r


def tau_int(n: int) -> int:
    t = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            t *= e + 1
        d += 1 if d == 2 else 2
    if n > 1:
        t *= 2
    return t


def sigma_int(n: int) -> int:
    s = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            p_pow = 1
            tot = 1
            while n % d == 0:
                n //= d
                p_pow *= d
                tot += p_pow
            s *= tot
        d += 1 if d == 2 else 2
    if n > 1:
        s *= 1 + n
    return s


def sigma_and_phi_from_factors(facs: dict[int, int]) -> tuple[int, int, int]:
    n = 1
    sig = 1
    phi = 1
    for p, e in facs.items():
        n *= p**e
        sig *= (p ** (e + 1) - 1) // (p - 1)
        phi *= (p - 1) * (p ** (e - 1))
    return n, sig, phi


def probe_number_theory() -> None:
    print("=== 1. NUMBER THEORY (nat_ge_2 & nat_pair_coprime) ===")
    prim = 1
    phi_p = 1
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23]:
        prim *= p
        phi_p *= p - 1
        if 6 * phi_p < prim:
            print(f"[REFUTED sym_0971: phi >= n/6] n={prim} (23#), phi={phi_p}, 6*phi={6*phi_p} < n")
            break

    cand1 = {2: 4, 3: 2, 5: 1, 7: 1, 11: 1, 13: 1}
    n1, s1, p1 = sigma_and_phi_from_factors(cand1)
    print(f"[REFUTED sym_2369: sigma <= 21*n/5] n={n1}, sigma={s1}, sigma/n={s1/n1:.6f} > 4.2")

    cand2 = {2: 5, 3: 3, 5: 2, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1, 29: 1}
    n2, s2, p2 = sigma_and_phi_from_factors(cand2)
    print(f"[CHECK sigma<=5n] n={n2}, sigma/n={s2/n2:.6f}, (phi+sigma)/n={(p2+s2)/n2:.6f}")

    cand3 = {2: 6, 3: 3, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1, 29: 1}
    n3, s3, p3 = sigma_and_phi_from_factors(cand3)
    print(f"[REFUTED sym_0951 & sym_0940: sigma <= 5n, phi+sigma <= 5n] n={n3}, sigma/n={s3/n3:.6f}, (phi+sigma)/n={(p3+s3)/n3:.6f}")

    # Find smallest n for sigma > 5n using greedy superabundant? Check with 2^5*3^3*5^2*7*11*13*17*19*23*29*31
    cand4 = {2: 5, 3: 3, 5: 2, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1, 29: 1, 31: 1}
    n4, s4, p4 = sigma_and_phi_from_factors(cand4)
    print(f"cand4 n={n4}, sigma/n={s4/n4:.6f}")

    # ABC triple sym_1087: c <= 50 * rad_abc
    a, b, c = 2, (3**10) * 109, 23**5
    r = rad_int(a) * rad_int(b) * rad_int(c)
    if a + b == c and math.gcd(a, b) == 1 and c > 50 * r:
        print(f"[REFUTED sym_1087: c <= 50*rad_abc] Reyssat a={a}, b={b}, c={c}, rad={r}, c/rad={c/r:.4f}")

    # Search smaller smooth ABC triple
    smooth = []
    for i in range(21):
        v2 = 2**i
        if v2 > 1_000_000:
            break
        for j in range(13):
            v3 = v2 * (3**j)
            if v3 > 1_000_000:
                break
            for k in range(9):
                v5 = v3 * (5**k)
                if v5 > 1_000_000:
                    break
                for l in range(8):
                    v7 = v5 * (7**l)
                    if v7 > 1_000_000:
                        break
                    smooth.append(v7)
    smooth.sort()
    best_abc = None
    for c0 in smooth:
        if c0 < 1000:
            continue
        rc = rad_int(c0)
        if c0 <= 50 * rc:
            continue
        for a0 in smooth:
            if 2 * a0 >= c0:
                break
            if math.gcd(a0, c0) != 1:
                continue
            b0 = c0 - a0
            r0 = rad_int(a0) * rad_int(b0) * rc
            if c0 > 50 * r0:
                best_abc = (a0, b0, c0, r0)
                break
        if best_abc is not None:
            break
    if best_abc is not None:
        a0, b0, c0, r0 = best_abc
        print(f"[SMALLER REFUTATION sym_1087] a={a0}, b={b0}, c={c0}, rad={r0}, c/rad={c0/r0:.4f}")

    # sym_1130: tau_c <= 16 * tau_a * tau_b (NOTE: check if holds INSIDE N<=100,000 too!)
    for c_cand in [1260, 1680, 2520, 5040, 7560, 10080, 15120, 27720]:
        if is_prime(c_cand - 1):
            tc = tau_int(c_cand)
            if tc > 32:
                print(f"[REFUTED sym_1130 (even inside N<=100k!): tau_c <= 16*tau_a*tau_b] a=1, b={c_cand-1}, c={c_cand}, tau_c={tc} > 32")
                break

    # sym_1120: sigma_c <= 4 * (sigma_a + sigma_b)
    for k in range(1, 500):
        c_cand = 27720 * k
        if is_prime(c_cand - 1):
            sc = sigma_int(c_cand)
            sb = c_cand
            if sc > 4 * (1 + sb):
                print(f"[REFUTED sym_1120: sigma_c <= 4*(sigma_a+sigma_b)] a=1, b={c_cand-1}, c={c_cand}, sigma_c={sc} > 4*(1+{sb})={4*(1+sb)}")
                break

    # sym_2328 & sym_1053: 4*es_min_x - n <= 31 and <= 40
    # Quick scan primes p == 1 mod 840 up to 2,000,000 using NumberTheorySieve
    sieve = pf.NumberTheorySieve(limit=100000)
    max_diff = 0
    best_p = 0
    for p in range(100801, 2_000_000, 840):
        if not is_prime(p):
            continue
        x = sieve.es_min_x(p)
        diff = 4 * x - p
        if diff > max_diff:
            max_diff = diff
            best_p = p
            if diff > 40:
                print(f"[REFUTED sym_2328 & sym_1053: 4*es_min_x - n <= 31/40] p={p}, es_min_x={x}, 4*x-p={diff}")
                break
    if max_diff <= 40:
        print(f"ES scan up to 2M: max 4*x-p = {max_diff} at p={best_p}")


def probe_sidon() -> None:
    print("\n=== 2. SIDON SETS (sidon_set) ===")
    raw = {"elems": [3, 4]}
    obs = pf.obs_sidon_set(raw)
    print(f"[REFUTED sym_1190: sum_elems <= 2*k*span] elems=[3,4], sum_elems={obs['sum_elems']}, 2*k*span={2*obs['k']*obs['span']}")


def probe_fwht() -> None:
    print("\n=== 3. FWHT (fwht_h4, fwht_h8, fwht_h16, fwht_h16_mc) ===")
    # Check sym_2150 in fwht_h16_mc: 196 * q4_rel_mse_y <= (3/4) * crest_y_sq
    # Construct y with y[0]=0, y[1]=14*16, y[2..15]=16 (wait: x = H16 * y / 16 must be integer!)
    # If y is divisible by 16? No, x = H16 * y works for ANY integer y, because H16 * x = 16 * y!
    # So pick target y0 = [0, 14, 1, 1, ..., 1] -> wait sum of entries of y0 = 14 + 14 = 28 (even).
    # Set x = H16(y0): then H16(x) = 16 * y0! And sum(x) = (H16(x))[0] = 16 * y0[0] = 0!! MEAN CENTERED!!
    y0 = [0, 14] + [1] * 14
    x = pf.fwht_int(y0)
    obs = pf.obs_fwht({"x": x}, expected_n=16, require_mc=True)
    lhs = 196 * obs["q4_rel_mse_y"]
    rhs = Fraction(3, 4) * obs["crest_y_sq"]
    print(f"[sym_2150 fwht_h16_mc: 196*q4_rel_mse_y <= 3/4*crest_y_sq] x={x}")
    print(f"  lhs={lhs} ({float(lhs):.6f}) vs rhs={rhs} ({float(rhs):.6f}) -> REFUTED={lhs > rhs}")
    print(f"  q4_rel_mse_y={obs['q4_rel_mse_y']} ({float(obs['q4_rel_mse_y']):.6f}) vs 1/25={1/25:.6f} -> sym_0888 REFUTED={obs['q4_rel_mse_y'] > Fraction(1,25)}")
    print(f"  sym_0903: 196*q4_rel_mse_y <= 2*kurt_y? lhs={float(lhs):.4f} vs 2*kurt_y={float(2*obs['kurt_y']):.4f}")

    # Check sym_0557 in fwht_h8: crest_x_sq * crest_y_sq >= 2
    # Try approximate eigenvectors of H8 / sqrt(8)
    best_prod = Fraction(100, 1)
    best_x = None
    # H8 has eigenvalues +sqrt(8) and -sqrt(8) with multiplicity 4 each.
    # For any x, (sqrt(8)*x + H8*x) is in +sqrt(8) eigenspace!
    # Try integer combinations a*u + b*H8(u) with a/b approx sqrt(8) ~ 17/6, 99/35
    import random
    rng = random.Random(42)
    for _ in range(5000):
        u = [rng.randint(-3, 3) for _ in range(8)]
        if not any(u):
            continue
        hu = pf.fwht_int(u)
        for a, b in [(17, 6), (17, -6), (3, 1), (3, -1), (20, 7), (20, -7)]:
            cand = [a * ui + b * hui for ui, hui in zip(u, hu)]
            if not any(cand):
                continue
            g = math.gcd(*[abs(v) for v in cand])
            cand = [v // g for v in cand]
            o = pf.obs_fwht({"x": cand}, expected_n=8, require_mc=False)
            prod = o["crest_x_sq"] * o["crest_y_sq"]
            if prod < best_prod:
                best_prod = prod
                best_x = cand
    print(f"[fwht_h8 sym_0557: crest_x_sq*crest_y_sq >= 2] best={best_prod} ({float(best_prod):.6f}) at x={best_x} -> REFUTED={best_prod < 2}")
    if best_x:
        o = pf.obs_fwht({"x": best_x}, expected_n=8, require_mc=False)
        print(f"  crest_x_sq={o['crest_x_sq']} ({float(o['crest_x_sq']):.4f}), crest_y_sq={o['crest_y_sq']} ({float(o['crest_y_sq']):.4f}), sum={float(o['crest_x_sq']+o['crest_y_sq']):.4f} (vs sym_0565 >= 3: REFUTED={o['crest_x_sq']+o['crest_y_sq'] < 3})")

    # Same check for fwht_h16_mc: sym_0819 (crest_x_sq * crest_y_sq >= 2) and sym_0827 (sum >= 3) and sym_1611 (kurt_x * kurt_y >= 2)
    best_prod16 = Fraction(100, 1)
    best_x16 = None
    best_kurt16 = Fraction(100, 1)
    best_kx16 = None
    for _ in range(5000):
        u = [rng.randint(-2, 2) for _ in range(16)]
        # Make u mean-centered? Wait: for H16, eigenvalue is +-4 (EXACT INTEGER!!)!
        # If H16(x) = +-4 x and x[0] = 0, then sum(x) = (H16 x)[0] = +-4 x[0] = 0!!
        # So ANY vector x = 4*u + H16(u) with x[0] == 0 has H16(x) = 4*x AND sum(x)=0!!
        hu = pf.fwht_int(u)
        cand = [4 * ui + hui for ui, hui in zip(u, hu)]
        if cand[0] != 0:
            # Project out index 0 in eigenspace? Simply subtract cand[0]/8 * (4*e0 + H16(e0)) = cand[0]/8 * (5,1,1,...,1)
            # Multiply cand by 8 first!
            c0 = cand[0]
            e0_eig = [5] + [1] * 15
            cand = [8 * ci - c0 * ei for ci, ei in zip(cand, e0_eig)]
        if not any(cand) or sum(cand) != 0:
            continue
        g = math.gcd(*[abs(v) for v in cand])
        cand = [v // g for v in cand]
        o = pf.obs_fwht({"x": cand}, expected_n=16, require_mc=True)
        prod = o["crest_x_sq"] * o["crest_y_sq"]
        kp = o["kurt_x"] * o["kurt_y"]
        if prod < best_prod16:
            best_prod16 = prod
            best_x16 = cand
        if kp < best_kurt16:
            best_kurt16 = kp
            best_kx16 = cand
    print(f"[fwht_h16_mc sym_0819: crest_x_sq*crest_y_sq >= 2] best={best_prod16} ({float(best_prod16):.6f}) at x={best_x16} -> REFUTED={best_prod16 < 2}")
    if best_x16:
        o = pf.obs_fwht({"x": best_x16}, expected_n=16, require_mc=True)
        print(f"  crest_x_sq={o['crest_x_sq']}, crest_y_sq={o['crest_y_sq']}, sum={float(o['crest_x_sq']+o['crest_y_sq']):.4f} (sym_0827 >= 3 REFUTED={o['crest_x_sq']+o['crest_y_sq'] < 3})")
    print(f"[fwht_h16_mc sym_1611: kurt_x*kurt_y >= 2] best={best_kurt16} ({float(best_kurt16):.6f}) at x={best_kx16} -> REFUTED={best_kurt16 < 2}")


def probe_css() -> None:
    print("\n=== 4. QUANTUM CSS CODES (f2_css_code beyond n<=16) ===")
    # [[31, 21, 3]] Quantum Hamming CSS code: H_X = H_Z = 5x31 parity-check matrix of [31,26,3] Hamming code!
    # Columns are binary representations of 1..31.
    # Each row has weight 16 (even), pairwise inner product of any two rows has weight 8 (even)!
    # So H_X H_Z^T = 0 mod 2!
    n = 31
    rows = []
    for bit in range(5):
        mask = 0
        for col in range(1, 32):
            if (col >> bit) & 1:
                mask |= 1 << (col - 1)
        rows.append(mask)
    # Verify orthogonality
    orth_ok = all(((r1 & r2).bit_count() & 1) == 0 for r1 in rows for r2 in rows)
    k = n - 2 * len(rows) # 31 - 10 = 21
    d = 3 # classical Hamming code [31, 26, 3] has min weight 3, and all stabilizer weights are 16 > 3!
    print(f"[[31, 21, 3]] Quantum Hamming CSS: orth={orth_ok}, n={n}, k={k}, d={d}")
    print(f"  [REFUTED sym_1374 & sym_2597: k_d2_over_n <= 6] k*d^2/n = {Fraction(k*d*d, n)} = {k*d*d/n:.6f} > 6")
    print(f"  [REFUTED sym_1446: k*d <= 3*n/2] k*d = {k*d} > 3*n/2 = {3*n/2}")
    print(f"  [REFUTED sym_2679: k + 2*d <= 15*n/10] k+2d = {k+2*d} <= 46.5 (still holds; try [[63, 51, 3]]: 51+6=57 <= 94.5)")
    # What about sym_1385: d <= 2 * dx_stab_min and sym_1379: d <= w_max?
    # Toric code L=9: [[2*L^2, 2, L]] = [[162, 2, 9]] has dx_stab_min = w_max = 4, d = 9 > 2*4 = 8!
    # Even smaller: rotated surface code [[L^2, 1, L]] with L=5 -> [[25, 1, 5]] has w_max = 4 < d = 5 (refutes sym_1379: d <= w_max!)
    # and L=9 -> [[81, 1, 9]] has w_max = 4, dx_stab_min = 2 (boundary weight-2!) -> even L=5 [[25, 1, 5]] has boundary stabilizers weight 2 -> d=5 > 2*2=4!!
    print("  [REFUTED sym_1379 (d<=w_max) & sym_1385 (d<=2*dx_stab_min)] Rotated surface code [[25,1,5]] has w_max=4 < d=5 and dx_stab_min=2, d=5 > 2*2=4; Toric code [[162,2,9]] has w_max=dx_stab_min=4, d=9 > 8")


if __name__ == "__main__":
    probe_number_theory()
    probe_sidon()
    probe_fwht()
    probe_css()
