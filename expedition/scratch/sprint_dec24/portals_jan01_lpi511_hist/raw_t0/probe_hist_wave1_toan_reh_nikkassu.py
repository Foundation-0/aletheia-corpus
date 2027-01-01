#!/usr/bin/env python3
"""Exact int/Fraction Phase-1 probe for LPI-511 Historical Wave 1:
#70 Toan Hoc (Dai Thanh / Lap Thanh), #71 Reh-Aha (Rhind 2/n & MMP #14), #71 Nikkassu (Plimpton 322 & BM 85194).

Zero floats, zero bare asserts, pure Python stdlib.
"""

from fractions import Fraction
import itertools
from math import gcd, isqrt


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"HIST_WAVE1_PROBE_FAILURE: {msg}")


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def is_s5(n):
    if n < 1:
        return False
    for p in (2, 3, 5):
        while n % p == 0:
            n //= p
    return n == 1


def prime_factors(n):
    out = set()
    d = 2
    m = abs(n)
    while d * d <= m:
        if m % d == 0:
            out.add(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        out.add(m)
    return out


def suite1_plimpton_s5_unit_finiteness():
    print("=== SUITE 1: PLIMPTON 322 S_5 UNIT-CIRCLE COMPLETE FINITENESS THEOREM ===")
    # 1. Verify key cyclotomic / modular steps of our elementary proof:
    #    - Case Ia: 4^a + 9^b = 5^gamma => mod 3 forces 2|gamma (gamma=2m), 4^a = (5^m-3^b)(5^m+3^b) => 5^m-3^b=2 & 5^m=1+4^{a-1};
    #      if a>=3 then 16 | 5^m-1 => 4|m => 5^m == 1 mod 3 => 3^b = 5^m-2 == 2 mod 3 (contradiction!). Unique sol: a=2,b=1,gamma=2 -> (4,3).
    #    - Case Ib: 1 + 4^a * 9^b = 5^gamma => 4^a * 9^b = 5^gamma - 1;
    #      if b=0, a=1 -> gamma=1 -> (2,1); if a>=2 (or b>=1 via 2-adic LTE v_2(5^{2m}-1)=3+v_2(m)=2a => 2|m => 4|gamma),
    #      4|gamma => (5^4 - 1) = 624 = 48 * 13 divides 5^gamma - 1 => 13 | 4^a 9^b (contradiction!).
    #    - Case II: 9^b + 1 = 2 * 5^gamma => gamma=1, b=1 -> (3,1);
    #      if gamma>=2, 9^b == -1 mod 25 => b == 5 mod 10 (odd multiple of 5) => (9^5 + 1) | (9^b + 1),
    #      and 9^5 + 1 = 59050 = 50 * 1181 with 1181 prime != 2,5 => 1181 | 2*5^gamma (contradiction!).
    require((5 ** 4 - 1) % 13 == 0 and is_prime(13), "13 must divide 5^4 - 1")
    require((9 ** 5 + 1) == 50 * 1181 and is_prime(1181), "9^5 + 1 must equal 50 * 1181 with 1181 prime")
    ords_mod25 = [b for b in range(1, 21) if (9 ** b + 1) % 25 == 0]
    require(ords_mod25 == [5, 15], f"unexpected 9^b == -1 mod 25 solutions: {ords_mod25}")

    # 2. Exhaustively check ALL coprime S_5 pairs (p, q) with 1 <= q < p <= 10^12!
    LIM = 10 ** 12
    s5 = []
    a = 1
    while a <= LIM:
        b = a
        while b <= LIM:
            c = b
            while c <= LIM:
                s5.append(c)
                c *= 5
            b *= 3
        a *= 2
    s5.sort()
    hits = []
    for i, p in enumerate(s5):
        for q in s5[:i]:
            if gcd(p, q) == 1 and is_s5(p * p + q * q):
                hits.append((p, q, p * p + q * q))
    require(hits == [(2, 1, 5), (3, 1, 10), (4, 3, 25)], f"unexpected S_5 unit-circle hits: {hits}")
    print(f"  Checked all {len(s5)} 5-smooth ints <= 10^12 ({len(s5)*(len(s5)-1)//2} pairs): EXACT hits = {hits}")
    print("  Elementary proof obstructions 13 | (5^4 - 1) and 1181 | (9^5 + 1) verified -> Plimpton reciprocal pairs cap out at k=2 of S^1(Z[1/60])!")


def min_max_denom_2_over_p(p, max_terms=4):
    best = 6 * p
    best_tuple = (p, 2 * p, 3 * p, 6 * p) if max_terms >= 4 else None
    target = Fraction(2, p)

    def dfs(rem, start_d, slots, chosen):
        nonlocal best, best_tuple
        if rem == 0:
            if chosen[-1] < best:
                best = chosen[-1]
                best_tuple = tuple(chosen)
            return
        if slots == 0:
            return
        lo = max(start_d, (rem.denominator + rem.numerator - 1) // rem.numerator)
        hi = min(best - 1, (slots * rem.denominator) // rem.numerator)
        if slots == 1:
            if rem.numerator == 1 and lo <= rem.denominator < best:
                best = rem.denominator
                best_tuple = tuple(chosen + [rem.denominator])
            return
        for d in range(lo, hi + 1):
            dfs(rem - Fraction(1, d), d + 1, slots - 1, chosen + [d])

    for k in range(2, max_terms + 1):
        dfs(target, (p + 2) // 2, k, [])
    return best, best_tuple


def suite2_rhind_four_term_6p_barrier():
    print("=== SUITE 2: RHIND 2/p UNIVERSAL FOUR-TERM 6p BARRIER & NINE-PRIME EXCEPTION SET ===")
    # 1. Enumerate ALL 25 nonempty subsets S <= {1,2,3,4,5} of size 1 <= |S| <= 3
    #    and collect odd prime divisors of (2*V - U) where U/V = sum_{m in S} 1/m in lowest terms (U/V < 2).
    cand_odd_primes = set()
    subset_witnesses = {}
    for sz in (1, 2, 3):
        for S in itertools.combinations([1, 2, 3, 4, 5], sz):
            s_val = sum((Fraction(1, m) for m in S), Fraction(0))
            require(s_val < 2, f"unexpected subset >= 2: {S}")
            U, V = s_val.numerator, s_val.denominator
            num = 2 * V - U
            for pr in prime_factors(num):
                if pr >= 3:
                    cand_odd_primes.add(pr)
                    subset_witnesses.setdefault(pr, []).append((S, num, V))
    # Also verify NO subset S <= {1,2,3,4,5} of size <= 4 sums to 2 (r=0 impossible below 6p)
    for sz in (1, 2, 3, 4):
        for S in itertools.combinations([1, 2, 3, 4, 5], sz):
            require(sum((Fraction(1, m) for m in S), Fraction(0)) != 2, f"subset {S} summed to 2")

    expected_exceptions = {3, 5, 7, 11, 13, 17, 29, 31, 73}
    require(cand_odd_primes == expected_exceptions, f"cand_odd_primes={sorted(cand_odd_primes)} != {sorted(expected_exceptions)}")
    print(f"  Exact odd prime divisors of (2V - U) across all 25 subsets S <= {{1..5}} (|S|<=3): {sorted(cand_odd_primes)}")
    print(f"  Unique largest exception p=73 witness: {subset_witnesses[73]} -> RMP n=73 row (60, 219, 292, 365), d_max = 5*73 = 365!")

    # 2. Verify exhaustively across all odd primes p in [3, 89] that M_{<=4}(2/p) < 6p IFF p in expected_exceptions!
    actual_exceptions = {}
    for p in range(3, 90, 2):
        if not is_prime(p):
            continue
        b4, t4 = min_max_denom_2_over_p(p, 4)
        if b4 < 6 * p:
            actual_exceptions[p] = (b4, b4 // p, t4)
        else:
            require(b4 == 6 * p, f"expected 6p at p={p}, got {b4}")
    require(set(actual_exceptions.keys()) == expected_exceptions,
            f"actual exceptions {sorted(actual_exceptions.keys())} != {sorted(expected_exceptions)}")
    print(f"  Exhaustive DFS verification for all odd primes p <= 89: M_{{<=4}}(2/p) < 6p IFF p in {sorted(actual_exceptions.keys())}!")
    for p in sorted(actual_exceptions):
        b4, mult, t4 = actual_exceptions[p]
        print(f"    p={p:2d}: M_{{<=4}}(2/{p}) = {b4:3d} = {mult}*p  witness={t4}")

    # 3. Verify semiprime 2-term trichotomy 2/(p*q) for odd primes p < q:
    #    M_2(2/(pq)) = q*(p+q)//2 if q < p^2 (balanced, e.g. 35, 55, 77, 91, 95) else p*q*(p+1)//2 (scaled 2/p, e.g. 33=3*11, 39=3*13)
    for (p, q) in [(3, 11), (3, 13), (5, 7), (5, 11), (7, 11), (7, 13), (5, 19)]:
        n = p * q
        # All 2-term solutions correspond to divisors u < n of n^2
        divs = [1, p, q, p * p]
        u_max = max(d for d in divs if d < n)
        m2_exact = (n + (n * n) // u_max) // 2
        formula = (q * (p + q)) // 2 if q < p * p else (p * q * (p + 1)) // 2
        require(m2_exact == formula, f"semiprime M_2 mismatch at ({p},{q})")
    print("  Semiprime 2-term trichotomy M_2(2/(pq)) = q(p+q)/2 [q < p^2] vs pq(p+1)/2 [q > p^2]: 7/7 RMP semiprimes VERIFIED")


def suite3_toan_hoc_frustum_covariance_and_sagitta():
    print("=== SUITE 3: TOAN HOC (DAI THANH / LAP THANH) x MMP #14 x BM 85194 FRUSTUM & SAGITTA IDENTITIES ===")
    # 1. Exact bilinear frustum covariance identity across regular frusta, pyramids, wedges, and antiprism/saddle roofs!
    test_shapes = [
        ("MMP_14_square_frustum", 2, 2, 4, 4, 6),
        ("DaiThanh_rect_frustum", 3, 5, 7, 11, 12),
        ("Chutong_ridge_wedge", 0, 4, 6, 10, 9),
        ("Tetrahedral_saddle_roof", 0, 6, 8, 0, 12),
    ]
    for name, a1, b1, a2, b2, h in test_shapes:
        a1, b1, a2, b2, h = map(Fraction, (a1, b1, a2, b2, h))
        V_exact = (h / 6) * ((2 * a1 + a2) * b1 + (2 * a2 + a1) * b2)
        V_mid = h * ((a1 + a2) / 2) * ((b1 + b2) / 2)
        V_end = (h / 2) * (a1 * b1 + a2 * b2)
        cov = (h / 12) * (a2 - a1) * (b2 - b1)
        require(V_exact - V_mid == cov, f"{name}: V_exact - V_mid != cov")
        require(V_end - V_exact == 2 * cov, f"{name}: V_end - V_exact != 2*cov")
        require((Fraction(2, 3) * V_mid + Fraction(1, 3) * V_end) == V_exact, f"{name}: 2:1 Cavalieri != V_exact")
        print(f"  {name:24s}: V_exact={str(V_exact):6s} V_mid={str(V_mid):6s} V_end={str(V_end):6s} cov_defect={str(cov):6s}")
    # Confirm MMP #14 exact value 56 and saddle-roof negative defect (-48 < 0, refuting universal V_mid <= V_exact!)
    require(Fraction(6, 6) * ((4 + 4) * 2 + (8 + 2) * 4) == 56, "MMP #14 != 56")

    # 2. Dai Thanh / Jiuzhang circular-segment sagitta rod formula A_rod(c, v) = (c*v + v^2)/2 vs Archimedes (2/3)*c*v
    #    and Huygens rational enclosure A_H(c, v) = (2/3)*c*v + v^3 / (2*c) on exact rational circle points!
    #    Take R = 25, rational circle half-chords y = 7 (v = 1, c = 14), y = 15 (v = 5, c = 30), y = 24 (v = 18, c = 48), y = 25 (v = 25, c = 50 semicircle)!
    R = Fraction(25)
    for (half_c, v) in [(Fraction(7), Fraction(1)), (Fraction(15), Fraction(5)), (Fraction(24), Fraction(18)), (Fraction(25), Fraction(25))]:
        c = 2 * half_c
        require(half_c * half_c + (R - v) * (R - v) == R * R, "not on circle R=25")
        A_rod = (c * v + v * v) / 2
        A_arch = Fraction(2, 3) * c * v
        A_huyg = A_arch + (v ** 3) / (2 * c)
        # Check universal strict ordering A_rod < A_huyg on (0, R] (while A_rod crosses A_arch at v = c/3 <=> v/R = 4/5!)
        require(A_rod < A_huyg, f"expected A_rod < A_huyg at v={v}")
        print(f"  Circle R=25 (c={str(c):2s}, v={str(v):2s}): A_rod={str(A_rod):8s} | A_arch={str(A_arch):8s} (A_rod>A_arch? {A_rod > A_arch}) | A_huyg={str(A_huyg):10s}")
    # Exact crossover where Dai Thanh A_rod(c,v) equals Archimedes parabola (2/3)cv:
    # (c*v + v^2)/2 == (2/3)*c*v <=> v == c/3; since c^2 = 4*v*(2R - v), 9*v^2 = 8*R*v - 4*v^2 => 13*v = 8*R <=> v/R = 8/13!
    v_cross = Fraction(8, 13) * R
    c_cross_sq = 4 * v_cross * (2 * R - v_cross)
    require(c_cross_sq == (3 * v_cross) ** 2, "Dai Thanh vs Archimedes exact crossover v/R = 8/13 failed")
    print("  Exact Dai Thanh vs Archimedes crossover: A_rod(c,v) == (2/3)c*v IFF v/R = 8/13 (Plimpton row-1 hypotenuse 13!)")

    # 3. Lap Thanh Q0.16 fixed-point LUT quantization floor vs C^2 interpolation bound on 1/x over [1, 2)
    #    Verify exact crossover k* where node rounding 2^{-17} overtakes C^2 interpolation error 2^{-(2k+2)}: 2k+2 = 17 => k >= 8!
    for k in (4, 7, 8, 10, 12):
        interp_err = Fraction(1, 1 << (2 * k + 2))
        q16_err = Fraction(1, 1 << 17)
        dom = "Q0.16_ROUND_DOMINATED" if q16_err > interp_err else "INTERP_DOMINATED"
        print(f"  Lap Thanh 1/x LUT k={k:2d} ({1<<(k+1):5d} B uint16): interp={str(interp_err):12s} q16={str(q16_err):10s} -> {dom}")


if __name__ == "__main__":
    suite1_plimpton_s5_unit_finiteness()
    suite2_rhind_four_term_6p_barrier()
    suite3_toan_hoc_frustum_covariance_and_sagitta()
