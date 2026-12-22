#!/usr/bin/env python3
"""LPI-272E independent exact verifier for Collatz cycle obstructions.

Exact arithmetic only: Python `int` and `fractions.Fraction` (no binary floating point,
no bare assertion statements; every check goes through `check`, which `-O` cannot strip).
Deterministic stdout; intended to be byte-identical under
  python3 -I -B verify_collatz_cycles.py
  python3 -I -O -B verify_collatz_cycles.py
  python3 -I -B -W error verify_collatz_cycles.py

Scope (Law 4): this does NOT prove the Collatz conjecture. It re-checks, independently
of the Lean file, the exact identities and the finite case analyses used there, and
extends finite horizons (Steiner 1-circuits to k <= 200, 2-circuits to k <= 60, all
parity vectors to k <= 10).
"""

import sys
from fractions import Fraction
from math import gcd, comb

RESULTS = []


def check(name, ok, detail):
    RESULTS.append((name, bool(ok)))
    print("[%s] %s: %s" % ("PASS" if ok else "FAIL", name, detail))


def C_horner(a):
    """Horner form used in Lean: C([]) = 0, C(a::as) = 3^len(as) + 2^a * C(as)."""
    r = 0
    for i in range(len(a) - 1, -1, -1):
        r = 3 ** (len(a) - 1 - i) + 2 ** a[i] * r
    return r


def C_sum(a):
    """Bohm-Sontacchi sum form: sum_i 3^(k-1-i) 2^(A_i), A_i = a_0 + ... + a_(i-1)."""
    k = len(a)
    tot, A = 0, 0
    for i in range(k):
        tot += 3 ** (k - 1 - i) * 2 ** A
        A += a[i]
    return tot


def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def syracuse(x):
    """accelerated odd step: returns (a, y) with 3x+1 = 2^a y, y odd"""
    m = 3 * x + 1
    a = v2(m)
    return a, m >> a


def col(n):
    return n // 2 if n % 2 == 0 else 3 * n + 1


def compositions(k, B):
    """all tuples of length k, entries >= 1, sum <= B (same enumeration as Lean forallComp)"""
    if k == 0:
        yield ()
        return
    for a in range(1, B + 1):
        for rest in compositions(k - 1, B - a):
            yield (a,) + rest


def min_S(k):
    """least S with 2^S > 3^k (exact integer comparison)"""
    S = 0
    while 2 ** S <= 3 ** k:
        S += 1
    return S


def main():
    print("LPI-272E exact Collatz cycle verifier (int/Fraction only)")

    # 1. Horner form == explicit Bohm-Sontacchi sum, all vectors k <= 7, S <= 14
    n, bad = 0, 0
    for k in range(1, 8):
        for a in compositions(k, 14):
            n += 1
            if C_horner(a) != C_sum(a):
                bad += 1
    check("C_horner_eq_sum", bad == 0, "%d parity vectors (k<=7, S<=14), mismatches=%d" % (n, bad))

    # 2. Path identity 2^S z = 3^k x + C(a) along real trajectories, plus faithfulness
    #    (S+k iterations of the standard Collatz map land on z), odd x < 4001, k <= 12
    n, bad, badf = 0, 0, 0
    for x in range(1, 4001, 2):
        y, a = x, []
        for _ in range(12):
            e, y = syracuse(y)
            a.append(e)
            n += 1
            S, k = sum(a), len(a)
            if 2 ** S * y != 3 ** k * x + C_horner(a):
                bad += 1
            z = x
            for _ in range(S + k):
                z = col(z)
            if z != y:
                badf += 1
    check("chain_identity", bad == 0, "%d trajectory prefixes, failures=%d" % (n, bad))
    check("chain_iter_faithful", badf == 0, "%d prefixes, failures=%d" % (n, badf))

    # 3. Exact Fraction form of the cycle equation: x0 = C/(2^S - 3^k) on the trivial cycle
    ok = all(Fraction(C_horner((2,) * k), 2 ** (2 * k) - 3 ** k) == 1 for k in range(1, 41))
    check("trivial_cycle_fraction", ok, "x0 = C((2,)*k)/(4^k-3^k) == 1 for k=1..40")

    # 4. Sharp sandwich: min C = 3^k - 2^k at A_i = i, max C = 3^(k-1) + 2^(S-k+1)(3^(k-1)-2^(k-1))
    #    at A = (0, S-k+1, ..., S-1); both extremizers unique; k <= 7, k <= S <= 14
    cases, bad = 0, 0
    for k in range(1, 8):
        for S in range(k, 15):
            vals = [(C_horner(a), a) for a in compositions(k, S) if sum(a) == S]
            lo = 3 ** k - 2 ** k
            hi = 3 ** (k - 1) + 2 ** (S - k + 1) * (3 ** (k - 1) - 2 ** (k - 1))
            mn = min(v for v, _ in vals)
            mx = max(v for v, _ in vals)
            amin = [a for v, a in vals if v == mn]
            amax = [a for v, a in vals if v == mx]
            want_min = (1,) * (k - 1) + (S - k + 1,)
            want_max = (S - k + 1,) + (1,) * (k - 1)
            cases += 1
            if (mn, mx) != (lo, hi) or amin != [want_min] or amax != [want_max]:
                bad += 1
    check("sandwich_sharp", bad == 0, "%d (k,S) cases, failures=%d" % (cases, bad))

    # 5. Growth bound S <= 2k: prod(3 x_i + 1) = 2^S prod(x_i) <= 4^k prod(x_i).
    #    Exact check that 3x+1 <= 4x for x >= 1 is the only input; spot-check on trajectories.
    bad = 0
    for x in range(1, 2001, 2):
        y, a, P, Q = x, [], 1, 1
        for _ in range(10):
            P *= 3 * y + 1
            Q *= y
            e, y = syracuse(y)
            a.append(e)
        # telescoping: prod(3x_i+1) = 2^S prod(x_(i+1)); compare with 4^k prod(x_i)
        if P > 4 ** len(a) * Q:
            bad += 1
    check("growth_ratio", bad == 0, "prod(3x_i+1) <= 4^k prod(x_i) on 1000 trajectories")

    # 6. Exhaustive cycle exclusion k <= 10, S <= 2k, every parity vector with entries >= 1:
    #    either 2^S <= 3^k, or D = 2^S - 3^k does not divide C, or C == D (forces x0 = 1)
    tot = 0
    for k in range(1, 11):
        n, triv, bad = 0, 0, 0
        for a in compositions(k, 2 * k):
            n += 1
            S = sum(a)
            D = 2 ** S - 3 ** k
            if D <= 0:
                continue
            c = C_horner(a)
            if c % D == 0:
                if c == D and a == (2,) * k:
                    triv += 1
                else:
                    bad += 1
        tot += n
        check("no_cycle_k%d" % k, bad == 0 and triv == 1 and n == comb(2 * k, k),
              "%d vectors (= C(2k,k)), divisible only at a=(2,)*k: %d, spurious=%d" % (n, triv, bad))
    check("no_cycle_k_le_10_total", True, "%d parity vectors examined" % tot)

    # 7. Steiner 1-circuits, k <= 200: (2^S - 3^k) | (3^k - 2^k) only for (k,S) = (1,2).
    #    Necessary condition 2^S + 2^k <= 2*3^k bounds S; we also scan every S <= 2k.
    hits = []
    for k in range(1, 201):
        for S in range(min_S(k), 2 * k + 1):
            D = 2 ** S - 3 ** k
            if (3 ** k - 2 ** k) % D == 0:
                hits.append((k, S))
    check("steiner_1circuit_k_le_200", hits == [(1, 2)], "divisible (k,S) pairs: %s" % hits)
    hits = []
    for m in range(64):
        for b in range(2 * m + 3):
            P, T = 2 ** (m + b), 3 ** (m + 1)
            if not (P <= T or (T - 2 ** (m + 1)) % (P - T) != 0 or (m == 0 and b == 2)):
                hits.append((m, b))
    check("steiner_table_lean_mirror", hits == [], "Lean steiner_table (m<64, b<2m+3) exceptions: %s" % hits)
    bad = sum(1 for k in range(1, 201) for S in range(min_S(k), 2 * k + 1)
              if 2 ** S + 2 ** k <= 2 * 3 ** k and S != min_S(k))
    check("steiner_S_forced", bad == 0, "2^S + 2^k <= 2*3^k forces S = min_S(k) for k <= 200")

    # 8. 2-circuits (1^(k1-1), b1, 1^(k2-1), b2), k <= 60, S <= 2k: any D | C must be trivial
    n, hits = 0, []
    for k in range(2, 61):
        for k1 in range(1, k):
            k2 = k - k1
            for S in range(min_S(k), 2 * k + 1):
                D = 2 ** S - 3 ** k
                rest = S - (k - 2)
                for b1 in range(1, rest):
                    b2 = rest - b1
                    a = (1,) * (k1 - 1) + (b1,) + (1,) * (k2 - 1) + (b2,)
                    n += 1
                    c = C_horner(a)
                    if c % D == 0 and c != D:
                        hits.append((k, k1, S, b1))
    check("two_circuit_k_le_60", hits == [], "%d 2-circuit vectors, non-trivial divisible: %s" % (n, hits))

    # 9. Denominator coprime to 6, all k <= 200, min_S(k) <= S <= 2k
    bad = sum(1 for k in range(1, 201) for S in range(min_S(k), 2 * k + 1)
              if gcd(2 ** S - 3 ** k, 6) != 1)
    check("denom_coprime_six", bad == 0, "gcd(2^S-3^k, 6) = 1, k <= 200, failures=%d" % bad)

    # 10. Congruences: a=1 iff x = 3 mod 4; a=2 iff x = 1 mod 8; a>=3 iff x = 5 mod 8;
    #     no step target divisible by 3. Odd x < 200001.
    bad = 0
    for x in range(1, 200001, 2):
        a, y = syracuse(x)
        if (a == 1) != (x % 4 == 3) or (a == 2) != (x % 8 == 1) or (a >= 3) != (x % 8 == 5):
            bad += 1
        if y % 3 == 0:
            bad += 1
    check("congruences_mod3_mod4_mod8", bad == 0, "100000 odd x, failures=%d" % bad)

    # 11. Parity-vector S bounds and log2(3) upper approximants by exact Stern-Brocot (2^p vs 3^q)
    lo, hi, conv = (1, 1), (2, 1), []
    while lo[1] + hi[1] <= 50000:
        med = (lo[0] + hi[0], lo[1] + hi[1])
        if 2 ** med[0] > 3 ** med[1]:
            hi = med
        else:
            lo = med
        conv.append((Fraction(*lo), Fraction(*hi)))
    best = []
    for l, h in conv:
        if not best or h != best[-1]:
            best.append(h)
    ok = all(2 ** f.numerator > 3 ** f.denominator for f in best)
    ok = ok and all(2 ** l.numerator < 3 ** l.denominator for l, _ in conv)
    tail = ", ".join("%d/%d" % (f.numerator, f.denominator) for f in best[-6:])
    check("log2_3_stern_brocot", ok, "Stern-Brocot upper approximants p/q > log2 3, q <= 50000 (last 6): %s" % tail)
    rng = ", ".join("k=%d:[%d,%d]" % (k, min_S(k), 2 * k) for k in range(1, 11))
    check("S_range_k_le_10", True, rng)

    npass = sum(1 for _, ok in RESULTS if ok)
    print("SUMMARY: %d/%d checks passed" % (npass, len(RESULTS)))
    return 0 if npass == len(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
