#!/usr/bin/env python3
"""Exact-Z/Q sanity checks for Baez Post-Millennium Problem #1 (finite shadows).

Run:  CUDA_VISIBLE_DEVICES="" python3 -I sanity_pmp1.py
No bare asserts: every check is recorded via check(); exit code 1 on any FAIL.

S1  Baez's own example: circle x^2+y^2=1 over Z.  |X(F_{p^n})| = p^n - chi_{-4}(p)^n
    (so zeta_circle(s) = zeta(s-1) / L(s, chi_{-4}) exactly, incl. p = 2).
S2  GL1 reciprocity shadow: #roots of x^2 - d mod p depends only on p mod |disc|.
S3  GL2 reciprocity shadow: a_p(11a3) = coeff of q prod (1-q^n)^2 (1-q^{11n})^2,
                            a_p(32a)  = coeff of q prod (1-q^{4n})^2 (1-q^{8n})^2.
S4  Weil conjectures for E/F_p: rationality (N_2, N_3 by brute force over F_{p^2}, F_{p^3}
    match the recursion from a_p) and RH in integer form a_p^2 <= 4p.
S5  Castelnuovo-Severi / Weil-positivity integer Toeplitz-Gram certificate
    M_ij = q^min(i,j) * s_|i-j|  (s_0 = 2g, s_m = q^m + 1 - N_m): PSD with rank 2g,
    for genus 1 and genus 2; and its sharpness (a fake trace violating Hasse breaks PSD).
S6  Sato-Tate moments for 11a3 (numerical, not a certificate).
"""
from fractions import Fraction
from itertools import product
import sys

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append((name, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  -- {detail}" if detail else ""))


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i:: i] = bytearray(len(s[i * i:: i]))
    return [i for i in range(n + 1) if s[i]]


def chi_m4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


# ---------------- finite fields F_{p^k} as F_p[t]/(f) ----------------
def poly_mulmod(a, b, f, p):
    k = len(f) - 1  # f monic, coefficients low->high, length k+1
    res = [0] * (2 * k - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    for d in range(len(res) - 1, k - 1, -1):
        c = res[d]
        if c:
            for i in range(k + 1):
                res[d - k + i] = (res[d - k + i] - c * f[i]) % p
    return tuple(res[:k])


def irreducible(p, k):
    # degree 2 or 3: irreducible iff no root in F_p
    for coeffs in product(range(p), repeat=k):
        f = list(coeffs) + [1]
        if all(sum(c * pow(x, i, p) for i, c in enumerate(f)) % p for x in range(p)):
            return f
    return None


class Fq:
    def __init__(self, p, k):
        self.p, self.k = p, k
        self.f = [0, 1] if k == 1 else irreducible(p, k)
        self.elems = [tuple(e) for e in product(range(p), repeat=k)]

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def mul(self, a, b):
        if self.k == 1:
            return ((a[0] * b[0]) % self.p,)
        return poly_mulmod(a, b, self.f, self.p)

    def const(self, c):
        return tuple([c % self.p] + [0] * (self.k - 1))


def count_weierstrass(F, a1, a2, a3, a4, a6):
    """Projective count of y^2 + a1 xy + a3 y = x^3 + a2 x^2 + a4 x + a6 over F (incl. O)."""
    A1, A2, A3, A4, A6 = (F.const(c) for c in (a1, a2, a3, a4, a6))
    total = 1
    if a1 == 0:  # LHS depends on y only: tabulate it once
        lhs = {}
        for y in F.elems:
            v = F.add(F.mul(y, y), F.mul(A3, y))
            lhs[v] = lhs.get(v, 0) + 1
        for x in F.elems:
            x2 = F.mul(x, x)
            rhs = F.add(F.add(F.mul(x2, x), F.mul(A2, x2)), F.add(F.mul(A4, x), A6))
            total += lhs.get(rhs, 0)
        return total
    for x in F.elems:
        x2 = F.mul(x, x)
        rhs = F.add(F.add(F.mul(x2, x), F.mul(A2, x2)), F.add(F.mul(A4, x), A6))
        lin = F.add(F.mul(A1, x), A3)
        for y in F.elems:
            if F.add(F.mul(y, y), F.mul(lin, y)) == rhs:
                total += 1
    return total


def count_hyperelliptic_odd(F, fcoeffs):
    """Projective smooth-model count of y^2 = f(x), deg f = 5 (odd): one point at infinity."""
    sq = {}
    for y in F.elems:
        v = F.mul(y, y)
        sq[v] = sq.get(v, 0) + 1
    total = 1
    C = [F.const(c) for c in fcoeffs]
    for x in F.elems:
        v = F.const(0)
        for c in reversed(C):
            v = F.add(F.mul(v, x), c)
        total += sq.get(v, 0)
    return total


def count_circle(F):
    sq = {}
    for y in F.elems:
        v = F.mul(y, y)
        sq[v] = sq.get(v, 0) + 1
    one = F.const(1)
    neg = lambda a: tuple((-c) % F.p for c in a)
    return sum(sq.get(F.add(one, neg(F.mul(x, x))), 0) for x in F.elems)


# ---------------- exact symmetric PSD test + rank ----------------
def psd_rank(M):
    """Exact PSD test via symmetric pivoted LDL^T over Q. Returns (is_psd, rank, D-diagonal)."""
    A = [[Fraction(v) for v in row] for row in M]
    n = len(A)
    idx = list(range(n))
    D = []
    while idx:
        piv = max(idx, key=lambda i: A[i][i])
        if A[piv][piv] < 0:
            return False, len(D), D
        if A[piv][piv] == 0:
            if any(A[i][j] != 0 for i in idx for j in idx):
                return False, len(D), D
            break
        d = A[piv][piv]
        D.append(d)
        rest = [i for i in idx if i != piv]
        for i in rest:
            for j in rest:
                A[i][j] -= A[i][piv] * A[piv][j] / d
        idx = rest
    return True, len(D), D


def weil_gram(q, s, N):
    """Integer Gram matrix of reduced Frobenius-power graphs on C x C (Castelnuovo-Severi form)."""
    return [[q ** min(i, j) * s[abs(i - j)] for j in range(N)] for i in range(N)]


def power_sums_from_L(q, coeffs_L, m_max):
    """L(T) = prod (1 - alpha_i T) = 1 + c1 T + ... ; return s_m = sum alpha_i^m, m=0..m_max (Newton)."""
    g2 = len(coeffs_L) - 1
    e = [(-1) ** i * coeffs_L[i] for i in range(g2 + 1)]  # elementary symmetric
    s = [g2]
    for m in range(1, m_max + 1):
        val = (-1) ** (m - 1) * m * e[m] if m <= g2 else 0
        for i in range(1, min(m, g2 + 1)):
            val += (-1) ** (i - 1) * e[i] * s[m - i]
        if m > g2:
            val = sum((-1) ** (i - 1) * e[i] * s[m - i] for i in range(1, g2 + 1))
        s.append(val)
    return s


def eta_product_coeffs(N, factors):
    """q * prod_n prod_(m,e) (1 - q^{m n})^e, coefficients a_1..a_N."""
    ser = [0] * (N + 1)
    ser[0] = 1
    for (m, e) in factors:
        for n in range(1, N // m + 1):
            for _ in range(e):
                step = m * n
                for i in range(N, step - 1, -1):
                    ser[i] -= ser[i - step]
    return [0] + ser[:N]  # shift by q: coeff of q^k is ser[k-1]


def ap_11a3(p):
    # y^2 + y = x^3 - x^2  <=>  (2y+1)^2 = 4x^3 - 4x^2 + 1  (p odd)
    if p == 2:
        return p + 1 - count_weierstrass(Fq(2, 1), 0, -1, 1, 0, 0)
    return -sum(legendre(4 * x ** 3 - 4 * x ** 2 + 1, p) for x in range(p))


def ap_32a(p):
    return -sum(legendre(x ** 3 - x, p) for x in range(p))


def main():
    # ---------- S1: circle ----------
    bad = [p for p in primes_upto(300) if count_circle(Fq(p, 1)) != p - chi_m4(p)]
    check("S1a circle |X(F_p)| = p - chi_-4(p), p<300 (incl. p=2)", not bad, f"failures={bad[:5]}")
    bad2 = [p for p in primes_upto(13) if count_circle(Fq(p, 2)) != p ** 2 - chi_m4(p) ** 2]
    check("S1b circle |X(F_p^2)| = p^2 - chi_-4(p)^2, p<=13", not bad2, f"failures={bad2}")
    bad3 = [p for p in primes_upto(7) if count_circle(Fq(p, 3)) != p ** 3 - chi_m4(p) ** 3]
    check("S1c circle |X(F_p^3)| = p^3 - chi_-4(p)^3, p<=7", not bad3, f"failures={bad3}")

    # ---------- S2: GL1 reciprocity (quadratic reciprocity as periodicity) ----------
    P = [p for p in primes_upto(20000) if p > 2]
    for d, D in [(-1, 4), (-3, 3), (5, 5), (-7, 7), (2, 8), (13, 13), (-5, 20)]:
        table, ok = {}, True
        for p in P:
            if D % p == 0:
                continue
            r = 1 + legendre(d, p)  # number of roots of x^2 - d mod p
            key = p % D
            if table.setdefault(key, r) != r:
                ok = False
                break
        check(f"S2 #roots(x^2-({d})) mod p is a function of p mod {D} (p<20000)", ok,
              f"classes={dict(sorted(table.items()))}")

    # ---------- S3: GL2 reciprocity (modularity) ----------
    NMAX = 1000
    f11 = eta_product_coeffs(NMAX, [(1, 2), (11, 2)])
    f32 = eta_product_coeffs(NMAX, [(4, 2), (8, 2)])
    bad11 = [p for p in primes_upto(NMAX) if p != 11 and ap_11a3(p) != f11[p]]
    check("S3a a_p(11a3: y^2+y=x^3-x^2) = [q^p] eta(z)^2 eta(11z)^2, p<1000", not bad11, f"failures={bad11[:5]}")
    bad32 = [p for p in primes_upto(NMAX) if p > 2 and ap_32a(p) != f32[p]]
    check("S3b a_p(32a: y^2=x^3-x) = [q^p] eta(4z)^2 eta(8z)^2, p<1000", not bad32, f"failures={bad32[:5]}")

    # ---------- S4: Weil conjectures for E/F_p ----------
    hasse_bad = [p for p in primes_upto(NMAX) if p != 11 and ap_11a3(p) ** 2 > 4 * p]
    check("S4a Hasse/Weil-RH a_p(11a3)^2 <= 4p, p<1000", not hasse_bad, f"failures={hasse_bad}")
    rat_bad = []
    for p in [2, 3, 5, 7, 13]:
        a = p + 1 - count_weierstrass(Fq(p, 1), 0, -1, 1, 0, 0)
        s = [2, a]
        for n in range(2, 4):
            s.append(a * s[-1] - p * s[-2])
        for k in (2, 3):
            if p ** k > 2200:
                continue
            Nk = count_weierstrass(Fq(p, k), 0, -1, 1, 0, 0)
            if Nk != p ** k + 1 - s[k]:
                rat_bad.append((p, k, Nk, p ** k + 1 - s[k]))
    check("S4b rationality: brute-force N_2,N_3 over F_{p^2},F_{p^3} match Z(T)=(1-aT+pT^2)/((1-T)(1-pT))",
          not rat_bad, f"mismatches={rat_bad}")

    # ---------- S5: Castelnuovo-Severi / Weil-positivity integer Gram certificate ----------
    g1_bad = []
    for p in primes_upto(200):
        if p == 11:
            continue
        a = ap_11a3(p)
        s = power_sums_from_L(p, [1, -a, p], 9)
        for N in range(1, 9):
            ok, rk, _ = psd_rank(weil_gram(p, s, N))
            want = min(N, 2) if a * a != 4 * p else 1
            if not ok or rk != want:
                g1_bad.append((p, N, ok, rk))
    check("S5a genus 1 (11a3): Gram M_ij=p^min(i,j) s_|i-j| PSD, rank=min(N,2g), N<=8, p<200", not g1_bad,
          f"failures={g1_bad[:4]}")

    # sharpness: fake trace just beyond Hasse breaks positivity at N=2
    sharp_ok = True
    for p in [5, 7, 101]:
        afake = int((4 * p) ** 0.5) + 1
        while afake * afake <= 4 * p:
            afake += 1
        s = power_sums_from_L(p, [1, -afake, p], 3)
        ok, _, _ = psd_rank(weil_gram(p, s, 2))
        det = 4 * p - afake * afake  # det of [[2,a],[a,2p]]
        if ok or det >= 0:
            sharp_ok = False
    check("S5b sharpness: |a| = floor(2 sqrt p)+1 makes the 2x2 Castelnuovo-Severi Gram indefinite", sharp_ok)

    # genus 2: y^2 = x^5 + x + 3, odd p of good reduction
    fpol = [3, 1, 0, 0, 0, 1]

    def squarefree_mod(fc, p):
        # gcd(f, f') over F_p is constant?
        def trim(a):
            a = [c % p for c in a]
            while a and a[-1] == 0:
                a.pop()
            return a

        def pmod(a, b):
            a = trim(a)
            b = trim(b)
            inv = pow(b[-1], p - 2, p)
            while len(a) >= len(b):
                c = a[-1] * inv % p
                sh = len(a) - len(b)
                for i, bi in enumerate(b):
                    a[sh + i] = (a[sh + i] - c * bi) % p
                a = trim(a)
            return a
        a, b = trim(fc), trim([i * c for i, c in enumerate(fc)][1:])
        while b:
            a, b = b, pmod(a, b)
        return len(a) == 1

    g2_rows, g2_bad = [], []
    for p in [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        if not squarefree_mod(fpol, p):
            continue
        N1 = count_hyperelliptic_odd(Fq(p, 1), fpol)
        N2 = count_hyperelliptic_odd(Fq(p, 2), fpol)
        s1, s2 = p + 1 - N1, p * p + 1 - N2
        c1 = -s1
        c2 = (s1 * s1 - s2) // 2
        if (s1 * s1 - s2) % 2:
            g2_bad.append((p, "c2 non-integral"))
            continue
        L = [1, c1, c2, p * c1, p * p]
        s = power_sums_from_L(p, L, 11)
        ranks = []
        for N in range(1, 11):
            ok, rk, _ = psd_rank(weil_gram(p, s, N))
            ranks.append(rk)
            if not ok:
                g2_bad.append((p, N, "not PSD"))
        if ranks[-1] > 4:
            g2_bad.append((p, "rank>2g", ranks))
        g2_rows.append((p, N1, N2, L, ranks[-1]))
    check("S5c genus 2 (y^2=x^5+x+3): L(T) from N1,N2; Gram PSD for N<=10 with rank<=2g=4",
          not g2_bad and g2_rows, f"failures={g2_bad}")
    for row in g2_rows[:6]:
        print(f"      p={row[0]:>2} N1={row[1]:>3} N2={row[2]:>5} L(T)={row[3]} rank={row[4]}")

    # ---------- S6: Sato-Tate moments (numerical) ----------
    PP = [p for p in primes_upto(6000) if p not in (2, 11)]
    m = {k: Fraction(0) for k in (2, 4, 6)}
    for p in PP:
        a = ap_11a3(p)
        for k in m:
            m[k] += Fraction(a ** k, p ** (k // 2))
    vals = {k: float(v / len(PP)) for k, v in m.items()}
    st_ok = abs(vals[2] - 1) < 0.08 and abs(vals[4] - 2) < 0.25 and abs(vals[6] - 5) < 0.9
    check("S6 Sato-Tate moments of a_p/sqrt(p), 11a3, p<6000 ~ Catalan (1,2,5) [numerical]", st_ok,
          f"moments={ {k: round(v, 4) for k, v in vals.items()} }")

    nfail = sum(1 for _, ok, _ in RESULTS if not ok)
    print(f"\nSUMMARY: {len(RESULTS) - nfail}/{len(RESULTS)} checks passed")
    return 1 if nfail else 0


if __name__ == "__main__":
    sys.exit(main())
