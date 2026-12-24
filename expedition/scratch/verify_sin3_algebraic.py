# SPDX-License-Identifier: Apache-2.0
"""Exact-Q verification that sin(3 degrees) is algebraic of degree 16.

sin(3°) = sin(18° - 15°) is built from the classical radicals
sin18 = (sqrt(5)-1)/4, cos18 = sqrt(10+2 sqrt(5))/4,
sin15 = (sqrt(6)-sqrt(2))/4, cos15 = (sqrt(6)+sqrt(2))/4,
inside the tower Q(sqrt(2), sqrt(3), sqrt(5), b), b^2 = 10 + 2 sqrt(5).
This script (stdlib only, Fractions/integers, no floating point, no bare assertions):
  1. checks the tower identities sin^2+cos^2=1 and sin(30t)=1, cos(15t)=sqrt(2)/2
     for t = 3 degrees, via the exact Chebyshev recurrence;
  2. proves the 16 basis monomials are Q-linearly independent in R by
     elementary non-square lemmas (successive degree-2 adjunctions);
  3. computes the first Q-dependence of 1, s, ..., s^16 for s = sin(3°):
     the degree-16 minimal polynomial below (hence irreducible);
  4. isolates the root in the README bracket [52335956242, ...]/10^12
     by an exact sign change plus P' < 0 throughout (grid + Lipschitz bound);
  5. runs planted-fault controls (wrong constant, flipped sin15, shifted bracket).

Minimal polynomial (integer, primitive):
  65536 x^16 - 262144 x^14 + 430080 x^12 - 372736 x^10 + 182784 x^8
  - 50176 x^6 + 7040 x^4 - 384 x^2 + 1
It is even: P(x) = Q(x^2) with Q of degree 8, so sin^2(3°) has degree 8.

Usage: python3 -I -B verify_sin3_algebraic.py [--check]
Exit 0 = all checks pass, 1 = a check failed.
"""

import sys
from fractions import Fraction
from math import isqrt

FAILURES = []


def check(cond, name):
    print(("PASS " if cond else "FAIL ") + name)
    if not cond:
        FAILURES.append(name)
    return cond


# --- Tower arithmetic: basis sqrt(2)^i sqrt(3)^j sqrt(5)^k b^l, b^2 = 10+2 sqrt(5). ---
def idx(i, j, k, l):
    return ((i * 2 + j) * 2 + k) * 2 + l


def reduce_elem(d):
    out, stack = {}, list(d.items())
    while stack:
        (i, j, k, l), c = stack.pop()
        if c == 0:
            continue
        if i >= 2:
            stack.append(((i - 2, j, k, l), c * 2)); continue
        if j >= 2:
            stack.append(((i, j - 2, k, l), c * 3)); continue
        if k >= 2:
            stack.append(((i, j, k - 2, l), c * 5)); continue
        if l >= 2:
            stack.append(((i, j, k, l - 2), c * 10))
            stack.append(((i, j, k + 1, l - 2), c * 2)); continue
        key = idx(i, j, k, l)
        out[key] = out.get(key, Fraction(0)) + c
    return {kk: vv for kk, vv in out.items() if vv != 0}


def _unpk(key):
    return key // 8, (key // 4) % 2, (key // 2) % 2, key % 2


def mul(a, b):
    d = {}
    for ka, ca in a.items():
        ia, ja, kaa, la = _unpk(ka)
        for kb, cb in b.items():
            ib, jb, kb2, lb = _unpk(kb)
            key = (ia + ib, ja + jb, kaa + kb2, la + lb)
            d[key] = d.get(key, Fraction(0)) + ca * cb
    return reduce_elem(d)


def add(a, b, sign=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + sign * v
    return {k: v for k, v in out.items() if v != 0}


def scale(a, q):
    q = Fraction(q)
    return {k: v * q for k, v in a.items() if v * q != 0}


ONE = {0: Fraction(1)}
SQ2 = {idx(1, 0, 0, 0): Fraction(1)}
SQ3 = {idx(0, 1, 0, 0): Fraction(1)}
SQ5 = {idx(0, 0, 1, 0): Fraction(1)}
B = {idx(0, 0, 0, 1): Fraction(1)}          # b = sqrt(10 + 2 sqrt(5)) = 4 cos(18°)
SQ6 = mul(SQ2, SQ3)

SIN18 = scale(add(SQ5, ONE, -1), Fraction(1, 4))
COS18 = scale(B, Fraction(1, 4))
SIN15 = scale(add(SQ6, SQ2, -1), Fraction(1, 4))
COS15 = scale(add(SQ6, SQ2, 1), Fraction(1, 4))
SIN3 = add(mul(SIN18, COS15), mul(COS18, SIN15), -1)   # sin(18° - 15°)
COS3 = add(mul(COS18, COS15), mul(SIN18, SIN15), 1)    # cos(18° - 15°)

P_INT = {0: 1, 2: -384, 4: 7040, 6: -50176, 8: 182784,
         10: -372736, 12: 430080, 14: -262144, 16: 65536}  # ascending by power


def tower_eval(coeffs, x):
    """Sum coeffs[d] * x^d in the tower (coeffs: dict degree->int)."""
    total, power = {}, ONE
    wanted = sorted(coeffs)
    top = wanted[-1]
    for d in range(top + 1):
        if d in coeffs:
            total = add(total, scale(power, Fraction(coeffs[d])))
        power = mul(power, x)
    return total


def frac_eval(coeffs, x):
    total = Fraction(0)
    for d, c in coeffs.items():
        total += Fraction(c) * x ** d
    return total


def is_square_frac(q):
    if q < 0:
        return False
    n, dd = q.numerator, q.denominator
    return isqrt(n) ** 2 == n and isqrt(dd) ** 2 == dd


def dependence(vecs):
    """First Q-dependence among columns (16-vectors); returns coeffs or None."""
    n = len(vecs)
    mat = [[vecs[c][r] for c in range(n)] for r in range(16)]
    pivots, r0 = [], 0
    for c in range(n):
        piv = next((r for r in range(r0, 16) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[r0], mat[piv] = mat[piv], mat[r0]
        pv = mat[r0][c]
        mat[r0] = [v / pv for v in mat[r0]]
        for r in range(16):
            if r != r0 and mat[r][c] != 0:
                f = mat[r][c]
                mat[r] = [v - f * w for v, w in zip(mat[r], mat[r0])]
        pivots.append(c)
        r0 += 1
        if r0 == 16:
            break
    if len(pivots) == n:
        return None
    free = next(c for c in range(n) if c not in pivots)
    coeffs = [Fraction(0)] * n
    coeffs[free] = Fraction(1)
    for ri, pc in enumerate(pivots):
        coeffs[pc] = -mat[ri][free]
    return coeffs


def vec16(a):
    v = [Fraction(0)] * 16
    for k, val in a.items():
        v[k] = val
    return v


def main():
    # 1. Tower trig identities (Chebyshev recurrence, exact in the tower).
    check(add(mul(SIN18, SIN18), mul(COS18, COS18)) == ONE, "sin18^2+cos18^2=1")
    check(add(mul(SIN15, SIN15), mul(COS15, COS15)) == ONE, "sin15^2+cos15^2=1")
    check(add(mul(SIN3, SIN3), mul(COS3, COS3)) == ONE, "sin3^2+cos3^2=1")
    s_prev, s_cur = SIN3, scale(mul(COS3, SIN3), 2)  # sin(t), sin(2t)
    seq = {1: s_prev, 2: s_cur}
    for n in range(2, 30):
        s_next = add(scale(mul(COS3, s_cur), 2), s_prev, -1)
        seq[n + 1] = s_next
        s_prev, s_cur = s_cur, s_next
    check(seq[5] == SIN15, "sin(5*3deg)=sin15")
    check(seq[6] == SIN18, "sin(6*3deg)=sin18")
    check(seq[15] == scale(SQ2, Fraction(1, 2)), "sin(15*3deg)=sqrt(2)/2")
    check(seq[30] == ONE, "sin(30*3deg)=1")
    c_prev, c_cur = ONE, COS3
    for _n in range(1, 15):
        c_next = add(scale(mul(COS3, c_cur), 2), c_prev, -1)
        c_prev, c_cur = c_cur, c_next
    check(c_cur == scale(SQ2, Fraction(1, 2)), "cos(15*3deg)=sqrt(2)/2")

    # 2. Field-degree lemmas: the derived rationals below must be non-squares in Q.
    #    sqrt(5) notin Q: 5.  b notin Q(sqrt5): (a^2-5)^2=20.  sqrt(2),sqrt(3) notin
    #    Q(sqrt5): squares 2, 2/5 resp. 3, 3/5.  sqrt(2) notin Q(sqrt5,b): 1/20.
    #    sqrt(3) notin Q(sqrt5,b): 9/80.  sqrt(3) notin Q(sqrt5,b,sqrt2): 3/2, 3/10, 9/320.
    for name, q in [("5", Fraction(5)), ("20", Fraction(20)), ("2", Fraction(2)),
                    ("2/5", Fraction(2, 5)), ("1/20", Fraction(1, 20)),
                    ("3", Fraction(3)), ("3/5", Fraction(3, 5)), ("9/80", Fraction(9, 80)),
                    ("3/2", Fraction(3, 2)), ("3/10", Fraction(3, 10)), ("9/320", Fraction(9, 320))]:
        check(not is_square_frac(q), "nonsquare " + name)
    # Hence [Q(sqrt2,sqrt3,sqrt5,b):Q] = 16 and the monomial basis is independent.

    # 3. Minimal polynomial: P(sin3)=0 in the tower; powers independent to degree 15.
    check(tower_eval(P_INT, SIN3) == {}, "P(sin3)=0 in tower")
    powers, cur = [ONE], ONE
    for _ in range(16):
        cur = mul(cur, SIN3)
        powers.append(cur)
    indep15 = dependence([vec16(p) for p in powers[:16]]) is None
    check(indep15, "1,s,...,s^15 linearly independent over Q")
    rel = dependence([vec16(p) for p in powers])
    expect = [Fraction(P_INT.get(d, 0), 65536) for d in range(17)]
    check(rel == expect, "first dependence at s^16 is P/65536 (degree 16)")

    # 4. Root isolation in the README bracket: sign change + P' < 0 throughout.
    lo = Fraction(52335956242, 10 ** 12)
    hi = Fraction(52335956244, 10 ** 12)
    check(frac_eval(P_INT, lo) > 0 > frac_eval(P_INT, hi), "P sign change on bracket")
    deriv = {d - 1: c * d for d, c in P_INT.items() if d}
    bound2 = sum(abs(c) * d * (d - 1) for d, c in P_INT.items() if d >= 2)  # |P''| on [0,1]
    proved, n_grid = False, 1
    width = hi - lo
    while n_grid <= 2 ** 22 and not proved:
        mx = max(frac_eval(deriv, lo + width * Fraction(i, n_grid)) for i in range(n_grid + 1))
        proved = mx + Fraction(bound2) * width / (2 * n_grid) < 0
        n_grid *= 2
    check(proved, "P' < 0 on bracket (grid %d)" % (n_grid // 2))

    # 5. Planted-fault controls: each mutation must be detected.
    bad_p = dict(P_INT); bad_p[0] = 2
    check(tower_eval(bad_p, SIN3) != {}, "control: perturbed constant detected")
    sin15_flip = scale(add(SQ6, SQ2, 1), Fraction(1, 4))  # = cos15, wrong element
    s_bad = add(mul(SIN18, COS15), mul(COS18, sin15_flip), -1)
    check(tower_eval(P_INT, s_bad) != {}, "control: flipped sin15 detected")
    hi2 = hi + Fraction(2, 10 ** 12)
    check(frac_eval(P_INT, hi) * frac_eval(P_INT, hi2) > 0,
          "control: shifted bracket has no sign change")

    if FAILURES:
        print("FAILED: %d check(s)" % len(FAILURES))
        return 1
    print("OK sin(3deg) algebraic degree 16; P=65536x^16-262144x^14+430080x^12"
          "-372736x^10+182784x^8-50176x^6+7040x^4-384x^2+1")
    return 0


if __name__ == "__main__":
    sys.exit(main())
