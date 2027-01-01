#!/usr/bin/env python3
"""Independent plastic / tribonacci unsigned-defect oracle (grok-math).

Bucket census is rewritten from the ring definition, not imported.
U_n = sum_c |f_c(n)-1| is compared with Astra's Lucas formulae.
Also certifies the finite positive-gap set has no 3-term additive middle.
"""
from collections import Counter
from itertools import product
from math import gcd
import time


def lucas_plastic(n):
    # Power sums of x^5 - x - 1.  p_n = p_{n-4} + p_{n-5}, p_0=5.
    p = [5, 0, 0, 0, -4]
    for k in range(5, n + 1):
        p.append(p[k - 4] + p[k - 5])
    return p[n]


def lucas_trib(n):
    # Power sums of x^4 - 2x - 1.  p_n = 2 p_{n-3} + p_{n-4}, p_0=4.
    p = [4, 0, 0, 6]
    for k in range(4, n + 1):
        p.append(2 * p[k - 3] + p[k - 4])
    return p[n]


def predicted(s, n):
    if s == 0:
        return lucas_plastic(n) - (5 if n % 5 == 0 else 0)
    return lucas_trib(n) + 2 - (6 if n % 3 == 0 else 0)


def census(s, n):
    """s=0 plastic β^3=β+1; s=1 tribonacci β^3=β^2+β+1.
    Returns K, E, U, max f, histogram of f (including f=0)."""
    def step(v, d=0):
        a, b, c = v
        return (c + d, a + c, b + s * c)

    def cross(u, v):
        return tuple(u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3))

    def dot(u, v):
        return sum(x * y for x, y in zip(u, v))

    cols = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for _ in range(n):
        cols = list(map(step, cols))
    cols = [tuple(x - (i == j) for j, x in enumerate(col)) for i, col in enumerate(cols)]
    adj = [cross(cols[i - 2], cols[i - 1]) for i in range(3)]
    K = abs(dot(adj[0], cols[0]))

    C = Counter()

    def ok(w):
        cyc = w + w
        if s:
            if "111" in cyc:
                return False
            if 3 * w.count("1") == 2 * n:
                return False
        else:
            if any("1" + "0" * i + "1" in cyc for i in range(4)):
                return False
            if 5 * w.count("1") == n:
                return False
        return True

    # Iterative DFS over admissible words. State: (word, value vector, last-run).
    stack = [("", (0, 0, 0))]
    while stack:
        w, v = stack.pop()
        if len(w) == n:
            if ok(w):
                C[tuple(dot(r, v) % K for r in adj)] += 1
            continue
        stack.append((w + "0", step(v, 0)))
        if s:
            if not w.endswith("11"):
                stack.append((w + "1", step(v, 1)))
        elif "1" not in w[-4:]:
            stack.append((w + "1", step(v, 1)))

    hist = Counter(C.values())
    hist[0] = K - len(C)
    total = sum(C.values())
    E = total - K
    U = sum(abs(f - 1) * m for f, m in hist.items())
    max_f = max(hist)
    return K, E, U, max_f, dict(sorted(hist.items()))


def middle_point_certificate():
    """Positive recurrent plastic gaps. A middle point would be three gaps
    x, y, x+y all strictly inside (0,1) in the recurrent set."""
    D = 10**10
    lo, hi = D, 2 * D
    while hi - lo > 1:
        m = (lo + hi) // 2
        if m**3 < m * D**2 + D**3:
            lo = m
        else:
            hi = m
    beta = lo / D
    gaps = []
    for b, c in product(range(-18, 19), range(-10, 11)):
        if not (b or c):
            continue
        x = b * lo * D + c * lo * lo
        err = abs(b) * D + abs(c) * (hi + lo)
        a0 = (-x) // (D * D)
        for a in range(a0 - 1, a0 + 3):
            if abs(a * D * D + x) < D * D + err:
                # real value sign via integer enclosure
                val_num = a * D * D + b * lo * D + c * lo * lo
                val_err = abs(b) * D + abs(c) * (hi + lo)
                if val_num > val_err:
                    gaps.append((a, b, c))
    # Forward closure under digit differences, recurrent part: keep vectors
    # that appear on a cycle of the unordered gap graph is heavier; here we
    # only test the additive relation inside the SAFE superset of all gaps
    # with |δ|<1. Absence of a middle point in the superset implies absence
    # in the recurrent subset.
    S = set(gaps)
    middles = []
    for x, y in product(gaps, repeat=2):
        z = (x[0] + y[0], x[1] + y[1], x[2] + y[2])
        if z in S and z != x and z != y and x != y:
            middles.append((x, y, z))
    return beta, len(gaps), len(middles)


def anisotropy():
    # Tetranacci x^4-x^3-x^2-x-1. Durand-Kerner, high iteration.
    def f(z):
        return ((z - 1) * z - 1) * z * z - z - 1  # z^4 - z^3 - z^2 - z - 1

    # actually compute directly
    def poly(z):
        return z**4 - z**3 - z**2 - z - 1

    roots = [1.9 + 0j, -0.7 + 0j, 0.3 + 0.8j, 0.3 - 0.8j]
    for _ in range(80):
        nxt = []
        for i, z in enumerate(roots):
            den = 1 + 0j
            for j, w in enumerate(roots):
                if i != j:
                    den *= z - w
            nxt.append(z - poly(z) / den)
        roots = nxt
    mods = sorted((abs(r) for r in roots), reverse=True)
    beta, rmax, rmid, rmin = mods
    # isotropic geometric mean of the three contracting moduli
    geom = (1 / beta) ** (1 / 3)
    kappa = __import__("math").log(beta) / __import__("math").log(1 / rmax)
    # q * rmax^{3h} with h=log_beta q grows like (beta * rmax**3)^h
    leak = beta * rmax**3
    return {
        "beta": beta,
        "moduli": mods[1:],
        "geom": geom,
        "kappa": kappa,
        "window_over_h": 1 + kappa,
        "isotropic_leak": leak,
        "max_poly_resid": max(abs(poly(r)) for r in roots),
    }


def main():
    t0 = time.perf_counter()
    print("=== PLASTIC ages 1..36: U vs L_n(1-z^4-z^5)-5[5|n] ===")
    print(f"{'n':>3} {'|H|':>8} {'E':>6} {'U':>6} {'pred':>6} {'maxf':>4} {'match':>5} hist")
    bad = []
    first3 = None
    for n in range(1, 37):
        K, E, U, mf, hist = census(0, n)
        pred = predicted(0, n)
        ok = U == pred
        if not ok:
            bad.append(n)
        if mf >= 3 and first3 is None:
            first3 = n
        if n >= 28 or n % 5 == 0 or not ok or mf >= 3:
            print(f"{n:3d} {K:8d} {E:6d} {U:6d} {pred:6d} {mf:4d} {str(ok):>5} {hist}")
    print("plastic mismatches", bad, "first f>=3", first3)

    print("=== TRIBONACCI ages 1..18: U vs L_n(1-2z^3-z^4)+2-6[3|n] ===")
    bad_t = []
    first3_t = None
    for n in range(1, 19):
        K, E, U, mf, hist = census(1, n)
        pred = predicted(1, n)
        ok = U == pred
        if not ok:
            bad_t.append(n)
        if mf >= 3 and first3_t is None:
            first3_t = n
        print(f"{n:3d} {K:8d} {E:6d} {U:6d} {pred:6d} {mf:4d} {str(ok):>5} {hist}")
    print("trib mismatches", bad_t, "first f>=3", first3_t)

    beta, ng, nm = middle_point_certificate()
    print(f"=== middle-point superset: beta~{beta:.6f} positive gaps {ng} additive middles {nm} ===")
    an = anisotropy()
    print("=== TETRANACCI anisotropy ===")
    for k, v in an.items():
        print(f"  {k}: {v}")
    print(f"elapsed {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
