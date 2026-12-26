"""Independent from-scratch exact-integer/rational cross-check (zero shared code).

Recomputes Sym^2 traces/moments, curve point counts p <= 500 by a different
algorithm (Legendre symbols via pow, no square-root tables), NS(E x E)
Gram/discriminant/Hodge-primitive identities, spectral-defect identity,
and moment-cone certificates. Exits nonzero on any mismatch.
"""

from fractions import Fraction as F

CURVES = {
    "11a1": ((0, -1, 1, -10, -20), {11}),
    "14a1": ((1, 0, 1, 4, -6), {2, 7}),
    "37a1": ((0, 0, 1, -1, 0), {37}),
    "389a1": ((0, 1, 1, -2, 0), {389}),
    "27a1": ((0, 0, 1, 0, -7), {3}),
    "32a1": ((0, 0, 0, -1, 0), {2}),
    "49a1": ((1, -1, 0, -2, -1), {7}),
}

FAIL = []


def chk(name, cond):
    if not cond:
        FAIL.append(name)


def isqrt(n):
    r = 0
    while (r + 1) * (r + 1) <= n:
        r += 1
    return r


def primes_upto(n):
    out = []
    for x in range(2, n + 1):
        if all(x % d for d in range(2, isqrt(x) + 1)):
            out.append(x)
    return out


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_legendre(c, p):
    """#E(F_p) = p + 1 + sum_x chi(rhs(x)) using Legendre symbols (odd p)."""
    a1, a2, a3, a4, a6 = c
    total = 0
    for x in range(p):
        # (2y + a1 x + a3)^2 = (a1 x + a3)^2 + 4(x^3 + a2 x^2 + a4 x + a6)
        d = (a1 * x + a3) ** 2 + 4 * (x ** 3 + a2 * x * x + a4 * x + a6)
        total += legendre(d, p)
    return p + 1 + total


def count_bruteforce2(c):
    # count over F_2 exhaustively
    a1, a2, a3, a4, a6 = c
    pts = 1
    for x in (0, 1):
        for y in (0, 1):
            lhs = (y * y + a1 * x * y + a3 * y) % 2
            rhs = (x ** 3 + a2 * x * x + a4 * x + a6) % 2
            if lhs == rhs:
                pts += 1
    return pts


def ap_table():
    res = {}
    for name, (c, bad) in CURVES.items():
        rows = []
        for p in primes_upto(500):
            if p in bad:
                continue
            if p == 2:
                n = count_bruteforce2(c)
            else:
                n = count_legendre(c, p)
            a = p + 1 - n
            chk(f"{name} p={p} Hasse sharp a^2<=4p-3", a * a <= 4 * p - 3)
            b = a * a - p
            chk(f"{name} p={p} interval", -p <= b <= 3 * p - 3)
            chk(f"{name} p={p} b=-p iff a=0", (b == -p) == (a == 0))
            chk(f"{name} p={p} gap 4p-a^2", 4 * p - a * a == 3 * p - b)
            rows.append((p, a, b))
        res[name] = rows
        # moments through 4 over p <= 500
        n = len(rows)
        m = [sum(F(b, p) ** r for p, a, b in rows) / n for r in range(1, 5)]
        res[name + "_mom"] = m
    return res


def det(m):
    a = [[F(x) for x in r] for r in m]
    n = len(a)
    s = F(1)
    o = F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c]), None)
        if piv is None:
            return F(0)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            s = -s
        o *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            for k in range(c, n):
                a[r][k] -= f * a[c][k]
    return s * o


def bil(g, x, y):
    return sum(x[i] * g[i][j] * y[j] for i in range(len(x)) for j in range(len(y)))


def main():
    tables = ap_table()
    # theoretical moments check on p<=500 samples, with exact rational separation
    for name, (c, bad) in CURVES.items():
        n_rows = tables[name]
        n = len(n_rows)
        m2 = sum(F(b, p) ** 2 for p, a, b in n_rows) / n
        m3 = sum(F(b, p) ** 3 for p, a, b in n_rows) / n
        m4 = sum(F(b, p) ** 4 for p, a, b in n_rows) / n
        is_cm = name in ("27a1", "32a1", "49a1")
        tables[name + "_mom"] = [m2, m3, m4]
        if is_cm:
            chk(f"{name} CM m2 nearer 2", abs(m2 - 2) < abs(m2 - 1))
            chk(f"{name} CM m3 nearer 2 than 1", abs(m3 - 2) < abs(m3 - 1))
        else:
            chk(f"{name} nonCM m2 nearer 1", abs(m2 - 1) < abs(m2 - 2))
            chk(f"{name} nonCM m3 nearer 1", abs(m3 - 1) < abs(m3 - 2))
            chk(f"{name} nonCM m4 nearer 3 than 10", abs(m4 - 3) < abs(m4 - 10))
    # exact group separation non-CM vs CM at p <= 500
    for nn in ("11a1", "14a1", "37a1", "389a1"):
        for cc in ("27a1", "32a1", "49a1"):
            a2, a3, a4 = tables[nn + "_mom"]
            b2, b3, b4 = tables[cc + "_mom"]
            chk("m2 sep", b2 - a2 > F(1, 2))
            chk("m3 sep", b3 - a3 > 1)
            chk("m4 sep", b4 - a4 > 3)

    # Model moment laws (exact, independent binomial/trig-free Laurent closure)
    def mul(f, g):
        h = {}
        for i, a in f.items():
            for j, b in g.items():
                h[i + j] = h.get(i + j, 0) + a * b
        return {k: v for k, v in h.items() if v}

    def power(f, r):
        o = {0: 1}
        for _ in range(r):
            o = mul(o, f)
        return o

    x = {2: 1, 0: 1, -2: 1}
    # uniform-circle torus average of x^r = CT(x^r)
    torus = [power(x, r).get(0, 0) for r in range(7)]
    chk("torus moments", torus == [1, 1, 3, 7, 19, 51, 141])
    # Weyl semicircle non-CM: E[f] = CT(f * (2 - z^2 - z^-2))/2
    weyl = {0: 2, 2: -1, -2: -1}
    noncm = [F(mul(power(x, r), weyl).get(0, 0), 2) for r in range(7)]
    chk("nonCM moments", noncm == [F(v) for v in (1, 0, 1, 1, 3, 6, 15)])
    cm = [F(torus[r] + (-1) ** r, 2) for r in range(7)]
    chk("CM moments", cm == [F(v) for v in (1, 0, 2, 3, 10, 25, 71)])

    # Lattice identities across positive-discriminant pairs
    for d in range(1, 26):
        for t in range(-10, 11):
            D = 4 * d - t * t
            if D <= 0:
                continue
            g = [[0, 1, 1, 1], [1, 0, 1, d], [1, 1, 0, 1 + d - t], [1, d, 1 + d - t, 0]]
            chk("det G4", det(g) == -D)
            A, U, W = (1, -1, 0, 0), (-1, -1, 1, 0), (-d, -1, 0, 1)
            q0 = [[-bil(g, x0, y0) for y0 in (A, U, W)] for x0 in (A, U, W)]
            chk("K0 disc", det(q0) == 2 * D)
            # H0-perp characterization: a+b=0
            chk("H0 orth", all(bil(g, (1, 1, 0, 0), v) == 0 for v in (A, U, W)))
            H1 = (1, 1, 1, 0)
            # formula 2q = 4(a^2+ab+b^2) + D w^2 on H1-perp in (F1,F2,U,W) coords
            # check on test vectors a,b,w with z=a+b-t w/2 (cleared by 2)
            for a, b, w in ((1, 0, 1), (0, 1, 1), (2, -1, 2), (1, 1, 0)):
                # convert to F1,F2,Delta,Gamma coords: v = a F1 + b F2 + z U + w W
                # using U = (-1,-1,1,0), W = (-d,-1,0,1)
                z = F(a + b) - F(t * w, 2)
                v = (F(a) - z - d * w, F(b) - z - w, z, F(w))
                chk("H1 orth", bil(g, H1, v) == 0)
                chk("H1 formula", -2 * bil(g, v, v) == 4 * (a * a + a * b + b * b) + D * w * w)
            # H0-perp: a+b=0, general z and w=0 (and also check with w=1: 2z+tw shift)
            for a, z in ((1, 0), (2, 3), (-1, 2)):
                b = -a
                v = (F(a) - z, F(b) - z, F(z), F(0))
                chk("H0 orth", bil(g, (1, 1, 0, 0), v) == 0)
                chk("H0 formula", -2 * bil(g, v, v) == 4 * a * a + 4 * z * z)

    # Spectral defect identity, exact for symbolic integer test grid
    for s in range(0, 5):
        for k in range(0, 4):
            n = s + k
            for c in (-2, -1, 1, 2, 3):
                lam = [i - 2 for i in range(s)]
                xs = [v - c for v in lam]
                A = sum(xs) - k * c
                Fv = (sum(lam) - n * c) ** 2 + 2 * (sum(v * v for v in xs) + k * c * c)
                lhs = (s + 2) * Fv - 2 * k * c * c * (n + 2)
                rhs = sum((2 * v + A) ** 2 for v in xs) + sum(
                    (xi - xj) ** 2 for xi in xs for xj in xs)
                chk(f"defect s={s} k={k} c={c}", lhs == rhs and lhs >= 0)

    # Moment cone certificates as polynomial identities
    def pmul(f, g):
        h = [F(0)] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                h[i + j] += a * b
        return h

    certs = [
        ([1, -1, -1, 1], [[1, 1], [-1, 1], [-1, 1]]),
        ([3, 17, 21, -9], [[3, -1], [1, 3], [1, 3]]),
        ([4, 0, -3, 1], [[1, 1], [-2, 1], [-2, 1]]),
        ([12, 32, 15, -9], [[3, -1], [2, 3], [2, 3]]),
        ([3, 2, -1], [[1, 1], [3, -1]]),
    ]
    for poly, facs in certs:
        p = [F(1)]
        for f in facs:
            p = pmul(p, [F(v) for v in f])
        chk("cert identity", p == [F(v) for v in poly])
        # positivity on [-1,3] via exact endpoint/vertex check is implied by factor
        # signs; check exact values at dense rational grid too
        for num in range(-12, 37):
            xg = F(num, 12)
            val = sum(c * xg ** i for i, c in enumerate(poly))
            chk("cert nonneg", val >= 0)

    # Klein four fixed lines
    Dm = [[1, 0], [0, -1]]
    Sm = [[0, 1], [1, 0]]
    def mm(a, b):
        return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))]
                for i in range(len(a))]
    def conj(p, m):
        return mm(mm(p, m), p)
    basis = [[[1, 0], [0, -1]], [[0, 1], [1, 0]], [[0, 1], [-1, 0]]]
    def coords(m):
        return (m[0][0], F(m[0][1] + m[1][0], 2), F(m[0][1] - m[1][0], 2))
    md = [coords(conj(Dm, b)) for b in basis]
    ms = [coords(conj(Sm, b)) for b in basis]
    chk("conjD", md == [(1, 0, 0), (0, -1, 0), (0, 0, -1)])
    chk("conjS", ms == [(-1, 0, 0), (0, 1, 0), (0, 0, -1)])

    if FAIL:
        print("FAILURES:", len(FAIL))
        for f in FAIL[:20]:
            print(" ", f)
        raise SystemExit(1)
    print("INDEPENDENT CHECKS PASSED")
    for name in ("11a1", "14a1", "37a1", "389a1", "27a1", "32a1", "49a1"):
        print(name, "good primes p<=500:", len(tables[name]),
              "a_p sample:", [a for p, a, b in tables[name][:10]])


if __name__ == "__main__":
    main()
