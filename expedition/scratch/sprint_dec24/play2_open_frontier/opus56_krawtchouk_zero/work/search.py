"""Exact integer-root search for coeff(A,B,k) = [x^k](1-x)^A(1+x)^B = 0.

Reduction (duality): with N=A+B, m=N-2k, coeff(A,B,k)=0 iff
R_{A,m}(k) = sum_i (-1)^i C(k,i) C(m,A-2i) = 0 (k >= A, m >= 0, k+m >= A).
R is a polynomial in k of degree floor(A/2); all its real roots are isolated
exactly with Descartes bisection over Python ints.
"""
import sys
from math import comb, factorial

def coeff_direct(A, B, k):
    return sum((-1) ** j * comb(A, j) * comb(B, k - j) for j in range(0, min(A, k) + 1))

def poly_R(A, m):
    """Integer coefficients (low->high) of d! * R_{A,m}(k), d = floor(A/2)."""
    d = A // 2
    F = factorial(d)
    res = [0] * (d + 1)
    for i in range(d + 1):
        c = comb(m, A - 2 * i)
        if c == 0:
            continue
        # C(k,i) * i! = k(k-1)...(k-i+1)
        p = [1]
        for t in range(i):
            q = [0] * (len(p) + 1)
            for e, a in enumerate(p):
                q[e + 1] += a
                q[e] -= t * a
            p = q
        s = (-1) ** i * c * (F // factorial(i))
        for e, a in enumerate(p):
            res[e] += s * a
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def ev(p, x):
    r = 0
    for a in reversed(p):
        r = r * x + a
    return r

def taylor_shift(p, a):
    p = list(p)
    n = len(p)
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            p[j] += a * p[j + 1]
    return p

def variations(p):
    s = [a for a in p if a != 0]
    return sum(1 for x, y in zip(s, s[1:]) if (x > 0) != (y > 0))

def desc_count(p, a, b):
    """Descartes bound on #roots in open (a,b)."""
    q = taylor_shift(p, a)                     # P(a + y)
    w = b - a
    q = [c * w ** i for i, c in enumerate(q)]  # P(a + w y), y in (0,1)
    q = list(reversed(q))
    q = taylor_shift(q, 1)
    return variations(q)

def int_roots(p, lo, hi):
    """All integer roots of p in [lo, hi]."""
    out = []
    stack = [(lo, hi)]
    while stack:
        a, b = stack.pop()
        if b - a <= 8:
            out.extend(x for x in range(a, b + 1) if ev(p, x) == 0)
            continue
        v = desc_count(p, a, b)
        if v == 0:
            if ev(p, a) == 0: out.append(a)
            if ev(p, b) == 0: out.append(b)
            continue
        if v == 1:
            fa, fb = ev(p, a), ev(p, b)
            if fa == 0: out.append(a)
            if fb == 0: out.append(b)
            if fa != 0 and fb != 0 and (fa > 0) != (fb > 0):
                while b - a > 1:
                    c = (a + b) // 2
                    fc = ev(p, c)
                    if fc == 0:
                        out.append(c); break
                    if (fc > 0) == (fa > 0): a, fa = c, fc
                    else: b, fb = c, fc
            continue
        c = (a + b) // 2
        stack.append((a, c)); stack.append((c, b))
    return sorted(set(out))

def cauchy(p):
    lead = abs(p[-1])
    return 1 + max(-(-abs(a) // lead) for a in p[:-1]) if len(p) > 1 else 0

def zeros_for(A, m):
    """All k >= max(A, ... ) with coeff(A, 2k+m-A, k) = 0 and B >= 0."""
    p = poly_R(A, m)
    if len(p) == 1:
        return None if p[0] == 0 else []
    hi = max(cauchy(p), A + 1)
    ks = [k for k in int_roots(p, A, hi) if 2 * k + m - A >= 0]
    return ks

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "grid":
        A0, A1, m0, m1 = map(int, sys.argv[2:6])
        n = 0
        for A in range(A0, A1 + 1):
            for m in range(m0, m1 + 1):
                ks = zeros_for(A, m)
                n += 1
                if ks is None:
                    print("IDENTICALLY_ZERO", A, m, flush=True); continue
                for k in ks:
                    B = 2 * k + m - A
                    ok = coeff_direct(A, B, k) == 0
                    print("ZERO", A, B, k, "m=%d" % m, "direct_ok=%s" % ok, flush=True)
        print("DONE pairs=%d" % n, flush=True)
