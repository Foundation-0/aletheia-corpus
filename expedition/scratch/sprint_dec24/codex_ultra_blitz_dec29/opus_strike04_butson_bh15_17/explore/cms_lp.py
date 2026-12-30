"""Exploration: Czifra-Matolcsi-Szolosi positive-definite LP for BH(n,q).

Variables: w_X >= 0 for each vanishing multiset class X (mod rotation+Galois),
sum w_X = n-1.  For every multiset z of Z_q of size n with sum(z)=0 mod q:
    ghat(z) = 1 + sum_X w_X phi_X(z) >= lb(z)
phi_X(z) = average over arrangements and Galois of zeta^{x.z} (rational).
"""
import sys, itertools, math
from fractions import Fraction
from functools import lru_cache
from math import gcd, comb, factorial


def mobius(m):
    r, p = 1, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            r = -r
        p += 1
    if m > 1:
        r = -r
    return r


def totient(m):
    return sum(1 for k in range(1, m + 1) if gcd(k, m) == 1)


def ramanujan(q):
    ph = totient(q)
    out = []
    for s in range(q):
        g = gcd(s, q)
        m = q // g
        out.append(mobius(m) * ph // totient(m))
    return out


def vanishing_multisets(n, q):
    """All count vectors c in N^q, sum n, with sum c_a zeta^a = 0 (exact test via
    reduction mod cyclotomic polynomial over Z)."""
    # cyclotomic polynomial Phi_q coefficients
    phi = cyclo(q)
    deg = len(phi) - 1
    res = []

    def is_zero(c):
        # reduce polynomial sum c_a x^a modulo Phi_q
        p = list(c)
        for k in range(len(p) - 1, deg - 1, -1):
            if p[k]:
                f = p[k]
                for j in range(deg + 1):
                    p[k - deg + j] -= f * phi[j]
        return all(v == 0 for v in p[:deg])

    def rec(a, left, cur):
        if a == q - 1:
            cur.append(left)
            if is_zero(cur):
                res.append(tuple(cur))
            cur.pop()
            return
        for v in range(left + 1):
            cur.append(v)
            rec(a + 1, left - v, cur)
            cur.pop()

    rec(0, n, [])
    return res


def cyclo(q):
    # integer polynomial Phi_q as coefficient list (low->high)
    def polydiv(a, b):
        a = list(a)
        out = [0] * (len(a) - len(b) + 1)
        for k in range(len(a) - len(b), -1, -1):
            f = a[k + len(b) - 1] // b[-1]
            out[k] = f
            for j in range(len(b)):
                a[k + j] -= f * b[j]
        assert all(v == 0 for v in a[:len(b) - 1])
        return out
    p = [-1] + [0] * (q - 1) + [1]
    for d in range(1, q):
        if q % d == 0:
            p = polydiv(p, cyclo(d))
    return p


def units(q):
    return [r for r in range(1, q) if gcd(r, q) == 1]


def canon_class(c, q):
    best = None
    for r in units(q):
        for b in range(q):
            d = [0] * q
            for a in range(q):
                d[(r * a + b) % q] += c[a]
            t = tuple(d)
            if best is None or t > best:
                best = t
    return best


def classes(n, q):
    reps = {}
    for c in vanishing_multisets(n, q):
        k = canon_class(c, q)
        reps.setdefault(k, 0)
        reps[k] += 1
    return sorted(reps)


def zclass(d, q):
    best = None
    for r in units(q):
        e = [0] * q
        for b in range(q):
            e[(r * b) % q] += d[b]
        t = tuple(e)
        if best is None or t > best:
            best = t
    return best


def phi_value(c, d, q, ram):
    """Exact rational phi_X(z): X counts c, z counts d (both length q)."""
    n = sum(c)
    groups = [(b, d[b]) for b in range(q) if d[b]]
    m = len(groups)
    # DP over a-values; state: (tuple remaining capacities, s)
    states = {(tuple(g[1] for g in groups), 0): 1}
    for a in range(q):
        ca = c[a]
        if ca == 0:
            continue
        new = {}
        for (rem, s), w in states.items():
            # distribute ca among groups
            for split in compositions(ca, m, rem):
                ww = w
                s2 = s
                rem2 = list(rem)
                for j, mj in enumerate(split):
                    if mj:
                        ww *= comb(rem[j], mj)
                        s2 += a * groups[j][0] * mj
                        rem2[j] -= mj
                key = (tuple(rem2), s2 % q)
                new[key] = new.get(key, 0) + ww
        states = new
    tot = 0
    cnt = 0
    for (rem, s), w in states.items():
        tot += w * ram[s]
        cnt += w
    narr = factorial(n)
    for a in range(q):
        narr //= factorial(c[a])
    assert cnt == narr, (cnt, narr)
    return Fraction(tot, ram[0] * narr)


def compositions(total, parts, caps):
    if parts == 1:
        if total <= caps[0]:
            yield (total,)
        return
    for v in range(min(total, caps[0]) + 1):
        for rest in compositions(total - v, parts - 1, caps[1:]):
            yield (v,) + rest


def zfamily(n, q, maxvals):
    """Multisets z (count vectors) with sum = 0 mod q and support size <= maxvals
    (support counted including 0), up to Galois."""
    seen = set()
    out = []
    vals = list(range(q))
    for k in range(1, maxvals + 1):
        for support in itertools.combinations(vals, k):
            for mult in compositions_pos(n, k):
                d = [0] * q
                for b, mm in zip(support, mult):
                    d[b] = mm
                if sum(b * d[b] for b in range(q)) % q:
                    continue
                zc = zclass(d, q)
                if zc in seen:
                    continue
                seen.add(zc)
                out.append(zc)
    return out


def compositions_pos(total, parts):
    if parts == 1:
        yield (total,)
        return
    for v in range(1, total - parts + 2):
        for rest in compositions_pos(total - v, parts - 1):
            yield (v,) + rest


def prime_power_parts(q):
    out = []
    m = q
    p = 2
    while p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            out.append((p, p ** e))
        p += 1
    return out


def lower_bound(d, n, q):
    """Valid lower bound on ghat(z): if every z-value is a multiple of q/m for a
    prime-power m = p^e | q with p not dividing n, then ghat(z) >= 1/n."""
    supp = [b for b in range(q) if d[b]]
    for p, m in prime_power_parts(q):
        if n % p == 0:
            continue
        step = q // m
        if all(b % step == 0 for b in supp):
            return Fraction(1, n)
    return Fraction(0)


if __name__ == "__main__":
    n, q, maxvals = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    cl = classes(n, q)
    print("classes", len(cl))
