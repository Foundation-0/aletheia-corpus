#!/usr/bin/env python3
"""Verifier A for Erdos #1210 claims (exact integer / Fraction arithmetic only).

M(n)  = max sum_{a in A} 1/(n-a) over pairwise coprime A subset [1,n).
S(n)  = sum_{p<n} 1/p.
L(n)  = sum_{1<=m<n, P^-(n-m) > m} 1/m        (self-rough set, P^-(1)=infinity)
U(n)  = 1/(n-1) + sum_{l prime < n} 1/(n - A_l(n)),  A_l(n) = max{a<n : minfac(a)=l}

Algorithm for M(n): dynamic programming over "groups".  A prime p is small if
p*p < n.  Every a<n has at most one large prime factor, to the first power.
Group = one large prime q (options: q*k for k built from small primes) or one
small-only support.  State = bitmask of used small primes.  Weights are scaled
by D = lcm(1..n) so all arithmetic is in exact integers.

Usage: python3 -B -I verifier_a.py CLAIMS_FILE
Prints one verdict line per claim, then a summary line.  No floats, no assert.
"""
import sys
from fractions import Fraction
from math import gcd

LIMIT = 10 ** 6 + 5


def spf_table(n):
    spf = list(range(n + 1))
    i = 2
    while i * i <= n:
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
        i += 1
    return spf


SPF = None


def ensure_spf(n):
    global SPF
    if SPF is None or len(SPF) <= n:
        SPF = spf_table(max(n, 1000))


def prime_support(a):
    out = []
    while a > 1:
        p = SPF[a]
        out.append(p)
        while a % p == 0:
            a //= p
    return out


def is_prime(a):
    return a >= 2 and SPF[a] == a


def lcm_upto(n):
    d = 1
    for k in range(2, n + 1):
        d = d * k // gcd(d, k)
    return d


M_CACHE = {}


def exact_M(n):
    """Return (Fraction M(n), witness tuple)."""
    if n in M_CACHE:
        return M_CACHE[n]
    ensure_spf(n)
    if n == 2:
        res = (Fraction(1, 1), (1,))
        M_CACHE[n] = res
        return res
    D = lcm_upto(n)
    small = [p for p in range(2, n) if is_prime(p) and p * p < n]
    bit = {p: 1 << i for i, p in enumerate(small)}
    best_by_key = {}
    for a in range(2, n):
        mask = 0
        large = 0
        for p in prime_support(a):
            if p in bit:
                mask |= bit[p]
            else:
                large = p
        key = (mask, large)
        prev = best_by_key.get(key)
        if prev is None or a > prev:
            best_by_key[key] = a
    groups = {}
    for (mask, large), a in best_by_key.items():
        gkey = ('L', large) if large else ('S', mask)
        groups.setdefault(gkey, []).append((mask, D // (n - a), a))
    dp = {0: (0, ())}
    for gkey in sorted(groups):
        opts = groups[gkey]
        new = dict(dp)
        for s, (val, wit) in dp.items():
            for (m, w, a) in opts:
                if s & m:
                    continue
                t = s | m
                cand = val + w
                cur = new.get(t)
                if cur is None or cand > cur[0]:
                    new[t] = (cand, wit + (a,))
        dp = new
    bestval, bestwit = max(dp.values(), key=lambda x: x[0])
    total = Fraction(bestval + D // (n - 1), D)
    res = (total, tuple(sorted((1,) + bestwit)))
    M_CACHE[n] = res
    return res


def S_exact(n):
    ensure_spf(n)
    return sum((Fraction(1, p) for p in range(2, n) if is_prime(p)), Fraction(0))


def rough_set(n):
    ensure_spf(n)
    out = []
    for m in range(1, n):
        a = n - m
        if a == 1 or SPF[a] > m:
            out.append(m)
    return out


def L_exact(n):
    return sum((Fraction(1, m) for m in rough_set(n)), Fraction(0))


def U_exact(n):
    ensure_spf(n)
    last = {}
    for a in range(2, n):
        last[SPF[a]] = a
    tot = Fraction(1, n - 1)
    for l, a in last.items():
        tot += Fraction(1, n - a)
    return tot


def pairwise_coprime(xs):
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            if gcd(xs[i], xs[j]) != 1:
                return False
    return True


def check_exact(n, num, den):
    return exact_M(n)[0] == Fraction(num, den)


def check_witness(n, elems):
    if len(set(elems)) != len(elems):
        return False
    if any(a < 1 or a >= n for a in elems):
        return False
    if not pairwise_coprime(elems):
        return False
    s = sum((Fraction(1, n - a) for a in elems), Fraction(0))
    return s == exact_M(n)[0]


def check_sandwich(N):
    for n in range(2, N + 1):
        R = rough_set(n)
        if not pairwise_coprime([n - m for m in R]):
            return False
        Mv = exact_M(n)[0]
        if not (L_exact(n) <= Mv <= U_exact(n)):
            return False
    return True


def defects(N):
    ensure_spf(N)
    out = []
    S = Fraction(0)
    for n in range(2, N + 1):
        if is_prime(n - 1):
            S += Fraction(1, n - 1)
        out.append((n, exact_M(n)[0] - S))
    return out


def check_defect_max(N0, N, nstar, num, den):
    ds = [(n, d) for (n, d) in defects(N) if n >= N0]
    best = max(d for (_, d) in ds)
    arg = min(n for (n, d) in ds if d == best)
    return best == Fraction(num, den) and arg == nstar


def check_defect_le(N, num, den):
    c = Fraction(num, den)
    return all(d <= c for (_, d) in defects(N))


def check_eqset(N, num, den, ns):
    c = Fraction(num, den)
    got = sorted(n for (n, d) in defects(N) if d == c)
    return got == sorted(ns)


def check_ubound(N0, N, num, den):
    """For all N0<=n<=N: U(n)-S(n) <= num/den, certified with directed rounding.
    Fixed point K = 10**12: each 1/d in U rounded up, each 1/p in S rounded down."""
    if N > LIMIT:
        return False
    ensure_spf(N)
    K = 10 ** 12
    cup = [0] + [(K + d - 1) // d for d in range(1, N + 1)]
    lasts = []
    pos = {}
    S = 0
    ok = True
    for n in range(2, N + 1):
        a = n - 1
        if a >= 2:
            p = SPF[a]
            if p == a:
                pos[p] = len(lasts)
                lasts.append(a)
                S += K // p
            else:
                lasts[pos[p]] = a
        if n < N0:
            continue
        U = cup[n - 1]
        for x in lasts:
            U += cup[n - x]
        if (U - S) * den > num * K:
            ok = False
    return ok


def run(path):
    results = []
    with open(path) as fh:
        lines = [ln.strip() for ln in fh]
    for ln in lines:
        if not ln or ln.startswith('#'):
            continue
        tok = ln.split()
        kind = tok[0]
        try:
            if kind == 'EXACT':
                ok = check_exact(int(tok[1]), int(tok[2]), int(tok[3]))
            elif kind == 'WITNESS':
                ok = check_witness(int(tok[1]), [int(x) for x in tok[2].split(',')])
            elif kind == 'SANDWICH':
                ok = check_sandwich(int(tok[1]))
            elif kind == 'DEFECT_MAX':
                ok = check_defect_max(int(tok[1]), int(tok[2]), int(tok[3]), int(tok[4]), int(tok[5]))
            elif kind == 'DEFECT_LE':
                ok = check_defect_le(int(tok[1]), int(tok[2]), int(tok[3]))
            elif kind == 'EQSET':
                ok = check_eqset(int(tok[1]), int(tok[2]), int(tok[3]), [int(x) for x in tok[4].split(',')])
            elif kind == 'UBOUND':
                ok = check_ubound(int(tok[1]), int(tok[2]), int(tok[3]), int(tok[4]))
            else:
                ok = False
        except (ValueError, IndexError, ZeroDivisionError):
            ok = False
        results.append(('PASS' if ok else 'FAIL') + ' ' + ' '.join(tok[:2]))
    for r in results:
        print(r)
    npass = sum(1 for r in results if r.startswith('PASS'))
    print('SUMMARY pass=%d fail=%d total=%d' % (npass, len(results) - npass, len(results)))


if __name__ == '__main__':
    if len(sys.argv) != 2:
        print('usage: verifier_a.py CLAIMS')
        sys.exit(2)
    sys.setrecursionlimit(10000)
    run(sys.argv[1])
