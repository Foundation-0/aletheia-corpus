"""Exhaustive search for squarefree P-hits f(n)=n/P(n) with omega(n)=w and P(n)=P.
Hit  <=>  no co-dominable S ⊆ primes(n) with prod(S) > P   (squarefree; Lucas).
Minimal violating S suffices; we test all S with prod(S)>P whose every proper subset has prod<=P (minimal by product),
   since co-dominability is monotone downward.  (Any co-dominable S with prod>P contains such a minimal-product subset.)
"""
import sys, itertools
from math import prod
from codom import common_min, primerange

def minimal_sets(ps, P):
    out = []
    ps = sorted(ps)
    for r in range(2, len(ps)+1):
        for S in itertools.combinations(ps, r):
            if prod(S) > P and all(prod(S[:j]+S[j+1:]) <= P for j in range(r)):
                out.append(S)
    return out

def is_hit(n, ps, P, mins=None):
    if mins is None: mins = minimal_sets(ps, P)
    # cheapest-first: pairs first
    for S in sorted(mins, key=len):
        k, _ = common_min(n, S, 1)
        if k is not None and k < n:
            return False, (S, k)
    return True, None

if __name__ == "__main__":
    w = int(sys.argv[1]); Pmax = int(sys.argv[2]); Pmin = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    primes = primerange(2, Pmax+1)
    for P in primes:
        if P < Pmin: continue
        small = [q for q in primes if q < P]
        if len(small) < w-1: continue
        cnt = hits = 0
        for C in itertools.combinations(small, w-1):
            ps = list(C) + [P]; n = prod(ps); cnt += 1
            ok, why = is_hit(n, ps, P)
            if ok:
                hits += 1
                print(f"HIT w={w} P={P} n={n} primes={ps}", flush=True)
        print(f"# w={w} P={P} tested={cnt} hits={hits}", flush=True)
