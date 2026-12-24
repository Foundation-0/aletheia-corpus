"""Lower-bound witnesses for n/f(n) on primorials y#: search co-dominable sets among the largest primes.
Each reported witness (S,k) is a certificate: k ≼_p n for all p in S, 0<k<n, hence gcd(n,C(n,k)) <= n/prod(S)."""
import sys, time, itertools, random
from math import log, prod
from codom import common_min, primerange
from verify_witness import gcd_n_binom

def search(n, ps, top, s, budget_steps=200000, tries=4000, seed=1):
    rnd = random.Random(seed)
    cand = sorted(ps)[-top:]
    best = None
    combos = list(itertools.combinations(cand, s))
    combos.sort(key=lambda C: -prod(C))
    for C in combos[:tries]:
        try:
            k, st = common_min(n, C, 1, maxsteps=budget_steps)
        except RuntimeError:
            continue
        if k is not None and k < n:
            return C, k
    return None

if __name__ == "__main__":
    for y in map(int, sys.argv[1:]):
        ps = primerange(2, y+1); n = prod(ps); L = log(n)
        found = None
        for s in range(2, 12):
            t = time.time()
            r = search(n, ps, top=min(len(ps), 3*s+6), s=s)
            if r is None:
                print(f"y={y} s={s}: none found (t={time.time()-t:.1f}s)", flush=True); break
            C, k = r
            g = gcd_n_binom(n, k)
            assert n // g >= prod(C)
            found = (C, k, n//g)
            print(f"y={y} s={s} S={C} n/gcd={n//g} A={log(n//g)/log(L):.2f} log(n/gcd)/loglog^2={log(n//g)/log(L)**2:.2f} k~10^{len(str(k))-1} t={time.time()-t:.1f}s", flush=True)
