"""Independent audit of the six-prime search for P <= Pmax: every rejected n must have a witness k
whose gcd(n,C(n,k)) (Legendre factorial valuations, no Lucas code) is < n/P; every claimed hit is
re-checked by brute force elsewhere (fexact)."""
import sys, itertools
from math import prod
from codom import primerange
from hitsearch import is_hit
from verify_witness import gcd_n_binom
w, Pmax = int(sys.argv[1]), int(sys.argv[2])
primes = primerange(2, Pmax+1); tot = rej = hits = 0
for P in primes:
    small = [q for q in primes if q < P]
    for C in itertools.combinations(small, w-1):
        ps = list(C)+[P]; n = prod(ps); tot += 1
        ok, why = is_hit(n, ps, P)
        if ok: hits += 1; print("HIT", n, ps); continue
        S, k = why
        k = min(k, n-k)
        assert 1 < k <= n//2, (n, k)
        g = gcd_n_binom(n, k)
        assert g < n//P and g * prod(S) <= n, (n, S, k, g)
        rej += 1
print(f"w={w} P<={Pmax}: tested={tot} rejected-with-verified-witness={rej} hits={hits}")
