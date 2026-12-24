"""
Round 2 (Model B) — Structural analysis of co-dominable pairs.

Key question: for squarefree n and primes p,q | n, when is {p,q} co-dominable?
R1's B3 assumed witness k=pq with probability ~1/6.
We observe ~90% co-dominability. What are the actual witnesses?

Theory: for squarefree n, k ∈ Σ_p(n) implies p|k (since n ≡ 0 mod p, units digit of n in base p is 0).
So any common k must be a multiple of pq. Write k = pq * t where t | (n/(pq)).
The digit condition becomes: (q*t) ≼_p (n/p) and (p*t) ≼_q (n/q).

We enumerate all t and see which ones work, and how many t work on average.
"""
import sys, os, random
from math import prod, log

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_engine import primes_upto, factorint, digits_of, leq_digits

def all_witnesses(n, p, q):
    """All k in (0,n) with k ≼_p n and k ≼_q n. Returns list of (k, t) where k = p*q*t."""
    P = p * q
    if n % P != 0:
        return []
    M = n // P
    # t must divide M
    witnesses = []
    # enumerate divisors of M
    def divisors(m):
        ds = []
        for d in range(1, int(m ** 0.5) + 1):
            if m % d == 0:
                ds.append(d)
                if d * d != m:
                    ds.append(m // d)
        return sorted(ds)
    for t in divisors(M):
        k = P * t
        if k <= 0 or k >= n:
            continue
        if leq_digits(k, n, p) and leq_digits(k, n, q):
            witnesses.append((k, t))
    return witnesses

def analyze():
    rnd = random.Random(999)
    print("=== Witness structure for co-dominable pairs ===", flush=True)
    for y in [29, 37]:
        ps = primes_upto(y)
        print(f"\n  y={y}:", flush=True)
        stats = {"pairs": 0, "codom": 0, "t=1_works": 0, "num_t": [], "min_t": [], "max_t": []}
        for _ in range(300):
            S = [p for p in ps if rnd.random() < 0.5]
            if len(S) < 4:
                continue
            n = prod(S)
            Ss = sorted(S)
            for i in range(len(Ss)):
                for j in range(i + 1, len(Ss)):
                    p, q = Ss[i], Ss[j]
                    stats["pairs"] += 1
                    W = all_witnesses(n, p, q)
                    if W:
                        stats["codom"] += 1
                        ts = [t for k, t in W]
                        stats["num_t"].append(len(ts))
                        stats["min_t"].append(min(ts))
                        stats["max_t"].append(max(ts))
                        if 1 in ts:
                            stats["t=1_works"] += 1
        print(f"    pairs tested: {stats['pairs']}", flush=True)
        print(f"    co-dominable: {stats['codom']} ({100*stats['codom']/max(stats['pairs'],1):.1f}%)", flush=True)
        if stats["codom"]:
            print(f"    of which t=1 (k=pq) works: {stats['t=1_works']} ({100*stats['t=1_works']/stats['codom']:.1f}%)", flush=True)
            import statistics
            print(f"    num valid t per pair: mean={statistics.mean(stats['num_t']):.1f} med={statistics.median(stats['num_t']):.1f} max={max(stats['num_t'])}", flush=True)
            print(f"    min t: mean={statistics.mean(stats['min_t']):.1f}", flush=True)
            print(f"    max t: mean={statistics.mean(stats['max_t']):.1f}", flush=True)

    # Detailed example
    print("\n=== Detailed example: n = product of primes <= 13 ===", flush=True)
    ps = primes_upto(13)
    n = prod(ps)
    print(f"  n = {n} = {'*'.join(map(str,ps))}", flush=True)
    for i, p in enumerate(ps):
        for q in ps[i+1:]:
            W = all_witnesses(n, p, q)
            if W:
                ts = [t for k, t in W]
                print(f"    ({p:2d},{q:2d}): {len(W)} witnesses, t values: {ts[:10]}{'...' if len(ts)>10 else ''}", flush=True)
            else:
                print(f"    ({p:2d},{q:2d}): NONE", flush=True)

    # Verify the LD lemma: k ∈ Σ_p(n) => p | k for squarefree n
    print("\n=== Verify: k ∈ Σ_p(n) => p|k (squarefree n) ===", flush=True)
    bad = 0
    tot = 0
    for _ in range(500):
        y = rnd.choice([13, 17, 19, 23])
        ps = primes_upto(y)
        S = [p for p in ps if rnd.random() < 0.5]
        if len(S) < 3:
            continue
        n = prod(S)
        for p in S:
            for k in range(1, min(n, 5000)):
                if leq_digits(k, n, p):
                    tot += 1
                    if k % p != 0:
                        bad += 1
                        if bad < 5:
                            print(f"    FAIL: n={n} p={p} k={k} k%p={k%p}", flush=True)
    print(f"    {tot} pairs (k,p) with k ≼_p n, {bad} violations of p|k", flush=True)

if __name__ == "__main__":
    analyze()
