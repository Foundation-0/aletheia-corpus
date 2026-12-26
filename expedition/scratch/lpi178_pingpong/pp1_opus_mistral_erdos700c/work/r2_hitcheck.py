"""Round 2 (Model B): independent re-verification of Round 1's six-prime hit claims.

A hit (squarefree n, largest prime P) means f(n) = n/P. By Onishi's criterion
(re-derived): for squarefree n, f(n) = n/P  <=>  no d in crit(n) is co-dominable,
where crit(n) = { d | n : d > P and d/s(d) <= P }, s(d) = smallest prime factor
of d, and "d co-dominable" means the digit boxes of the primes of d share an
interior point. (Equivalently: some subset S of primes with prod(S) > P and
prod(S)/min(S) <= P is co-dominable.)

This uses a DIFFERENT set family than Round 1's hitsearch.py (which used
minimal-product sets), a DIFFERENT co-dominability checker (r2_engine), and
witnesses are verified by direct digit comparison + the LD divisibility lemma.

Usage: python3 r2_hitcheck.py W PLO PHI   (W = number of primes, e.g. 6)
"""
import sys, os, itertools, multiprocessing as mp
from math import prod

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_engine import primes_upto, codominable_mine, factorint

def crit_sets(ps, P):
    """subsets S of ps with prod(S) > P and prod(S)/min(S) <= P (Onishi crit)."""
    out = []
    ps = sorted(ps)
    for r in range(2, len(ps) + 1):
        for S in itertools.combinations(ps, r):
            pr = prod(S)
            if pr > P and pr // S[0] <= P:
                out.append(S)
    # check largest-product first for fast refutation
    out.sort(key=lambda S: -prod(S))
    return out

def is_hit(n, ps, P):
    for S in crit_sets(ps, P):
        ok, k = codominable_mine(n, S)
        if ok:
            return False, (S, k)
    return True, None

def work_chunk(args):
    w, P, combos = args
    hits = []
    tested = 0
    for C in combos:
        ps = list(C) + [P]
        n = prod(ps)
        tested += 1
        ok, why = is_hit(n, ps, P)
        if ok:
            hits.append((n, ps))
    return P, tested, hits

def main():
    w = int(sys.argv[1])
    PLO = int(sys.argv[2])
    PHI = int(sys.argv[3])
    primes = primes_upto(PHI)
    tasks = []
    for P in primes:
        if P < PLO:
            continue
        small = [q for q in primes if q < P]
        if len(small) < w - 1:
            continue
        combos = list(itertools.combinations(small, w - 1))
        # split into chunks for parallelism
        CH = 4000
        for i in range(0, len(combos), CH):
            tasks.append((w, P, combos[i:i + CH]))
    print(f"w={w} P in [{PLO},{PHI}]: {len(tasks)} chunks", flush=True)
    allhits = []
    tottested = 0
    with mp.Pool(8) as pool:
        for P, tested, hits in pool.imap_unordered(work_chunk, tasks):
            tottested += tested
            for n, ps in hits:
                allhits.append((n, ps, P))
                print(f"HIT w={w} P={P} n={n} primes={ps}", flush=True)
    allhits.sort()
    print(f"TOTAL tested={tottested} hits={len(allhits)}", flush=True)
    for n, ps, P in allhits:
        print(f"  hit n={n} P={P} primes={ps}", flush=True)

if __name__ == "__main__":
    main()
