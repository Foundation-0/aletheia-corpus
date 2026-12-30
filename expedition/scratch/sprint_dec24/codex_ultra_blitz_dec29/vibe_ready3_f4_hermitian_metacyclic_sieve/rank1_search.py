#!/usr/bin/env python3
"""Search for rank-1 Hermitian F4 codes with ODD minimum distance (esp. d>=3).

Rank-1 form on C forces p(x)=<x,x>=[phi(x)!=0], hence N_odd = 3M/4 exactly,
which VIOLATES the m=2 cut bound B1(2)=5M/8-4.  If a rank-1 code with odd
min dist d exists at an m=2 license cell, the m=2 exclusion would be unsound.
This search maps out where rank-1 odd-d codes exist.
"""
import itertools, random, sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f4_math_audit import F4, codewords_of, rank_hermitian, wt, systematic_codes

found = []


def check(G, n, k, tag):
    words = codewords_of(G)
    nz = [w for w in words if any(w)]
    if not nz:
        return
    d = min(wt(w) for w in nz)
    r = rank_hermitian(G)
    if r == 1 and d % 2 == 1:
        found.append({"n": n, "k": k, "d": d, "tag": tag,
                      "G": [list(row) for row in G]})


def main():
    cnt = 0
    for n in range(2, 7):
        for k in range(1, min(3, n) + 1):
            for G in systematic_codes(n, k):
                check(G, n, k, "exhaustive")
                cnt += 1
    print(f"exhaustive n<=6,k<=3: {cnt} codes, rank1-odd-d found: {len(found)}", flush=True)
    rng = random.Random(4242)
    cnt2 = 0
    for _ in range(40000):
        n = rng.randint(4, 12)
        k = rng.randint(2, min(5, n - 1))
        G = [tuple([1 if c == r else 0 for c in range(k)] +
                   [rng.choice(F4) for _ in range(n - k)]) for r in range(k)]
        check(G, n, k, "random")
        cnt2 += 1
    print(f"random: {cnt2} codes, total rank1-odd-d found: {len(found)}", flush=True)
    odds = sorted(set(f["d"] for f in found))
    print("odd d values among rank-1 codes:", odds, flush=True)
    big = [f for f in found if f["d"] >= 3]
    print(f"rank-1 codes with odd d>=3: {len(big)}", flush=True)
    for f in big[:5]:
        print("  EXAMPLE:", json.dumps(f), flush=True)
    # also count rank distribution for context
    out = {"exhaustive_codes": cnt, "random_codes": cnt2,
           "rank1_odd_d_total": len(found), "odd_d_values": odds,
           "rank1_odd_d_ge3": len(big), "examples_ge3": big[:5],
           "examples_all": found[:20]}
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           "rank1_search_out.json"), "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print("wrote rank1_search_out.json", flush=True)


main()
