#!/usr/bin/env python3
"""Fast targeted search for small n."""
from itertools import combinations, product
import random, sys

def pospart_diff(x, y):
    return tuple(max(0, a - b) for a, b in zip(x, y))

def D_plus_size(S):
    result = set()
    for x in S:
        for y in S:
            result.add(pospart_diff(x, y))
    return len(result)

def D_plus(S):
    result = set()
    for x in S:
        for y in S:
            result.add(pospart_diff(x, y))
    return result

def try_all_in_box(d, n, max_c):
    """Exhaustive over [0,max_c]^d, but with early termination."""
    all_pts = list(product(range(max_c+1), repeat=d))
    if len(all_pts) < n:
        return None, None
    best = n + 1
    bestS = None
    # Precompute all points as tuples
    for combo in combinations(all_pts, n):
        S = set(combo)
        sz = D_plus_size(S)
        if sz < best:
            best = sz
            bestS = S
            if best <= 2:  # can't do better than... well, lower bound is ceil(sqrt(n))
                import math
                if best <= math.ceil(math.sqrt(n)):
                    break
    return best, bestS

def random_hillclimb(d, n, max_c, trials=3000):
    all_pts = list(product(range(max_c+1), repeat=d))
    best = n + 1
    bestS = None
    for _ in range(trials):
        S = set(random.sample(all_pts, n))
        cur = D_plus_size(S)
        # Hill climb
        for _ in range(200):
            improved = False
            for p in random.sample(list(S), len(S)):
                for q in random.sample(all_pts, min(30, len(all_pts))):
                    if q in S: continue
                    S2 = (S - {p}) | {q}
                    sz2 = D_plus_size(S2)
                    if sz2 < cur:
                        S, cur = S2, sz2
                        improved = True
                        break
                if improved: break
            if not improved: break
        if cur < best:
            best, bestS = cur, S
    return best, bestS

if __name__ == "__main__":
    random.seed(42)
    print("n | d=1 | d=2 | d=3 | d=4 | best")
    print("--|-----|-----|-----|-----|-----")
    for n in range(2, 11):
        results = {}
        # d=1 is trivial: h_1(n) = n
        results[1] = n
        for d in [2, 3, 4]:
            # Choose box size
            if d == 2:
                max_c = 4 if n <= 8 else 5
            elif d == 3:
                max_c = 3 if n <= 8 else 4
            else:
                max_c = 2 if n <= 8 else 3
            total = (max_c+1)**d
            if total <= 20 and total >= n:
                sz, S = try_all_in_box(d, n, max_c)
            else:
                sz, S = random_hillclimb(d, n, max_c, trials=2000)
            results[d] = sz
        best = min(results.values())
        best_d = min(d for d, v in results.items() if v == best)
        flag = " *** h(n) < n ***" if best < n else ""
        print(f"{n} | {results[1]} | {results.get(2,'?')} | {results.get(3,'?')} | {results.get(4,'?')} | {best} (d={best_d}){flag}")
        sys.stdout.flush()
