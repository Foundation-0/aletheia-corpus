#!/usr/bin/env python3
"""
Deeper search: exact small-n values across dimensions, and construction exploration.
"""
from itertools import combinations, product
import sys, random

def pospart_diff(x, y):
    return tuple(max(0, a - b) for a, b in zip(x, y))

def D_plus(S):
    result = set()
    for x in S:
        for y in S:
            result.add(pospart_diff(x, y))
    return result

def exhaustive_h(d, n, max_coord):
    """Exhaustive search over all n-subsets of [0,max_coord]^d."""
    all_points = list(product(range(max_coord+1), repeat=d))
    if len(all_points) < n:
        return None, None
    best_size = float('inf')
    best_set = None
    total = 0
    for S_tuple in combinations(all_points, n):
        S = set(S_tuple)
        sz = len(D_plus(S))
        if sz < best_size:
            best_size = sz
            best_set = S
        total += 1
    print(f"  Exhaustive d={d} n={n} box=[0,{max_coord}]^{d}: {total} subsets, best |D_+| = {best_size}")
    if best_set:
        print(f"    S = {sorted(best_set)}")
    return best_size, best_set

def random_search_h(d, n, max_coord, num_trials=20000):
    """Random sampling + local optimization."""
    all_points = list(product(range(max_coord+1), repeat=d))
    best_size = float('inf')
    best_set = None
    for trial in range(num_trials):
        S = set(random.sample(all_points, min(n, len(all_points))))
        # Local optimization: hill climbing
        improved = True
        while improved:
            improved = False
            cur = len(D_plus(S))
            points_list = list(S)
            random.shuffle(points_list)
            for p in points_list:
                candidates = random.sample(all_points, min(50, len(all_points)))
                for q in candidates:
                    if q in S:
                        continue
                    S_new = (S - {p}) | {q}
                    if len(D_plus(S_new)) < cur:
                        S = S_new
                        improved = True
                        break
                if improved:
                    break
        final = len(D_plus(S))
        if final < best_size:
            best_size = final
            best_set = S
    return best_size, best_set

def check_small_n_all_d():
    """For n=2..8, check various d to find if h(n) < n anywhere."""
    print("=== Checking small n across dimensions ===")
    for n in range(2, 9):
        best_overall = n  # h(n) <= n always (take a chain)
        best_d = 1
        best_S = None
        for d in range(1, 5):
            # Box size heuristic
            max_c = 3 if n <= 6 else 4
            if d >= 3:
                max_c = 2 if n <= 6 else 3
            # Try exhaustive for small spaces
            total_pts = (max_c+1)**d
            if total_pts <= 12 and total_pts >= n:
                sz, S = exhaustive_h(d, n, max_c)
            else:
                sz, S = random_search_h(d, n, max_c, num_trials=5000)
            if sz is not None and sz < best_overall:
                best_overall = sz
                best_d = d
                best_S = S
        status = " <=== h(n) < n !" if best_overall < n else ""
        print(f"n={n}: best h(n) <= {best_overall} (d={best_d}){status}")
        if best_S and best_overall < n:
            print(f"    S = {sorted(best_S)}")

if __name__ == "__main__":
    check_small_n_all_d()
