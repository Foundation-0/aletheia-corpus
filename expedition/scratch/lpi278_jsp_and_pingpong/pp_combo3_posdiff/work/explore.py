#!/usr/bin/env python3
"""
Exploration tools for positive-part difference sets D_+(S) in Z^d.
Exact integer arithmetic only.
"""
from itertools import combinations, product
from functools import lru_cache
import sys

def pospart_diff(x, y):
    """Coordinatewise positive part of x - y."""
    return tuple(max(0, a - b) for a, b in zip(x, y))

def D_plus(S):
    """Compute D_+(S) = {(x-y)_+ : x,y in S}."""
    result = set()
    for x in S:
        for y in S:
            result.add(pospart_diff(x, y))
    return result

def verify_hexagon():
    """Verify the 7-point hexagon has |D_+| = 6."""
    S7 = {(1,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2)}
    D = D_plus(S7)
    print(f"S_7: |S| = {len(S7)}, |D_+| = {len(D)}")
    print(f"D_+(S_7) = {sorted(D)}")
    # Check triangle claim
    triangle = {(a,b) for a in range(3) for b in range(3) if a+b <= 2}
    print(f"Triangle u1+u2<=2: {sorted(triangle)}")
    print(f"Match: {D == triangle}")
    return D == triangle and len(D) == 6

def verify_Hm(m):
    """Verify the scaled hexagon H_m."""
    H = set()
    for x1 in range(2*m+1):
        for x2 in range(2*m+1):
            if m <= x1+x2 <= 3*m:
                H.add((x1,x2))
    D = D_plus(H)
    expected_size = (2*m+1)*(2*m+2)//2
    expected_H_size = 3*m*m + 3*m + 1
    print(f"m={m}: |H_m| = {len(H)} (expected {expected_H_size}), |D_+| = {len(D)} (expected {expected_size})")
    print(f"  ratio |D_+|/|H| = {len(D)}/{len(H)} = {len(D)/len(H):.6f}")
    # Check D_+ is exactly the triangle
    triangle = {(a,b) for a in range(2*m+1) for b in range(2*m+1) if a+b <= 2*m}
    print(f"  D_+ == triangle: {D == triangle}")
    return len(H) == expected_H_size and len(D) == expected_size

def brute_force_h(d, n, max_coord, time_limit_samples=None):
    """
    Brute-force search for min |D_+(S)| over S subset [0,max_coord]^d with |S|=n.
    Returns (best_size, best_set).
    """
    all_points = list(product(range(max_coord+1), repeat=d))
    best_size = float('inf')
    best_set = None
    count = 0
    for S_tuple in combinations(all_points, n):
        S = set(S_tuple)
        D = D_plus(S)
        if len(D) < best_size:
            best_size = len(D)
            best_set = S
            print(f"  d={d} n={n}: new best |D_+| = {best_size} with S = {sorted(S)}")
        count += 1
        if time_limit_samples and count >= time_limit_samples:
            print(f"  ... sampled {count} subsets")
            break
    return best_size, best_set

def greedy_search(d, n, max_coord, num_trials=1000):
    """
    Greedy/randomized search: start with random set, try to minimize |D_+|.
    """
    import random
    all_points = list(product(range(max_coord+1), repeat=d))
    best_size = float('inf')
    best_set = None
    for trial in range(num_trials):
        S = set(random.sample(all_points, n))
        improved = True
        while improved:
            improved = False
            current_D_size = len(D_plus(S))
            # Try swapping one point
            for p in list(S):
                for q in all_points:
                    if q in S:
                        continue
                    S_new = (S - {p}) | {q}
                    if len(D_plus(S_new)) < current_D_size:
                        S = S_new
                        improved = True
                        break
                if improved:
                    break
        final_size = len(D_plus(S))
        if final_size < best_size:
            best_size = final_size
            best_set = S
            print(f"  d={d} n={n} trial={trial}: best |D_+| = {best_size}")
    return best_size, best_set

if __name__ == "__main__":
    print("=== Verifying seed observations ===")
    verify_hexagon()
    print()
    for m in range(1, 5):
        verify_Hm(m)
    print()
    
    print("=== Brute force small cases d=2 ===")
    # For small n, search in a small box
    for n in range(2, 8):
        # Heuristic: box size ~ n
        max_c = max(2, n // 2)
        print(f"n={n}, searching in [0,{max_c}]^2...")
        best, bestS = brute_force_h(2, n, max_c, time_limit_samples=50000)
        print(f"  Best found: |D_+| = {best}")
        print()
