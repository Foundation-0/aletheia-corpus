#!/usr/bin/env python3
"""
Systematic exploration of construction families for D_+(S).
"""
from itertools import product, combinations
import math

def pospart_diff(x, y):
    return tuple(max(0, a - b) for a, b in zip(x, y))

def D_plus(S):
    result = set()
    for x in S:
        for y in S:
            result.add(pospart_diff(x, y))
    return result

def box_slab(d, L, A, B):
    """S = {x in [0,L]^d : A <= sum x_i <= B}."""
    S = set()
    for x in product(range(L+1), repeat=d):
        s = sum(x)
        if A <= s <= B:
            S.add(x)
    return S

def box_multi_slab(d, L, constraints):
    """
    S = {x in [0,L]^d : for each (T, lo, hi) in constraints, lo <= sum_{i in T} x_i <= hi}.
    constraints: list of (frozenset(T), lo, hi)
    """
    S = set()
    for x in product(range(L+1), repeat=d):
        ok = True
        for T, lo, hi in constraints:
            s = sum(x[i] for i in T)
            if not (lo <= s <= hi):
                ok = False
                break
        if ok:
            S.add(x)
    return S

def analyze(S, name=""):
    D = D_plus(S)
    n = len(S)
    m = len(D)
    ratio = m / n if n > 0 else 0
    exponent = math.log(m) / math.log(n) if n > 1 and m > 1 else 0
    print(f"{name}: |S|={n}, |D_+|={m}, ratio={ratio:.4f}, exp={exponent:.4f}")
    return n, m, ratio, exponent

def test_d2_family():
    """Test 2D box-slab family (hexagon generalization)."""
    print("=== d=2 box-slab family ===")
    best = (1.0, None)
    for L in range(2, 9):
        for A in range(0, 2*L+1):
            for B in range(A, 2*L+1):
                S = box_slab(2, L, A, B)
                if len(S) < 2:
                    continue
                n, m, ratio, exp = analyze(S, f"L={L},A={A},B={B}")
                if ratio < best[0]:
                    best = (ratio, (L, A, B, n, m))
    print(f"Best d=2: ratio={best[0]:.4f} at L,A,B={best[1][:3]}, |S|={best[1][3]}, |D_+|={best[1][4]}")
    print()

def test_d3_family():
    """Test 3D box-slab family."""
    print("=== d=3 box-slab family ===")
    best = (1.0, None)
    for L in range(2, 7):
        for A in range(0, 3*L+1):
            for B in range(A, 3*L+1):
                S = box_slab(3, L, A, B)
                if len(S) < 2 or len(S) > 500:
                    continue
                D = D_plus(S)
                n, m = len(S), len(D)
                ratio = m / n
                if ratio < best[0]:
                    best = (ratio, (L, A, B, n, m))
                    print(f"  New best: L={L},A={A},B={B}: |S|={n}, |D_+|={m}, ratio={ratio:.4f}")
    print(f"Best d=3: ratio={best[0]:.4f} at L,A,B={best[1][:3]}, |S|={best[1][3]}, |D_+|={best[1][4]}")
    print()

def test_product_construction():
    """Test product of hexagons."""
    print("=== Product constructions ===")
    # H_1 = 7-point hexagon
    H1 = {(1,0),(2,0),(0,1),(1,1),(2,1),(0,2),(1,2)}
    n1, m1 = len(H1), len(D_plus(H1))
    print(f"H_1: |S|={n1}, |D_+|={m1}, ratio={m1/n1:.4f}, exp={math.log(m1)/math.log(n1):.4f}")
    
    # H_1 x H_1 in d=4
    S2 = set()
    for a in H1:
        for b in H1:
            S2.add(a + b)  # concatenate tuples
    n2, m2 = len(S2), len(D_plus(S2))
    print(f"H_1 x H_1: |S|={n2}, |D_+|={m2}, ratio={m2/n2:.4f}, exp={math.log(m2)/math.log(n2):.4f}")
    
    # H_1^3 in d=6
    S3 = set()
    for a in H1:
        for b in H1:
            for c in H1:
                S3.add(a + b + c)
    n3, m3 = len(S3), len(D_plus(S3))
    print(f"H_1^3: |S|={n3}, |D_+|={m3}, ratio={m3/n3:.4f}, exp={math.log(m3)/math.log(n3):.4f}")
    print()

def search_for_exponent_2_3():
    """Search for small sets with |D_+|^3 <= |S|^2 (exponent <= 2/3)."""
    print("=== Searching for exponent <= 2/3 ===")
    # We need |D_+|^3 <= |S|^2, i.e., |D_+| <= |S|^{2/3}
    # For |S|=8, need |D_+| <= 4
    # For |S|=27, need |D_+| <= 9
    # For |S|=64, need |D_+| <= 16
    
    # Brute force small sets in d=2,3
    for d in [2, 3]:
        for max_c in range(2, 5):
            all_pts = list(product(range(max_c+1), repeat=d))
            if len(all_pts) > 15:
                continue
            for n in range(4, min(len(all_pts)+1, 12)):
                target = math.ceil(n ** (2/3))
                for combo in combinations(all_pts, n):
                    S = set(combo)
                    m = len(D_plus(S))
                    if m <= target:
                        exp = math.log(m) / math.log(n)
                        print(f"  d={d}, box={max_c}: |S|={n}, |D_+|={m}, exp={exp:.4f} <= 2/3! S={sorted(S)}")
                        return
    print("  None found in search range.")
    print()

def test_subset_sum_polytope(d, L, A, B):
    """
    For S = [0,L]^d intersect {A <= sum <= B}, compute the theoretical
    upper bound on D_+ via subset-sum constraints, and compare with actual.
    """
    S = box_slab(d, L, A, B)
    if not S:
        return
    D = D_plus(S)
    
    # Compute f(S) for each subset S of coordinates
    from itertools import combinations as comb
    all_subsets = []
    for r in range(1, d+1):
        for T in comb(range(d), r):
            all_subsets.append(frozenset(T))
    
    def f(T):
        s = len(T)
        max_sum = min(s * L, B)
        min_sum = max(0, A - (d - s) * L)
        return max_sum - min_sum
    
    # g(T) = max_{S subset T} f(S)
    def g(T):
        best = 0
        T_list = list(T)
        for r in range(0, len(T_list)+1):
            for S_sub in comb(T_list, r):
                best = max(best, f(frozenset(S_sub)))
        return best
    
    # The polytope: u >= 0, sum_{i in T} u_i <= g(T) for all T
    # Count integer points in this polytope (brute force for small bounds)
    max_g = max(g(T) for T in all_subsets)
    polytope_points = set()
    for u in product(range(max_g+1), repeat=d):
        ok = True
        for T in all_subsets:
            if sum(u[i] for i in T) > g(T):
                ok = False
                break
        if ok:
            polytope_points.add(u)
    
    print(f"d={d}, L={L}, A={A}, B={B}: |S|={len(S)}, |D_+|={len(D)}, polytope bound={len(polytope_points)}")
    print(f"  D_+ subset of polytope: {D <= polytope_points}")
    if D != polytope_points:
        print(f"  |polytope \\ D_+| = {len(polytope_points - D)}")

if __name__ == "__main__":
    test_d2_family()
    test_d3_family()
    test_product_construction()
    search_for_exponent_2_3()
    
    print("=== Subset-sum polytope analysis ===")
    test_subset_sum_polytope(2, 4, 2, 6)  # hexagon-like
    test_subset_sum_polytope(3, 3, 3, 6)
    test_subset_sum_polytope(3, 4, 2, 8)
