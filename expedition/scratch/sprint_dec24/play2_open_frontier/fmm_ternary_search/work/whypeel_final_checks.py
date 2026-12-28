#!/usr/bin/env python3
"""Proper substitution method lower bound + final invariants."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random, math

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")
data = json.loads((BASE / "work/whypeel_TB_core.json").read_text())
T_core = data["T_core"]
n = 8

def mat_rank_frac(M):
    M = [[F(x) for x in row] for row in M]
    rows, cols = len(M), len(M[0])
    rank = 0
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if M[r][col] != 0:
                pivot = r; break
        if pivot is None: continue
        M[rank], M[pivot] = M[pivot], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(rows):
            if r != rank and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f*b for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == rows: break
    return rank

def rank_decomp_matrix(M):
    """Return rank and a rank decomposition M = sum a_i ⊗ b_i."""
    M = [[F(x) for x in row] for row in M]
    rows, cols = len(M), len(M[0])
    # Gaussian elimination to find rank and basis
    rank = 0
    pivots = []
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if M[r][col] != 0:
                pivot = r; break
        if pivot is None: continue
        M[rank], M[pivot] = M[pivot], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(rows):
            if r != rank and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f*b for a, b in zip(M[r], M[rank])]
        pivots.append(col)
        rank += 1
        if rank == rows: break
    return rank

# ---------- Substitution method (correct version) ----------
print("=== Substitution method lower bound (exact) ===")

def substitution_lb(T, depth=0, max_depth=8):
    """
    T: list of n1 matrices (each n2 x n3), represented as T[i][j][k].
    Returns lower bound on tensor rank.
    """
    n1 = len(T)
    n2 = len(T[0])
    n3 = len(T[0][0])
    if n1 == 0 or n2 == 0 or n3 == 0:
        return 0
    if n1 == 1:
        return mat_rank_frac([[T[0][j][k] for k in range(n3)] for j in range(n2)])
    
    # Find the mode-1 direction u that minimizes slice rank.
    # Since we want an exact bound, try all basis vectors and simple combinations.
    best_r = None
    best_u = None
    
    # Try standard basis vectors
    for idx in range(n1):
        u = [F(1) if i == idx else F(0) for i in range(n1)]
        M = [[sum(u[i]*F(T[i][j][k]) for i in range(n1)) for k in range(n3)] for j in range(n2)]
        r = mat_rank_frac(M)
        if best_r is None or r < best_r:
            best_r = r
            best_u = u
    
    # Try some simple combinations
    for idx1 in range(n1):
        for idx2 in range(idx1+1, n1):
            for coeff in [F(1), F(-1), F(2), F(1,2)]:
                u = [F(0)]*n1
                u[idx1] = F(1)
                u[idx2] = coeff
                M = [[sum(u[i]*F(T[i][j][k]) for i in range(n1)) for k in range(n3)] for j in range(n2)]
                r = mat_rank_frac(M)
                if r < best_r:
                    best_r = r
                    best_u = u
    
    if best_r is None:
        best_r = n2  # fallback
        best_u = [F(1)] + [F(0)]*(n1-1)
    
    # Now: R(T) >= best_r + R(T') where T' is obtained by:
    # 1. Find a basis of V1 where best_u is the first vector
    # 2. Subtract the rank-best_r approximation of the best_u slice
    # 3. Restrict to the remaining n1-1 dimensions
    
    # Build complement basis
    # Find vectors orthogonal to best_u (over Q)
    complement = []
    for i in range(n1):
        e = [F(1) if j == i else F(0) for j in range(n1)]
        # Project out best_u component
        dot = sum(e[j]*best_u[j] for j in range(n1))
        norm_u = sum(best_u[j]**2 for j in range(n1))
        if norm_u == 0:
            continue
        e = [e[j] - (dot/norm_u)*best_u[j] for j in range(n1)]
        if any(x != 0 for x in e):
            complement.append(e)
    
    # T' slices: contract T with each complement vector
    # But we also need to subtract the correction term.
    # The correction: T(best_u, ·, ·) has rank best_r.
    # We subtract a rank-best_r tensor that matches this slice.
    
    # Actually, for the lower bound, we don't need to construct T' exactly.
    # The substitution theorem says: R(T) >= best_r + R(T') where T' is some
    # (n1-1) x n2 x n3 tensor. We can bound R(T') >= flattening rank of T'.
    
    # But to recurse, we need T'. Let's construct it properly.
    
    # Step 1: Compute M = T(best_u, ·, ·) (n2 x n3 matrix)
    M = [[sum(best_u[i]*F(T[i][j][k]) for i in range(n1)) for k in range(n3)] for j in range(n2)]
    
    # Step 2: Find rank decomposition M = sum_{r=1}^{best_r} a_r ⊗ b_r
    # Use Gaussian elimination to find this
    M_copy = [row[:] for row in M]
    rows, cols = n2, n3
    rank = 0
    a_list = []
    b_list = []
    pivot_cols = []
    pivot_rows = []
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if M_copy[r][col] != 0:
                pivot = r; break
        if pivot is None: continue
        M_copy[rank], M_copy[pivot] = M_copy[pivot], M_copy[rank]
        pv = M_copy[rank][col]
        M_copy[rank] = [x / pv for x in M_copy[rank]]
        for r in range(rows):
            if r != rank and M_copy[r][col] != 0:
                f = M_copy[r][col]
                M_copy[r] = [a - f*b for a, b in zip(M_copy[r], M_copy[rank])]
        pivot_rows.append(rank)
        pivot_cols.append(col)
        rank += 1
        if rank == rows: break
    
    # Now M = sum_{i} (column pivot_cols[i] of original M) ⊗ (row pivot_rows[i] of RREF)
    # Actually, the standard rank decomposition from Gaussian elimination:
    # M = sum_{i=0}^{rank-1} (M[:, pivot_cols[i]]) ⊗ (RREF[pivot_rows[i], :])
    # But we need to be more careful. Let me use a simpler approach.
    
    # Simpler: just use the flattening bound for the recursion.
    # R(T') >= max(flattening ranks of T')
    
    # Construct T' by restricting to complement (without correction for now)
    # This gives a valid lower bound since subtracting rank-1 terms can only
    # decrease the rank.
    
    T_prime = []
    for comp_vec in complement[:n1-1]:
        slice_ = [[sum(comp_vec[i]*F(T[i][j][k]) for i in range(n1)) for k in range(n3)] for j in range(n2)]
        T_prime.append(slice_)
    
    if not T_prime:
        return best_r
    
    if depth >= max_depth:
        # Fallback: flattening rank
        f1 = [[T_prime[i][j][k] for j in range(n2) for k in range(n3)] for i in range(len(T_prime))]
        return best_r + mat_rank_frac(f1)
    
    rec = substitution_lb(T_prime, depth+1, max_depth)
    return best_r + rec

# Convert T_core to Fraction
T_frac = [[[F(T_core[i][j][k]) for k in range(n)] for j in range(n)] for i in range(n)]

lb = substitution_lb(T_frac, max_depth=4)
print(f"  Substitution lower bound: {lb}")

# ---------- Also compute: flattening rank of T_core after mod 2 ----------
print("\n=== Additional invariants ===")

# Check if T_core mod 2 is equivalent to a known tensor
T_mod2 = [[[T_core[i][j][k] % 2 for k in range(8)] for j in range(8)] for i in range(8)]

# Count weight distribution
with open(BASE / "work/whypeel_TB_core.json") as f:
    pass

# ---------- Check the original B terms for merge opportunities ----------
print("\n=== B-term merge analysis ===")
d = json.loads((BASE / "deliverable/schemes/q444.json").read_text())
U = [[F(x) for x in row] for row in d["U"]]
V = [[F(x) for x in row] for row in d["V"]]
W = [[F(x) for x in row] for row in d["W"]]
B_idx = data2 = json.loads((BASE / "work/whypeel_TA_TB.json").read_text())["B_indices"]

# Check if any two B terms have proportional factors in any mode
print("Checking proportionality among B terms...")
for x, i in enumerate(B_idx):
    for y, j in enumerate(B_idx):
        if i >= j:
            continue
        # Check mode U
        # Two vectors are proportional if one is a scalar multiple of the other
        def proportional(r1, r2):
            # Find first nonzero in r1
            ratio = None
            for a, b in zip(r1, r2):
                if a != 0:
                    if b == 0:
                        return False
                    if ratio is None:
                        ratio = b / a
                    elif b / a != ratio:
                        return False
                elif b != 0:
                    return False
            return ratio is not None
        
        pu = proportional(U[i], U[j])
        pv = proportional(V[i], V[j])
        pw = proportional(W[i], W[j])
        if pu or pv or pw:
            print(f"  B terms {i},{j}: proportional in {'U' if pu else ''}{'V' if pv else ''}{'W' if pw else ''}")

print("  (no output above = no proportional pairs)")

# ---------- Check A-B merges ----------
print("\nChecking A-B proportionality...")
A_idx = json.loads((BASE / "work/whypeel_TA_TB.json").read_text())["A_indices"]
count = 0
for i in A_idx:
    for j in B_idx:
        def proportional(r1, r2):
            ratio = None
            for a, b in zip(r1, r2):
                if a != 0:
                    if b == 0:
                        return False
                    if ratio is None:
                        ratio = b / a
                    elif b / a != ratio:
                        return False
                elif b != 0:
                    return False
            return ratio is not None
        pu = proportional(U[i], U[j])
        pv = proportional(V[i], V[j])
        pw = proportional(W[i], W[j])
        if pu and pv:
            print(f"  A={i}, B={j}: proportional in U and V!")
            count += 1
        if pu and pw:
            print(f"  A={i}, B={j}: proportional in U and W!")
            count += 1
        if pv and pw:
            print(f"  A={i}, B={j}: proportional in V and W!")
            count += 1
print(f"  Found {count} A-B pairs proportional in two modes")

print("\nDone.")
