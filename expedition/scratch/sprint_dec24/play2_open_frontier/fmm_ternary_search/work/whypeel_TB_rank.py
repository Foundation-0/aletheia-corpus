#!/usr/bin/env python3
"""
Peel 2d: Find the tensor rank of T_core (8x8x8).
- Numerical ALS to get upper bound
- Check GL-equivalence to <2,2,2> + <2,2,2>
- Exact integer decomposition search
"""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")
data = json.loads((BASE / "work/whypeel_TB_core.json").read_text())
T_core = data["T_core"]  # 8x8x8 integers

# Convert to float for numerical work
T_float = [[[float(T_core[i][j][k]) for k in range(8)] for j in range(8)] for i in range(8)]

# ---------- Numerical ALS for tensor decomposition ----------
print("=== Numerical ALS for T_core rank ===")

def als_decompose(T, rank, n_iter=500, seed=42):
    """Simple ALS for 3-way tensor decomposition."""
    random.seed(seed)
    n = len(T)
    # Initialize random factor matrices
    A = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    B = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    C = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    
    for it in range(n_iter):
        # Update A: solve least squares for each row
        # T[i][j][k] = sum_r A[i][r] * B[j][r] * C[k][r]
        # For fixed i: T[i][:][:] = sum_r A[i][r] * (B[:,r] ⊗ C[:,r])
        # Build design matrix: columns are B[:,r] ⊗ C[:,r] flattened
        for i in range(n):
            # Build G[r][(j,k)] = B[j][r] * C[k][r]
            G = [[B[j][r] * C[k][r] for j in range(n) for k in range(n)] for r in range(rank)]
            # Solve G^T x = T[i] flattened
            # Normal equations: (G G^T) x = G t
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (j,k) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            # Solve GGt x = Gt
            x = solve_linear(GGt, Gt)
            if x:
                A[i] = x
        
        # Update B similarly
        for j in range(n):
            G = [[A[i][r] * C[k][r] for i in range(n) for k in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (i,k) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x:
                B[j] = x
        
        # Update C
        for k in range(n):
            G = [[A[i][r] * B[j][r] for i in range(n) for j in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (i,j) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x:
                C[k] = x
        
        # Compute error every 50 iterations
        if it % 50 == 0 or it == n_iter - 1:
            err = 0.0
            for i, j, k in product(range(n), repeat=3):
                pred = sum(A[i][r] * B[j][r] * C[k][r] for r in range(rank))
                err += (pred - T[i][j][k]) ** 2
            print(f"  iter {it}: error = {err:.6f}")
            if err < 1e-10:
                print(f"  Converged at iter {it}!")
                break
    
    # Final error
    err = 0.0
    for i, j, k in product(range(n), repeat=3):
        pred = sum(A[i][r] * B[j][r] * C[k][r] for r in range(rank))
        err += (pred - T[i][j][k]) ** 2
    return err, A, B, C

def solve_linear(M, b):
    """Solve M x = b using Gaussian elimination with partial pivoting."""
    n = len(M)
    # Augment
    Aug = [M[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        # Partial pivot
        max_row = max(range(col, n), key=lambda r: abs(Aug[r][col]))
        if abs(Aug[max_row][col]) < 1e-12:
            return None
        Aug[col], Aug[max_row] = Aug[max_row], Aug[col]
        for r in range(col + 1, n):
            factor = Aug[r][col] / Aug[col][col]
            for c in range(col, n + 1):
                Aug[r][c] -= factor * Aug[col][c]
    # Back substitution
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = Aug[i][n]
        for j in range(i + 1, n):
            x[i] -= Aug[i][j] * x[j]
        x[i] /= Aug[i][i]
    return x

# Try increasing ranks
for rank in [8, 10, 12, 14, 16]:
    print(f"\nTrying rank {rank}...")
    best_err = float('inf')
    for seed in range(5):
        err, A, B, C = als_decompose(T_float, rank, n_iter=200, seed=seed)
        if err < best_err:
            best_err = err
        if err < 1e-8:
            print(f"  Seed {seed}: CONVERGED (err={err:.2e})")
            break
    print(f"  Best error for rank {rank}: {best_err:.6f}")
    if best_err < 1e-8:
        print(f"  >>> Rank {rank} decomposition found numerically!")
        break

# ---------- Check GL-equivalence to <2,2,2> + <2,2,2> ----------
print("\n\n=== Checking GL-equivalence to <2,2,2> + <2,2,2> ===")

# <2,2,2> MM tensor (4x4x4)
def mm222():
    T = [[[0]*4 for _ in range(4)] for _ in range(4)]
    for i,j,k,l,h,g in product(range(2), repeat=6):
        a = i*2+j
        b = k*2+l
        c = h*2+g
        if j==k and l==h and g==i:
            T[a][b][c] = 1
    return T

T222 = mm222()

# <2,2,2> + <2,2,2> as 8x8x8 block diagonal
T_2x222 = [[[0]*8 for _ in range(8)] for _ in range(8)]
for i,j,k in product(range(4), repeat=3):
    T_2x222[i][j][k] = T222[i][j][k]
    T_2x222[i+4][j+4][k+4] = T222[i][j][k]

# Check invariants:
# 1. Flattening ranks (both should be 8)
def flatten_m1(T, n):
    return [[T[i][j][k] for j in range(n) for k in range(n)] for i in range(n)]

def rank_float(M):
    import copy
    M = [row[:] for row in M]
    rows, cols = len(M), len(M[0])
    rank = 0
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if abs(M[r][col]) > 1e-10:
                pivot = r
                break
        if pivot is None:
            continue
        M[rank], M[pivot] = M[pivot], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(rows):
            if r != rank and abs(M[r][col]) > 1e-10:
                factor = M[r][col]
                M[r] = [a - factor * b for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == rows:
            break
    return rank

fc_core = flatten_m1(T_float, 8)
fc_2x222 = flatten_m1(T_2x222, 8)
print(f"T_core mode-1 flattening rank: {rank_float(fc_core)}")
print(f"2x<2,2,2> mode-1 flattening rank: {rank_float(fc_2x222)}")

# 2. Check hyperdeterminant or other invariants
# For 2x2x2 tensors, the hyperdeterminant is a key invariant.
# For 8x8x8, we can look at the "mode-1 singular values" of the flattening.

# 3. A key invariant: the multilinear rank (flattening ranks in all modes)
# Both have (8,8,8). But there are more refined invariants.

# Let's check: for 2x<2,2,2>, the mode-1 flattening has a specific block structure.
# After a basis change, can we detect this?

# Actually, a simpler test: compute the tensor rank of T_core mod 2.
# If T_core is GL-equivalent to 2x<2,2,2> over Q, then mod 2 they should have
# the same tensor rank (since GL_8(F2) acts).

# But this is getting complex. Let me try a different approach:
# Try to find the tensor rank by looking at the " substitution method" lower bound.

print("\n=== Substitution method lower bound ===")
# The substitution method: pick a vector in mode 1, contract T with it,
# get a matrix (mode-2 x mode-3), its rank gives a lower bound.
# Specifically: rank(T) >= rank(T ×_1 u) for any u, where ×_1 is contraction.

# Actually the standard substitution lower bound:
# rank(T) >= rank(T_{1}) where T_{1} is obtained by "subtracting" rank-1 terms.

# Let me try a simpler bound: for each mode-1 slice (fixing i), 
# the matrix T[i][:][:] has some rank. The tensor rank is at least
# the maximum over i of rank(T[i][:][:]).

print("Mode-1 slice ranks (matrix rank of T[i][:][:]):")
for i in range(8):
    M = [[T_core[i][j][k] for k in range(8)] for j in range(8)]
    r = rank_float([[float(x) for x in row] for row in M])
    print(f"  i={i}: rank={r}")

print("\nMode-2 slice ranks:")
for j in range(8):
    M = [[T_core[i][j][k] for k in range(8)] for i in range(8)]
    r = rank_float([[float(x) for x in row] for row in M])
    print(f"  j={j}: rank={r}")

print("\nMode-3 slice ranks:")
for k in range(8):
    M = [[T_core[i][j][k] for j in range(8)] for i in range(8)]
    r = rank_float([[float(x) for x in row] for row in M])
    print(f"  k={k}: rank={r}")

# ---------- Try exact integer rank-1 subtraction ----------
print("\n\n=== Greedy exact rank-1 subtraction ===")
# Try to find integer rank-1 terms u⊗v⊗w that are "contained" in T_core
# (i.e., T_core - u⊗v⊗w has smaller support or lower rank)

# A rank-1 integer term u⊗v⊗w: we need T_core[i][j][k] = u[i]*v[j]*w[k] 
# for the support. This is very restrictive.

# Let's look at the support of T_core and see if there are obvious rank-1 components.

# Find all (i,j,k) where T_core is nonzero
support = [(i,j,k) for i,j,k in product(range(8),repeat=3) if T_core[i][j][k] != 0]
print(f"Support size: {len(support)}")

# Group by value
from collections import defaultdict
by_val = defaultdict(list)
for i,j,k in support:
    by_val[T_core[i][j][k]].append((i,j,k))
for val in sorted(by_val.keys()):
    print(f"  value {val}: {len(by_val[val])} entries")

print("\nDone with Peel 2d.")
