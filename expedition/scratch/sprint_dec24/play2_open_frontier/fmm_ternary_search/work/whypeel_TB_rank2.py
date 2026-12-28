#!/usr/bin/env python3
"""
Peel 2e: Serious tensor rank investigation for T_core (8x8x8).
- Better numerical ALS with many restarts
- Substitution method lower bound
- Check if T_core is a known tensor (e.g., structure tensor of an algebra)
"""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random
import math

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")
data = json.loads((BASE / "work/whypeel_TB_core.json").read_text())
T_core = data["T_core"]

n = 8
T_float = [[[float(T_core[i][j][k]) for k in range(n)] for j in range(n)] for i in range(n)]

# ---------- Better ALS with momentum and many restarts ----------
print("=== Serious numerical ALS ===")

def als(T, rank, n_iter=2000, seed=42, lr=1.0):
    random.seed(seed)
    A = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    B = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    C = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    
    best_err = float('inf')
    for it in range(n_iter):
        # Update A
        for i in range(n):
            G = [[B[j][r] * C[k][r] for j in range(n) for k in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            # Add regularization
            for r in range(rank):
                GGt[r][r] += 1e-8
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (j,k) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x:
                A[i] = x
        # Update B
        for j in range(n):
            G = [[A[i][r] * C[k][r] for i in range(n) for k in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            for r in range(rank):
                GGt[r][r] += 1e-8
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (i,k) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x:
                B[j] = x
        # Update C
        for k in range(n):
            G = [[A[i][r] * B[j][r] for i in range(n) for j in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            for r in range(rank):
                GGt[r][r] += 1e-8
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (i,j) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x:
                C[k] = x
        
        if it % 200 == 0 or it == n_iter - 1:
            err = sum((sum(A[i][r]*B[j][r]*C[k][r] for r in range(rank)) - T[i][j][k])**2 
                      for i,j,k in product(range(n),repeat=3))
            if err < best_err:
                best_err = err
            if err < 1e-12:
                return err, A, B, C
    err = sum((sum(A[i][r]*B[j][r]*C[k][r] for r in range(rank)) - T[i][j][k])**2 
              for i,j,k in product(range(n),repeat=3))
    return min(err, best_err), A, B, C

def solve_linear(M, b):
    n = len(M)
    Aug = [M[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        max_row = max(range(col, n), key=lambda r: abs(Aug[r][col]))
        if abs(Aug[max_row][col]) < 1e-14:
            return None
        Aug[col], Aug[max_row] = Aug[max_row], Aug[col]
        for r in range(col + 1, n):
            factor = Aug[r][col] / Aug[col][col]
            for c in range(col, n + 1):
                Aug[r][c] -= factor * Aug[col][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = Aug[i][n]
        for j in range(i + 1, n):
            x[i] -= Aug[i][j] * x[j]
        x[i] /= Aug[i][i]
    return x

# Try ranks 14, 15, 16, 17, 18 with many restarts
for rank in [14, 15, 16, 17, 18, 20]:
    best = float('inf')
    for seed in range(20):
        err, _, _, _ = als(T_float, rank, n_iter=500, seed=seed*1000+rank)
        if err < best:
            best = err
        if best < 1e-10:
            break
    status = "CONVERGED" if best < 1e-10 else f"err={best:.6f}"
    print(f"  rank {rank}: best error over 20 restarts = {status}")
    if best < 1e-10:
        print(f"  >>> Rank {rank} decomposition EXISTS (numerically)!")
        break

# ---------- Substitution method lower bound ----------
print("\n=== Substitution method lower bound ===")

def matrix_rank_float(M):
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

def contract_mode1(T, u):
    """Contract T (n1 x n2 x n3) with vector u in mode 1. Returns n2 x n3 matrix."""
    n1, n2, n3 = len(T), len(T[0]), len(T[0][0])
    M = [[0.0]*n3 for _ in range(n2)]
    for i in range(n1):
        for j in range(n2):
            for k in range(n3):
                M[j][k] += u[i] * T[i][j][k]
    return M

def min_slice_rank(T, mode=1, n_samples=5000):
    """Find minimum rank of T(u,.,.) over random unit vectors u."""
    n1 = len(T)
    best = float('inf')
    best_u = None
    random.seed(12345)
    for _ in range(n_samples):
        u = [random.uniform(-1, 1) for _ in range(n1)]
        norm = math.sqrt(sum(x*x for x in u))
        u = [x/norm for x in u]
        M = contract_mode1(T, u)
        r = matrix_rank_float(M)
        if r < best:
            best = r
            best_u = u
    return best, best_u

# For each mode, find the minimum slice rank
for mode in [1, 2, 3]:
    if mode == 1:
        T_mode = T_float
    elif mode == 2:
        T_mode = [[[T_float[i][j][k] for i in range(n)] for k in range(n)] for j in range(n)]
    else:
        T_mode = [[[T_float[i][j][k] for i in range(n)] for j in range(n)] for k in range(n)]
    r_min, u_best = min_slice_rank(T_mode, mode, n_samples=2000)
    print(f"  Mode-{mode}: minimum slice rank over 2000 random directions = {r_min}")

# ---------- Recursive substitution lower bound ----------
print("\n=== Recursive substitution lower bound ===")

def substitution_lower_bound(T, depth=0, max_depth=4):
    """Recursive substitution method lower bound."""
    n1, n2, n3 = len(T), len(T[0]), len(T[0][0])
    if n1 == 0 or n2 == 0 or n3 == 0:
        return 0
    if n1 == 1:
        # T is a matrix
        return matrix_rank_float([[T[0][j][k] for k in range(n3)] for j in range(n2)])
    
    if depth >= max_depth:
        # Fallback: flattening rank
        M = [[T[i][j][k] for j in range(n2) for k in range(n3)] for i in range(n1)]
        return matrix_rank_float(M)
    
    # Find direction u minimizing slice rank
    best_r = float('inf')
    best_u = None
    random.seed(999 + depth)
    for _ in range(500):
        u = [random.uniform(-1, 1) for _ in range(n1)]
        norm = math.sqrt(sum(x*x for x in u))
        if norm < 1e-10:
            continue
        u = [x/norm for x in u]
        M = contract_mode1(T, u)
        r = matrix_rank_float(M)
        if r < best_r:
            best_r = r
            best_u = u
    
    if best_u is None:
        return matrix_rank_float([[T[i][j][k] for j in range(n2) for k in range(n3)] for i in range(n1)])
    
    # Build complement: project T onto the orthogonal complement of best_u in mode 1
    # Find basis for orthogonal complement
    # Use Gram-Schmidt
    basis = [best_u]
    for i in range(n1):
        e = [0.0]*n1
        e[i] = 1.0
        # Orthogonalize against existing basis
        for b in basis:
            dot = sum(e[x]*b[x] for x in range(n1))
            e = [e[x] - dot*b[x] for x in range(n1)]
        norm = math.sqrt(sum(x*x for x in e))
        if norm > 1e-10:
            basis.append([x/norm for x in e])
        if len(basis) == n1:
            break
    
    # T' is T restricted to the complement (n1-1) x n2 x n3
    T_prime = []
    for b in basis[1:]:
        slice_ = [[sum(b[i]*T[i][j][k] for i in range(n1)) for k in range(n3)] for j in range(n2)]
        T_prime.append(slice_)
    
    rec = substitution_lower_bound(T_prime, depth+1, max_depth)
    return best_r + rec

lb = substitution_lower_bound(T_float, max_depth=5)
print(f"  Substitution lower bound (depth 5): {lb}")

# ---------- Check if T_core is the structure tensor of a known algebra ----------
print("\n=== Is T_core a structure tensor of an algebra? ===")
# A structure tensor of an n-dimensional algebra A has T[i][j][k] = coefficient of e_k in e_i * e_j.
# It satisfies: the mode-3 slices are the matrices of left multiplication.
# Key property: T is "semisimple" iff the algebra is semisimple.

# Check if T_core could be the structure tensor of M_2(Q) (2x2 matrices, 4-dim)
# tensored with something, or of a direct sum of algebras.

# M_2(Q) has structure tensor = <2,2,2> MM tensor (4x4x4).
# M_2(Q) + M_2(Q) would be 8-dim, structure tensor = <2,2,2> + <2,2,2> (8x8x8 block diag).

# Let's check if T_core satisfies the "associativity" condition:
# sum_m T[i][j][m] * T[m][k][l] == sum_m T[j][k][m] * T[i][m][l]
# (This is (e_i * e_j) * e_k == e_i * (e_j * e_k))

print("Checking associativity (structure tensor property)...")
assoc = True
for i,j,k,l in product(range(8), repeat=4):
    lhs = sum(T_core[i][j][m] * T_core[m][k][l] for m in range(8))
    rhs = sum(T_core[j][k][m] * T_core[i][m][l] for m in range(8))
    if lhs != rhs:
        assoc = False
        break
print(f"  Associative: {assoc}")

# Check commutativity
comm = all(T_core[i][j][k] == T_core[j][i][k] for i,j,k in product(range(8),repeat=3))
print(f"  Commutative: {comm}")

# ---------- Summary ----------
print("\n=== Summary of T_core invariants ===")
print(f"  Size: 8x8x8")
print(f"  Nonzeros: {sum(1 for i,j,k in product(range(8),repeat=3) if T_core[i][j][k] != 0)}/512")
print(f"  Entry values: {sorted(set(T_core[i][j][k] for i,j,k in product(range(8),repeat=3)))}")

# Flattening ranks
def flatten_m1(T):
    n = len(T)
    return [[T[i][j][k] for j in range(n) for k in range(n)] for i in range(n)]
print(f"  Mode-1 flattening rank: {matrix_rank_float([[float(x) for x in row] for row in flatten_m1(T_core)])}")

print("\nDone.")
