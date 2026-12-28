#!/usr/bin/env python3
"""Fast focused T_core analysis."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random, math

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")
data = json.loads((BASE / "work/whypeel_TB_core.json").read_text())
T_core = data["T_core"]
data2 = json.loads((BASE / "work/whypeel_TA_TB.json").read_text())
T_B = data2["T_B"]
n = 8

# ---------- Fast float matrix rank ----------
def mat_rank_float(M):
    M = [row[:] for row in M]
    rows, cols = len(M), len(M[0])
    rank = 0
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if abs(M[r][col]) > 1e-10:
                pivot = r; break
        if pivot is None: continue
        M[rank], M[pivot] = M[pivot], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(rows):
            if r != rank and abs(M[r][col]) > 1e-10:
                f = M[r][col]
                M[r] = [a - f*b for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == rows: break
    return rank

T_float = [[[float(T_core[i][j][k]) for k in range(n)] for j in range(n)] for i in range(n)]

# ---------- Random search for min slice rank ----------
print("=== Min slice rank (random search, float) ===")
random.seed(42)
for mode in [1, 2, 3]:
    if mode == 1:
        Tp = T_float
    elif mode == 2:
        Tp = [[[T_float[i][j][k] for i in range(n)] for k in range(n)] for j in range(n)]
    else:
        Tp = [[[T_float[i][j][k] for i in range(n)] for j in range(n)] for k in range(n)]
    
    best = 99
    for _ in range(50000):
        u = [random.uniform(-1, 1) for _ in range(n)]
        M = [[sum(u[i]*Tp[i][j][k] for i in range(n)) for k in range(n)] for j in range(n)]
        r = mat_rank_float(M)
        if r < best:
            best = r
        if best <= 2:
            break
    print(f"  Mode-{mode}: min slice rank = {best} (over 50000 random directions)")

# ---------- Structure tensor tests ----------
print("\n=== Structure tensor tests ===")
assoc = True
for i,j,k,l in product(range(8), repeat=4):
    lhs = sum(T_core[i][j][m] * T_core[m][k][l] for m in range(8))
    rhs = sum(T_core[j][k][m] * T_core[i][m][l] for m in range(8))
    if lhs != rhs:
        assoc = False
        break
print(f"  Associative: {assoc}")

# ---------- GCD analysis ----------
print("\n=== GCD analysis ===")
from math import gcd
g = 0
for a,b,c in product(range(16), repeat=3):
    g = gcd(g, abs(T_B[a][b][c]))
print(f"  GCD of all T_B entries: {g}")

g2 = 0
for i,j,k in product(range(8), repeat=3):
    g2 = gcd(g2, abs(T_core[i][j][k]))
print(f"  GCD of all T_core entries: {g2}")

# ---------- Mod-2 slice ranks ----------
print("\n=== Mod-2 slice ranks ===")
T_mod2 = [[[T_core[i][j][k] % 2 for k in range(8)] for j in range(8)] for i in range(8)]

def mat_rank_mod2(M):
    M = [[x % 2 for x in row] for row in M]
    rows, cols = len(M), len(M[0])
    rank = 0
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if M[r][col] == 1:
                pivot = r; break
        if pivot is None: continue
        M[rank], M[pivot] = M[pivot], M[rank]
        for r in range(rows):
            if r != rank and M[r][col] == 1:
                M[r] = [(a + b) % 2 for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == rows: break
    return rank

for mode in [1,2,3]:
    ranks = []
    for idx in range(8):
        if mode == 1:
            M = [[T_mod2[idx][j][k] for k in range(8)] for j in range(8)]
        elif mode == 2:
            M = [[T_mod2[i][idx][k] for k in range(8)] for i in range(8)]
        else:
            M = [[T_mod2[i][j][idx] for j in range(8)] for i in range(8)]
        ranks.append(mat_rank_mod2(M))
    print(f"  Mode-{mode} mod-2 slice ranks: {ranks}")

# ---------- Quick numerical ALS (fewer iterations) ----------
print("\n=== Quick ALS (rank 16, 16, 3 restarts x 300 iter) ===")

def solve_linear(M, b):
    nn = len(M)
    Aug = [M[i][:] + [b[i]] for i in range(nn)]
    for col in range(nn):
        max_row = max(range(col, nn), key=lambda r: abs(Aug[r][col]))
        if abs(Aug[max_row][col]) < 1e-14:
            return None
        Aug[col], Aug[max_row] = Aug[max_row], Aug[col]
        for r in range(col + 1, nn):
            factor = Aug[r][col] / Aug[col][col]
            for c in range(col, nn + 1):
                Aug[r][c] -= factor * Aug[col][c]
    x = [0.0] * nn
    for i in range(nn - 1, -1, -1):
        x[i] = Aug[i][nn]
        for j in range(i + 1, nn):
            x[i] -= Aug[i][j] * x[j]
        x[i] /= Aug[i][i]
    return x

def quick_als(T, rank, n_iter, seed):
    random.seed(seed)
    A = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    B = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    C = [[random.uniform(-1, 1) for _ in range(rank)] for _ in range(n)]
    for it in range(n_iter):
        for i in range(n):
            G = [[B[j][r] * C[k][r] for j in range(n) for k in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            for r in range(rank): GGt[r][r] += 1e-8
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (j,k) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x: A[i] = x
        for j in range(n):
            G = [[A[i][r] * C[k][r] for i in range(n) for k in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            for r in range(rank): GGt[r][r] += 1e-8
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (i,k) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x: B[j] = x
        for k in range(n):
            G = [[A[i][r] * B[j][r] for i in range(n) for j in range(n)] for r in range(rank)]
            GGt = [[sum(G[r1][idx] * G[r2][idx] for idx in range(n*n)) for r2 in range(rank)] for r1 in range(rank)]
            for r in range(rank): GGt[r][r] += 1e-8
            Gt = [sum(G[r][idx] * T[i][j][k] for idx, (i,j) in enumerate(product(range(n),repeat=2))) for r in range(rank)]
            x = solve_linear(GGt, Gt)
            if x: C[k] = x
    err = sum((sum(A[i][r]*B[j][r]*C[k][r] for r in range(rank)) - T[i][j][k])**2 
              for i,j,k in product(range(n),repeat=3))
    return err

for rank in [16, 18, 20, 24]:
    best = float('inf')
    for seed in range(3):
        err = quick_als(T_float, rank, 300, seed*777+rank)
        if err < best: best = err
    print(f"  rank {rank}: best err = {best:.6f}")

print("\nDone.")
