#!/usr/bin/env python3
"""
Peel 2c: Continued analysis of T_core (8x8x8).
- Flattening ranks of T_core
- Block structure / direct sum decomposition
- Attempt to find low-rank decomposition
- Compare with known tensors
"""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from collections import Counter

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")
data = json.loads((BASE / "work/whypeel_TB_core.json").read_text())
T_core = data["T_core"]  # 8x8x8 integers
P1, P2, P3 = data["P1"], data["P2"], data["P3"]

def rank_exact(M):
    M = [[F(x) for x in row] for row in M]
    rows, cols = len(M), len(M[0])
    rank = 0
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        M[rank], M[pivot] = M[pivot], M[rank]
        pv = M[rank][col]
        M[rank] = [x / pv for x in M[rank]]
        for r in range(rows):
            if r != rank and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [a - factor * b for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == rows:
            break
    return rank

def rank_mod_p(M, p):
    M = [[x % p for x in row] for row in M]
    rows, cols = len(M), len(M[0])
    rank = 0
    for col in range(cols):
        pivot = None
        for r in range(rank, rows):
            if M[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        M[rank], M[pivot] = M[pivot], M[rank]
        inv = pow(M[rank][col], -1, p)
        M[rank] = [(x * inv) % p for x in M[rank]]
        for r in range(rows):
            if r != rank and M[r][col] % p != 0:
                factor = M[r][col]
                M[r] = [(a - factor * b) % p for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == rows:
            break
    return rank

# Flattening ranks of T_core
fc1 = [[T_core[i][j][k] for j in range(8) for k in range(8)] for i in range(8)]
fc2 = [[T_core[i][j][k] for i in range(8) for k in range(8)] for j in range(8)]
fc3 = [[T_core[i][j][k] for i in range(8) for j in range(8)] for k in range(8)]

print("=== T_core flattening ranks ===")
print(f"Over Q:  mode-1={rank_exact(fc1)}, mode-2={rank_exact(fc2)}, mode-3={rank_exact(fc3)}")
print(f"Over F2: mode-1={rank_mod_p(fc1,2)}, mode-2={rank_mod_p(fc2,2)}, mode-3={rank_mod_p(fc3,2)}")
print(f"Over F3: mode-1={rank_mod_p(fc1,3)}, mode-2={rank_mod_p(fc2,3)}, mode-3={rank_mod_p(fc3,3)}")

# ---------- Check for block-diagonal structure ----------
print("\n=== Block structure analysis ===")
# Check if T_core is block-diagonal: can we permute rows/cols to get blocks?
# Look at mode-1 support: which i indices co-occur with which j,k

# Build a graph: i ~ i' if they share a nonzero (j,k) slice
# Actually, let's look at the "communication" pattern

# For each pair (i,i'), check if there exist j,k with both T[i][j][k] and T[i'][j][k] nonzero
# If the tensor is a direct sum, the mode-1 indices split into groups that don't interact.

# Simpler: check if there's a nontrivial partition of {0..7} in each mode
# such that T[i][j][k] = 0 whenever i,j,k are not all in the same block.

# Let's compute the "interaction graph" in mode 1:
# i and i' interact if there exists (j,k) with T[i][j][k] != 0 and T[i'][j][k] != 0
def interaction_graph(T, mode, n=8):
    adj = [[False]*n for _ in range(n)]
    if mode == 1:
        for i in range(n):
            for i2 in range(n):
                for j in range(n):
                    for k in range(n):
                        if T[i][j][k] != 0 and T[i2][j][k] != 0:
                            adj[i][i2] = True
                            break
                    if adj[i][i2]:
                        break
    elif mode == 2:
        for j in range(n):
            for j2 in range(n):
                for i in range(n):
                    for k in range(n):
                        if T[i][j][k] != 0 and T[i][j2][k] != 0:
                            adj[j][j2] = True
                            break
                    if adj[j][j2]:
                        break
    else:
        for k in range(n):
            for k2 in range(n):
                for i in range(n):
                    for j in range(n):
                        if T[i][j][k] != 0 and T[i][j][k2] != 0:
                            adj[k][k2] = True
                            break
                    if adj[k][k2]:
                        break
    return adj

for mode in [1,2,3]:
    adj = interaction_graph(T_core, mode)
    # Find connected components
    n = 8
    visited = [False]*n
    components = []
    for start in range(n):
        if visited[start]:
            continue
        comp = []
        stack = [start]
        while stack:
            u = stack.pop()
            if visited[u]:
                continue
            visited[u] = True
            comp.append(u)
            for v in range(n):
                if adj[u][v] and not visited[v]:
                    stack.append(v)
        components.append(sorted(comp))
    print(f"Mode-{mode} interaction components: {components}")

# ---------- Try to identify T_core as a known tensor ----------
print("\n=== Comparing with known tensors ===")

# <2,2,2> MM tensor: 4x4x4, entries T[(i,j),(k,l),(h,g)] = delta_{j,k} delta_{l,h} delta_{g,i}
# for i,j,k,l,h,g in {0,1}
def mm222():
    T = [[[0]*4 for _ in range(4)] for _ in range(4)]
    for i,j,k,l,h,g in product(range(2), repeat=6):
        a = i*2+j  # mode-1 index (2x2 matrix row-major)
        b = k*2+l  # mode-2
        c = h*2+g  # mode-3
        if j==k and l==h and g==i:
            T[a][b][c] = 1
    return T

T222 = mm222()
print("<2,2,2> tensor nonzeros:", sum(1 for a,b,c in product(range(4),repeat=3) if T222[a][b][c]))

# Check if T_core could be <2,2,2> ⊕ <2,2,2> (block diagonal with two 4x4x4 blocks)
# If so, there would be a partition of {0..7} into two sets of 4 in each mode
# such that T is zero outside the diagonal blocks.

# Let's check all possible ways to split {0..7} into two groups of 4 in mode 1
# and see if any gives a block-diagonal structure.
from itertools import combinations

print("\nSearching for block-diagonal structure (4+4 split)...")
found_blocks = False
for split1 in combinations(range(8), 4):
    s1 = set(split1)
    s1b = set(range(8)) - s1
    for split2 in combinations(range(8), 4):
        s2 = set(split2)
        s2b = set(range(8)) - s2
        for split3 in combinations(range(8), 4):
            s3 = set(split3)
            s3b = set(range(8)) - s3
            # Check if T is supported only on (s1,s2,s3) and (s1b,s2b,s3b)
            ok = True
            for i,j,k in product(range(8), repeat=3):
                if T_core[i][j][k] != 0:
                    in1 = i in s1 and j in s2 and k in s3
                    in2 = i in s1b and j in s2b and k in s3b
                    if not (in1 or in2):
                        ok = False
                        break
            if ok:
                print(f"  Found block structure: mode1={sorted(s1)}/{sorted(s1b)}, mode2={sorted(s2)}/{sorted(s2b)}, mode3={sorted(s3)}/{sorted(s3b)}")
                found_blocks = True
        if found_blocks:
            break
    if found_blocks:
        break
if not found_blocks:
    print("  No 4+4 block-diagonal structure found.")

# ---------- Mod-2 tensor rank analysis ----------
print("\n=== Mod-2 analysis of T_core ===")
T_core_mod2 = [[[T_core[i][j][k] % 2 for k in range(8)] for j in range(8)] for i in range(8)]
nnz = sum(1 for i,j,k in product(range(8),repeat=3) if T_core_mod2[i][j][k])
print(f"T_core mod 2 nonzeros: {nnz} / 512")

# ---------- Try to find the tensor rank of T_core over Q ----------
print("\n=== Tensor rank bounds for T_core ===")
# Flattening lower bound: rank >= max(mode ranks) = 8
# But we can do better with substitution method or other bounds.

# Let's try a simple greedy approach: can we find rank-1 terms?
# A rank-1 term in 8x8x8 is u ⊗ v ⊗ w where u,v,w are 8-vectors.

# Actually, let's check: is T_core perhaps equal to the matrix multiplication
# tensor <2,2,2> in some basis? <2,2,2> has rank 7 and flattening rank 4.
# T_core has flattening rank 8, so it can't be just <2,2,2>.

# Could it be <2,2,2> ⊕ <2,2,2>? That would have flattening rank 8 and rank 14.
# Let's check if T_core mod 2 has the same invariants as <2,2,2> ⊕ <2,2,2> mod 2.

# Actually, a better approach: compute the "slice rank" or use the
# substitution method to get a better lower bound.

# Let me try the substitution method: pick a mode-1 vector, contract,
# and recurse on the resulting matrix.

# For now, let's just compute some basic invariants.

# Symmetry: check if T_core is symmetric under any permutations
print("\n=== Symmetry check ===")
# Check cyclic symmetry: T[i][j][k] == T[j][k][i]?
cyclic = all(T_core[i][j][k] == T_core[j][k][i] for i,j,k in product(range(8),repeat=3))
print(f"Cyclic symmetric (i,j,k)->(j,k,i): {cyclic}")
# Check full symmetry
full_sym = all(T_core[i][j][k] == T_core[j][i][k] for i,j,k in product(range(8),repeat=3))
print(f"Symmetric in modes 1,2: {full_sym}")

# ---------- Save analysis ----------
print("\n=== Summary ===")
print(f"T_core: 8x8x8 integer tensor")
print(f"  Entry distribution: {dict(sorted(Counter(T_core[i][j][k] for i,j,k in product(range(8),repeat=3)).items()))}")
print(f"  Nonzeros: {sum(1 for i,j,k in product(range(8),repeat=3) if T_core[i][j][k] != 0)}/512")
print(f"  Flattening ranks (Q): {rank_exact(fc1)}, {rank_exact(fc2)}, {rank_exact(fc3)}")
print(f"  Flattening ranks (F2): {rank_mod_p(fc1,2)}, {rank_mod_p(fc2,2)}, {rank_mod_p(fc3,2)}")
