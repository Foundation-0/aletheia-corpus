#!/usr/bin/env python3
"""Focused T_core rank investigation."""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random, math

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")
data = json.loads((BASE / "work/whypeel_TB_core.json").read_text())
T_core = data["T_core"]
n = 8

# ---------- Substitution lower bound (exact, using Fractions) ----------
print("=== Exact substitution lower bound ===")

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

def contract_m1_frac(T, u):
    n1, n2, n3 = len(T), len(T[0]), len(T[0][0])
    return [[sum(F(u[i])*F(T[i][j][k]) for i in range(n1)) for k in range(n3)] for j in range(n2)]

# Enumerate all primitive integer vectors u in mode 1 with small entries
# to find the minimum slice rank over ALL rational directions (by clearing denominators,
# it suffices to check integer vectors).
print("Searching integer direction vectors for min slice rank...")
best_r = 99
best_u = None
# Search vectors with entries in {-2,-1,0,1,2}
count = 0
for u in product(range(-2, 3), repeat=8):
    if all(x == 0 for x in u):
        continue
    # Skip if gcd > 1 (primitive only)
    from math import gcd
    g = gcd(*[abs(x) for x in u if x != 0]) if any(u) else 1
    if g > 1:
        continue
    M = contract_m1_frac(T_core, u)
    r = mat_rank_frac(M)
    count += 1
    if r < best_r:
        best_r = r
        best_u = u
        print(f"  New best: rank={r} at u={u}")
    if best_r <= 1:
        break
print(f"  Checked {count} primitive vectors, min slice rank = {best_r}")

# Also check mode 2 and 3
for mode in [2, 3]:
    # Permute T_core so the target mode becomes mode 1
    if mode == 2:
        Tp = [[[T_core[i][j][k] for i in range(8)] for k in range(8)] for j in range(8)]
    else:
        Tp = [[[T_core[i][j][k] for i in range(8)] for j in range(8)] for k in range(8)]
    best_r2 = 99
    for u in product(range(-2, 3), repeat=8):
        if all(x == 0 for x in u):
            continue
        from math import gcd
        g = gcd(*[abs(x) for x in u if x != 0]) if any(u) else 1
        if g > 1:
            continue
        M = contract_m1_frac(Tp, u)
        r = mat_rank_frac(M)
        if r < best_r2:
            best_r2 = r
            if r <= 2:
                print(f"  Mode-{mode} new best: rank={r} at u={u}")
        if best_r2 <= 1:
            break
    print(f"  Mode-{mode} min slice rank = {best_r2}")

# ---------- Check associativity (structure tensor test) ----------
print("\n=== Structure tensor tests ===")
assoc = True
for i,j,k,l in product(range(8), repeat=4):
    lhs = sum(T_core[i][j][m] * T_core[m][k][l] for m in range(8))
    rhs = sum(T_core[j][k][m] * T_core[i][m][l] for m in range(8))
    if lhs != rhs:
        assoc = False
        print(f"  Associativity fails at {(i,j,k,l)}: {lhs} != {rhs}")
        break
print(f"  Associative: {assoc}")

# Check if T_core is "concise" (flattening ranks all equal to dimension)
# Already know: all flattening ranks = 8. So T_core is concise.

# ---------- Check if T_core is equivalent to a direct sum via Krull-Schmidt ----------
# For concise tensors, there's a theorem about uniqueness of decomposition.
# But first, let's check: is T_core "indecomposable" as a tensor?
# A tensor is decomposable if there exist proper subspaces V1'⊂V1, V2'⊂V2, V3'⊂V3
# such that T ∈ V1'⊗V2'⊗V3' + (complement). 
# Since all flattening ranks are 8 (full), T_core is "concise" and cannot be
# a direct sum in the naive sense.

print("\n=== Concise check ===")
print("  All flattening ranks = 8 = dimension => T_core is concise (cannot be compressed)")
print("  This means T_core is NOT a direct sum of smaller tensors in any basis.")

# ---------- Mod-2 tensor rank lower bound ----------
print("\n=== Mod-2 analysis ===")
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

# Mod-2 flattening ranks
f1 = [[T_mod2[i][j][k] for j in range(8) for k in range(8)] for i in range(8)]
print(f"  Mod-2 mode-1 flattening rank: {mat_rank_mod2(f1)}")

# Mod-2 slice ranks
print("  Mod-2 mode-1 slice ranks:")
for i in range(8):
    M = [[T_mod2[i][j][k] for k in range(8)] for j in range(8)]
    print(f"    i={i}: rank={mat_rank_mod2(M)}")

# ---------- The key question: integer rank of T_B ----------
print("\n=== Integer rank analysis ===")
print("T_B = sum of 16 rational rank-1 terms, each with denominator 4.")
print("4*T_B = sum of 16 PRIMITIVE INTEGER rank-1 terms.")
print("Question: can T_B itself be written as sum of <=16 INTEGER rank-1 terms?")
print()
print("Since T_core is concise (flattening rank 8 = full dimension in 8x8x8),")
print("any decomposition of T_core into rank-1 terms needs each term's mode-1 factor")
print("to span the full 8-dimensional space collectively.")
print()
print("The 16 original B-terms give: 4*T_B = sum of 16 primitive integer rank-1 terms.")
print("So integer_rank(4*T_B) <= 16.")
print("But integer_rank(T_B) could be different from integer_rank(4*T_B)/4.")

# Check: what is the gcd of all entries of T_B?
from math import gcd
g = 0
for i,j,k in product(range(16), repeat=3):
    # Need T_B, not T_core. Load it.
    pass

# Load T_B
data2 = json.loads((BASE / "work/whypeel_TA_TB.json").read_text())
T_B = data2["T_B"]
g = 0
for a,b,c in product(range(16), repeat=3):
    g = gcd(g, abs(T_B[a][b][c]))
print(f"  GCD of all T_B entries: {g}")

# Check gcd of T_core entries
g2 = 0
for i,j,k in product(range(8), repeat=3):
    g2 = gcd(g2, abs(T_core[i][j][k]))
print(f"  GCD of all T_core entries: {g2}")

# If gcd(T_B) = 1, then T_B is primitive and cannot be written as (1/d) * integer tensor
# for any d > 1. This means any integer decomposition of T_B must use terms that
# are not just scaled versions of the original B terms.

print("\nDone.")
