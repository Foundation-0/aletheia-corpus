#!/usr/bin/env python3
"""
SOP-25 x SOP-27 Why-Peel analysis for PLAY2 FMM.
Peel 1: single-term traces, six-matrix word, oblique comparison.
Peel 2: T_A, T_B exact integer computation, flattening ranks, mod-2 analysis.
"""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")

# ---------------------------------------------------------------- load scheme
d = json.loads((BASE / "deliverable/schemes/q444.json").read_text())
U = [[F(x) for x in row] for row in d["U"]]
V = [[F(x) for x in row] for row in d["V"]]
W = [[F(x) for x in row] for row in d["W"]]
R = d["rank"]  # 48
assert R == 48 and len(U) == len(V) == len(W) == 48

# rigidity: integral (A) and fractional (B) sets
rig = json.loads((BASE / "deliverable/results/rigidity.jsonl").read_text().strip().split("\n")[0])
A = rig["integral"]   # 32 indices
B = rig["fractional"] # 16 indices
print(f"A ({len(A)}): {A}")
print(f"B ({len(B)}): {B}")

# -------------------------------------------------- helper: 4x4 matrix ops
def to_mat(row):  # row of 16 -> 4x4 list of lists
    return [row[4*i:4*i+4] for i in range(4)]

def matmul(X, Y):
    return [[sum(X[i][k]*Y[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

def trace(X):
    return sum(X[i][i] for i in range(4))

Um = [to_mat(r) for r in U]
Vm = [to_mat(r) for r in V]
Wm = [to_mat(r) for r in W]

# ============================================== PEEL 1: single-term traces
print("\n=== PEEL 1: Single-term traces tr(U_i V_i W_i) ===")
single_traces = []
for i in range(R):
    t = trace(matmul(matmul(Um[i], Vm[i]), Wm[i]))
    single_traces.append(t)
    tag = "A" if i in A else "B"
    frac = "FRACTIONAL" if t.denominator != 1 else "integer"
    print(f"  term {i:2d} [{tag}]: tr(U V W) = {t}  ({frac})")

n_frac_single = sum(1 for t in single_traces if t.denominator != 1)
print(f"\nFractional single traces: {n_frac_single} / 48")
print(f"  A terms with fractional single trace: {sum(1 for i in A if single_traces[i].denominator != 1)}")
print(f"  B terms with fractional single trace: {sum(1 for i in B if single_traces[i].denominator != 1)}")

# ----------------------- primitive scalar (mass) per term, as in invariants.py
from math import gcd, lcm
def primitive_scalar(row):
    den = lcm(*(x.denominator for x in row))
    ints = [int(x * den) for x in row]
    g = gcd(*ints) if any(ints) else 1
    return F(g, den)

print("\n=== Primitive scalar products (mass) per term ===")
masses = []
for i in range(R):
    m = primitive_scalar(U[i]) * primitive_scalar(V[i]) * primitive_scalar(W[i])
    masses.append(m)
    tag = "A" if i in A else "B"
    print(f"  term {i:2d} [{tag}]: mass = {m}")

mass_A = set(str(masses[i]) for i in A)
mass_B = set(str(masses[i]) for i in B)
print(f"\nDistinct masses in A: {mass_A}")
print(f"Distinct masses in B: {mass_B}")

# ---------------------------------- six-matrix word verification (spot check)
print("\n=== Six-matrix word spot-check (from rigidity.jsonl edges) ===")
edges = rig["edges"]
print(f"Total edges: {len(edges)}")
# Verify first few edges: word is tr(U_i V_a W_b U_j V_{i+j-a} W_{i+j-b})
for e in edges[:5]:
    i, j, a, b, val_str = e
    a2 = i + j - a
    b2 = i + j - b
    M = Um[i]
    M = matmul(M, Vm[a])
    M = matmul(M, Wm[b])
    M = matmul(M, Um[j])
    M = matmul(M, Vm[a2])
    M = matmul(M, Wm[b2])
    t = trace(M)
    match = "OK" if str(t) == val_str else f"MISMATCH (got {t})"
    print(f"  edge [{i},{j},{a},{b}]: cert={val_str}  recomputed={t}  {match}")

# Verify ALL edges
bad = 0
for e in edges:
    i, j, a, b, val_str = e
    a2 = i + j - a
    b2 = i + j - b
    M = Um[i]
    M = matmul(M, Vm[a]); M = matmul(M, Wm[b]); M = matmul(M, Um[j])
    M = matmul(M, Vm[a2]); M = matmul(M, Wm[b2])
    t = trace(M)
    if str(t) != val_str:
        bad += 1
        print(f"  MISMATCH edge {e}: got {t}")
print(f"Edge verification: {len(edges)-bad}/{len(edges)} OK")

# degree check
left_deg = {i: 0 for i in A}
right_deg = {j: 0 for j in B}
for e in edges:
    left_deg[e[0]] += 1
    right_deg[e[1]] += 1
print(f"Left degrees (A): min={min(left_deg.values())} max={max(left_deg.values())}")
print(f"Right degrees (B): min={min(right_deg.values())} max={max(right_deg.values())}")

# ============================================== PEEL 2: T_A and T_B exact
print("\n\n=== PEEL 2: T_A and T_B exact integer computation ===")

# The full tensor T = sum_r U[r] ⊗ V[r] ⊗ W[r]  in (4x4)⊗(4x4)⊗(4x4) = 16x16x16
# T[a][b][c] where a,b,c in [0,16)
# Brent entry: T[(i,j),(k,l),(h,g)] = delta_{j,k} delta_{l,h} delta_{g,i}
# i.e., the matrix multiplication tensor for <4,4,4>.

# Compute T_A = sum_{i in A} U[i] ⊗ V[i] ⊗ W[i]
# Compute T   = sum_{all r} U[r] ⊗ V[r] ⊗ W[r]  (should be the MM tensor)
# T_B = T - T_A

def outer_entry(u_row, v_row, w_row, a, b, c):
    return u_row[a] * v_row[b] * w_row[c]

# Build T_A as a 16x16x16 tensor of Fractions
T_A = [[[F(0) for _ in range(16)] for _ in range(16)] for _ in range(16)]
for i in A:
    for a, b, c in product(range(16), repeat=3):
        T_A[a][b][c] += U[i][a] * V[i][b] * W[i][c]

# Build full T
T_full = [[[F(0) for _ in range(16)] for _ in range(16)] for _ in range(16)]
for r in range(R):
    for a, b, c in product(range(16), repeat=3):
        T_full[a][b][c] += U[r][a] * V[r][b] * W[r][c]

# Verify T_full is the MM tensor (entries 0 or 1, integer)
mm_ok = True
for a, b, c in product(range(16), repeat=3):
    i, j = divmod(a, 4)  # a = i*4+j, U is n*m = 4*4, row-major: (i,j)
    k, l = divmod(b, 4)  # b = k*4+l, V is m*p = 4*4
    h, g = divmod(c, 4)  # c = h*4+g, W is p*n = 4*4
    expect = F(1) if (j == k and l == h and g == i) else F(0)
    if T_full[a][b][c] != expect:
        mm_ok = False
        print(f"  MM mismatch at {(a,b,c)}: got {T_full[a][b][c]}, expect {expect}")
print(f"T_full == MM tensor <4,4,4>: {mm_ok}")

# T_B = T_full - T_A
T_B = [[[T_full[a][b][c] - T_A[a][b][c] for c in range(16)] for b in range(16)] for a in range(16)]

# Check integrality of T_A and T_B
TA_int = all(T_A[a][b][c].denominator == 1 for a,b,c in product(range(16),repeat=3))
TB_int = all(T_B[a][b][c].denominator == 1 for a,b,c in product(range(16),repeat=3))
print(f"T_A all integer: {TA_int}")
print(f"T_B all integer: {TB_int}")

# Convert to int
T_A_int = [[[int(T_A[a][b][c]) for c in range(16)] for b in range(16)] for a in range(16)]
T_B_int = [[[int(T_B[a][b][c]) for c in range(16)] for b in range(16)] for a in range(16)]

# ---- (a) coefficient analysis of A terms and T_A
print("\n--- (a) Coefficient analysis ---")
max_A_term = 0
A_term_coeffs = set()
for i in A:
    for a, b, c in product(range(16), repeat=3):
        val = U[i][a] * V[i][b] * W[i][c]
        if val.denominator == 1:
            iv = int(val)
            A_term_coeffs.add(iv)
            max_A_term = max(max_A_term, abs(iv))
        else:
            print(f"  WARNING: A term {i} has fractional outer entry at {(a,b,c)}: {val}")
print(f"A-term outer product coefficients: {sorted(A_term_coeffs)}")
print(f"Max |coefficient| in any A term outer product: {max_A_term}")

# Are individual A-term factors ternary?
max_factor_A = 0
for i in A:
    for row in (U[i], V[i], W[i]):
        for x in row:
            if x.denominator == 1:
                max_factor_A = max(max_factor_A, abs(int(x)))
            else:
                max_factor_A = max(max_factor_A, abs(x))
print(f"Max |entry| in individual A-term factors (U,V,W rows): {max_factor_A}")

# T_A entry distribution
from collections import Counter
TA_counter = Counter()
for a,b,c in product(range(16),repeat=3):
    TA_counter[T_A_int[a][b][c]] += 1
print(f"T_A entry distribution: {dict(sorted(TA_counter.items()))}")

TB_counter = Counter()
for a,b,c in product(range(16),repeat=3):
    TB_counter[T_B_int[a][b][c]] += 1
print(f"T_B entry distribution: {dict(sorted(TB_counter.items()))}")

# ---- (b) flattening ranks of T_B
print("\n--- (b) Flattening ranks ---")

def flatten_mode1(T):  # 16 x 256
    return [[T[a][b][c] for b in range(16) for c in range(16)] for a in range(16)]
def flatten_mode2(T):  # 16 x 256
    return [[T[a][b][c] for a in range(16) for c in range(16)] for b in range(16)]
def flatten_mode3(T):  # 16 x 256
    return [[T[a][b][c] for a in range(16) for b in range(16)] for c in range(16)]

def rank_exact(M):
    """Rank over Q using Fraction Gaussian elimination."""
    M = [row[:] for row in M]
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
    """Rank over GF(p)."""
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

# Convert to Fraction for exact rank
T_B_frac = [[[F(T_B_int[a][b][c]) for c in range(16)] for b in range(16)] for a in range(16)]
T_A_frac = [[[F(T_A_int[a][b][c]) for c in range(16)] for b in range(16)] for a in range(16)]

for name, T in [("T_A", T_A_frac), ("T_B", T_B_frac), ("T_full", T_full)]:
    f1 = flatten_mode1(T)
    f2 = flatten_mode2(T)
    f3 = flatten_mode3(T)
    r1 = rank_exact([[F(x) for x in row] for row in f1])
    r2 = rank_exact([[F(x) for x in row] for row in f2])
    r3 = rank_exact([[F(x) for x in row] for row in f3])
    print(f"{name}: mode-1 rank={r1}, mode-2 rank={r2}, mode-3 rank={r3}")

# mod-2 ranks
print("\n--- mod-2 flattening ranks ---")
for name, T in [("T_A", T_A_int), ("T_B", T_B_int)]:
    f1 = flatten_mode1(T)
    f2 = flatten_mode2(T)
    f3 = flatten_mode3(T)
    r1 = rank_mod_p(f1, 2)
    r2 = rank_mod_p(f2, 2)
    r3 = rank_mod_p(f3, 2)
    print(f"{name} mod 2: mode-1 rank={r1}, mode-2 rank={r2}, mode-3 rank={r3}")

# mod-4
print("\n--- mod-4 flattening ranks of T_B ---")
for name, T in [("T_B", T_B_int)]:
    f1 = flatten_mode1(T)
    f2 = flatten_mode2(T)
    f3 = flatten_mode3(T)
    # mod 4 isn't a field, use mod 2 on T_B/2 if all even
    all_even = all(T[a][b][c] % 2 == 0 for a,b,c in product(range(16),repeat=3))
    print(f"T_B all even: {all_even}")
    if all_even:
        T_B_half = [[[T[a][b][c]//2 for c in range(16)] for b in range(16)] for a in range(16)]
        f1h = flatten_mode1(T_B_half)
        print(f"T_B/2 mod 2 mode-1 rank: {rank_mod_p(f1h, 2)}")

# ---- sparsity of T_B
print("\n--- T_B sparsity ---")
nonzero_B = sum(1 for a,b,c in product(range(16),repeat=3) if T_B_int[a][b][c] != 0)
print(f"T_B nonzero entries: {nonzero_B} / 4096")
nonzero_A = sum(1 for a,b,c in product(range(16),repeat=3) if T_A_int[a][b][c] != 0)
print(f"T_A nonzero entries: {nonzero_A} / 4096")

# ---- (c) Does T_B decompose as direct sum of smaller MM tensors?
print("\n--- (c) Structure of T_B ---")
# Check if T_B is block-diagonal in any mode (after suitable basis)
# First: look at the support pattern
# Mode-1 support: which a indices have nonzero entries
sup1 = set()
sup2 = set()
sup3 = set()
for a,b,c in product(range(16),repeat=3):
    if T_B_int[a][b][c] != 0:
        sup1.add(a); sup2.add(b); sup3.add(c)
print(f"T_B mode-1 support size: {len(sup1)}")
print(f"T_B mode-2 support size: {len(sup2)}")
print(f"T_B mode-3 support size: {len(sup3)}")

# Check if T_B mod 2 is zero
TB_mod2_nonzero = sum(1 for a,b,c in product(range(16),repeat=3) if T_B_int[a][b][c] % 2 != 0)
print(f"T_B odd entries (nonzero mod 2): {TB_mod2_nonzero}")

# ---- Save T_A and T_B for further analysis
out = {
    "T_A": T_A_int,
    "T_B": T_B_int,
    "A_indices": A,
    "B_indices": B,
    "single_traces": [str(t) for t in single_traces],
    "masses": [str(m) for m in masses],
}
(BASE / "work/whypeel_TA_TB.json").write_text(json.dumps(out))
print(f"\nSaved T_A, T_B to work/whypeel_TA_TB.json")

# ---- (d) Can T_B be decomposed into 16 rank-1 integer terms?
print("\n--- (d) Rank lower bounds for T_B ---")
# Flattening rank gives lower bound on tensor rank
# If mode-k flattening rank is r_k, then tensor rank >= max(r1, r2, r3)
# Also: tensor rank >= (rank of any flattening)
# For a 16x16x16 tensor, rank >= ceil(max_flattening_rank) but also
# rank >= (sum of entries related bounds...)

# A better bound: for each mode, the flattening rank r_k means we need at least r_k terms.
# But also: consider the "slice rank" or other bounds.

# Let's compute the rank of T_B over GF(2) as a tensor (mod-2 tensor rank lower bound)
# Mod-2 flattening ranks give lower bounds on mod-2 tensor rank.
print("Mod-2 flattening ranks give lower bounds on GF(2) tensor rank of T_B mod 2.")

# Check: is T_B perhaps equal to a known smaller MM tensor in disguise?
# <2,2,2> has rank 7, and its tensor is 4x4x4. 
# <4,4,4> restricted to a 4-dimensional subspace in each mode could give <2,2,2>.
# Let's check if T_B has any obvious block structure.

# Look at T_B as three 16x16 matrices (slices along mode 3)
print("\nT_B mode-3 slices (16 matrices of size 16x16), nonzero patterns:")
for c in range(16):
    nnz = sum(1 for a in range(16) for b in range(16) if T_B_int[a][b][c] != 0)
    if nnz:
        print(f"  slice c={c:2d} (h,g={divmod(c,4)}): {nnz} nonzeros")

print("\nDone with Peel 1 + Peel 2 initial analysis.")
