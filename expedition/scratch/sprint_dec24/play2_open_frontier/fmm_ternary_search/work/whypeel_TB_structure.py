#!/usr/bin/env python3
"""
Peel 2b: Deep structural analysis of T_B.
- Find the 8-dimensional mode subspaces
- Express T_B as an 8x8x8 tensor
- Check if it's a known tensor (direct sum of MM tensors, etc.)
- Mod-2 analysis
- Search for low-rank decompositions
"""
import json
from fractions import Fraction as F
from itertools import product
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search")
data = json.loads((BASE / "work/whypeel_TA_TB.json").read_text())
T_A = data["T_A"]  # 16x16x16 integers
T_B = data["T_B"]
A_idx = data["A_indices"]
B_idx = data["B_indices"]

# ---------- Find mode-1 subspace: column space of mode-1 flattening ----------
def flatten_mode1(T):
    return [[T[a][b][c] for b in range(16) for c in range(16)] for a in range(16)]
def flatten_mode2(T):
    return [[T[a][b][c] for a in range(16) for c in range(16)] for b in range(16)]
def flatten_mode3(T):
    return [[T[a][b][c] for a in range(16) for b in range(16)] for c in range(16)]

def row_space_basis(M):
    """Return a basis for the row space of M (list of rows), as integer vectors."""
    # Gaussian elimination over Q
    M = [[F(x) for x in row] for row in M]
    rows, cols = len(M), len(M[0])
    basis = []
    for col in range(cols):
        pivot = None
        for r in range(len(basis), rows):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        M[len(basis)], M[pivot] = M[pivot], M[len(basis)]
        pv = M[len(basis)][col]
        M[len(basis)] = [x / pv for x in M[len(basis)]]
        for r in range(rows):
            if r != len(basis) and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [a - factor * b for a, b in zip(M[r], M[len(basis)])]
        basis.append(M[len(basis)])
        if len(basis) == rows:
            break
    # basis now has the RREF rows; extract nonzero ones
    result = []
    for row in M:
        if any(x != 0 for x in row):
            # scale to integers
            from math import lcm
            den = lcm(*(x.denominator for x in row))
            int_row = [int(x * den) for x in row]
            from math import gcd
            g = gcd(*int_row)
            if g > 1:
                int_row = [x // g for x in int_row]
            result.append(int_row)
    return result

print("=== Mode subspace dimensions ===")
f1 = flatten_mode1(T_B)
f2 = flatten_mode2(T_B)
f3 = flatten_mode3(T_B)

# The mode-1 subspace is the column space of f1 (16x256), i.e., span of columns
# Equivalently, row space of f1^T. Let's compute column space.
def column_space_basis(M):
    """Column space of M (rows x cols). Returns basis as list of column vectors."""
    return row_space_basis([[M[r][c] for r in range(len(M))] for c in range(len(M[0]))])

# Actually, the mode-1 fibers are: for each (b,c), the vector T_B[:,b,c] in mode-1.
# The span of these vectors is the column space of the mode-1 flattening.
# Mode-1 flattening is 16 x 256. Its column space has dimension = rank = 8.

# Let's find the mode-1 subspace by looking at slices
# T_B[:, b, c] for all b,c -- these are 16-vectors. Their span is 8-dimensional.
mode1_vecs = []
for b in range(16):
    for c in range(16):
        v = [T_B[a][b][c] for a in range(16)]
        if any(v):
            mode1_vecs.append(v)

# Find basis of span
def vec_span_basis(vecs):
    """Basis for span of a list of integer vectors."""
    if not vecs:
        return []
    n = len(vecs[0])
    # Build matrix and do elimination
    M = [[F(x) for x in v] for v in vecs]
    basis = []
    for col in range(n):
        pivot = None
        for r in range(len(basis), len(M)):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        M[len(basis)], M[pivot] = M[pivot], M[len(basis)]
        pv = M[len(basis)][col]
        M[len(basis)] = [x / pv for x in M[len(basis)]]
        for r in range(len(M)):
            if r != len(basis) and M[r][col] != 0:
                factor = M[r][col]
                M[r] = [a - factor * b for a, b in zip(M[r], M[len(basis)])]
        basis.append(M[len(basis)])
    result = []
    for row in M:
        if any(x != 0 for x in row):
            from math import lcm, gcd
            den = lcm(*(x.denominator for x in row))
            int_row = [int(x * den) for x in row]
            g = gcd(*int_row) if any(int_row) else 1
            if g > 1:
                int_row = [x // g for x in int_row]
            result.append(int_row)
    return result

basis1 = vec_span_basis(mode1_vecs)
print(f"Mode-1 subspace dimension: {len(basis1)}")
for i, v in enumerate(basis1):
    print(f"  basis1[{i}]: {v}")

mode2_vecs = []
for a in range(16):
    for c in range(16):
        v = [T_B[a][b][c] for b in range(16)]
        if any(v):
            mode2_vecs.append(v)
basis2 = vec_span_basis(mode2_vecs)
print(f"Mode-2 subspace dimension: {len(basis2)}")

mode3_vecs = []
for a in range(16):
    for b in range(16):
        v = [T_B[a][b][c] for c in range(16)]
        if any(v):
            mode3_vecs.append(v)
basis3 = vec_span_basis(mode3_vecs)
print(f"Mode-3 subspace dimension: {len(basis3)}")

# ---------- Express T_B in the 8x8x8 subspace ----------
# We need to find coordinates. Let P1 be 16x8 matrix whose columns are basis1.
# Then T_B[a][b][c] = sum_{i,j,k} P1[a][i] * P2[b][j] * P3[c][k] * T_core[i][j][k]
# We can solve for T_core by contracting with dual bases.

# Simpler: find the projection. Since basis vectors may not be orthonormal,
# we find the coefficient tensor by solving linear systems.

# Let's build the 16x8 matrices
P1 = [[basis1[j][i] for j in range(8)] for i in range(16)]  # 16x8
P2 = [[basis2[j][i] for j in range(8)] for i in range(16)]
P3 = [[basis3[j][i] for j in range(8)] for i in range(16)]

# Find left inverses (8x16 matrices Q such that Q @ P = I_8)
def left_inverse(P):
    """Find Q (8x16) such that Q @ P = I, where P is 16x8 of full column rank."""
    n, k = len(P), len(P[0])  # 16, 8
    # Solve P^T @ Q^T = I, i.e., for each column of Q^T (row of Q),
    # solve P^T x = e_i
    # P^T is 8x16. We need x (16-vector) with P^T x = e_i.
    # This is underdetermined; find any solution.
    Pt = [[F(P[r][c]) for r in range(n)] for c in range(k)]  # 8x16
    Q = []
    for i in range(k):
        # Solve Pt @ x = e_i
        # Augment and solve
        M = [row[:] + [F(1) if j == i else F(0)] for j, row in enumerate(Pt)]
        # M is 8 x 17
        nrows, ncols = len(M), len(M[0])
        rank = 0
        pivot_cols = []
        for col in range(ncols - 1):
            pivot = None
            for r in range(rank, nrows):
                if M[r][col] != 0:
                    pivot = r
                    break
            if pivot is None:
                continue
            M[rank], M[pivot] = M[pivot], M[rank]
            pv = M[rank][col]
            M[rank] = [x / pv for x in M[rank]]
            for r in range(nrows):
                if r != rank and M[r][col] != 0:
                    factor = M[r][col]
                    M[r] = [a - factor * b for a, b in zip(M[r], M[rank])]
            pivot_cols.append(col)
            rank += 1
            if rank == nrows:
                break
        # Extract solution: set free variables to 0
        x = [F(0)] * (ncols - 1)
        for r in range(rank):
            x[pivot_cols[r]] = M[r][ncols - 1]
        Q.append(x)
    return Q  # 8x16

Q1 = left_inverse(P1)
Q2 = left_inverse(P2)
Q3 = left_inverse(P3)

# Verify Q @ P = I
for name, Q, P in [("Q1@P1", Q1, P1), ("Q2@P2", Q2, P2), ("Q3@P3", Q3, P3)]:
    ok = True
    for i in range(8):
        for j in range(8):
            val = sum(Q[i][k] * P[k][j] for k in range(16))
            expect = F(1) if i == j else F(0)
            if val != expect:
                ok = False
    print(f"{name} == I: {ok}")

# Now compute T_core[i][j][k] = sum_{a,b,c} Q1[i][a] * Q2[j][b] * Q3[k][c] * T_B[a][b][c]
print("\n=== T_core (8x8x8) ===")
T_core = [[[F(0) for _ in range(8)] for _ in range(8)] for _ in range(8)]
for i, j, k in product(range(8), repeat=3):
    s = F(0)
    for a, b, c in product(range(16), repeat=3):
        if T_B[a][b][c] != 0:
            s += Q1[i][a] * Q2[j][b] * Q3[k][c] * T_B[a][b][c]
    T_core[i][j][k] = s

# Check if T_core is integral
core_int = all(T_core[i][j][k].denominator == 1 for i,j,k in product(range(8),repeat=3))
print(f"T_core all integer: {core_int}")

if core_int:
    T_core_int = [[[int(T_core[i][j][k]) for k in range(8)] for j in range(8)] for i in range(8)]
    from collections import Counter
    cnt = Counter()
    for i,j,k in product(range(8),repeat=3):
        cnt[T_core_int[i][j][k]] += 1
    print(f"T_core entry distribution: {dict(sorted(cnt.items()))}")
    nnz = sum(1 for i,j,k in product(range(8),repeat=3) if T_core_int[i][j][k] != 0)
    print(f"T_core nonzeros: {nnz} / 512")
    
    # Print T_core slices
    print("\nT_core mode-3 slices (8 matrices of 8x8):")
    for k in range(8):
        print(f"  k={k}:")
        for i in range(8):
            row = [T_core_int[i][j][k] for j in range(8)]
            print(f"    {row}")

    # Verify reconstruction: P1 @ T_core @ P2 @ P3 == T_B
    print("\nVerifying reconstruction...")
    ok = True
    for a, b, c in product(range(16), repeat=3):
        val = F(0)
        for i, j, k in product(range(8), repeat=3):
            val += P1[a][i] * P2[b][j] * P3[c][k] * T_core[i][j][k]
        if val != T_B[a][b][c]:
            ok = False
            print(f"  Mismatch at {(a,b,c)}: got {val}, expect {T_B[a][b][c]}")
            break
    print(f"Reconstruction OK: {ok}")

    # Save T_core
    out = {
        "T_core": T_core_int,
        "P1": P1, "P2": P2, "P3": P3,
        "Q1": [[str(x) for x in row] for row in Q1],
        "Q2": [[str(x) for x in row] for row in Q2],
        "Q3": [[str(x) for x in row] for row in Q3],
        "basis1": basis1, "basis2": basis2, "basis3": basis3,
    }
    (BASE / "work/whypeel_TB_core.json").write_text(json.dumps(out))
    print("Saved to work/whypeel_TB_core.json")

# ---------- Mod-2 analysis of T_B ----------
print("\n=== Mod-2 analysis of T_B ===")
T_B_mod2 = [[[T_B[a][b][c] % 2 for c in range(16)] for b in range(16)] for a in range(16)]
nnz_mod2 = sum(1 for a,b,c in product(range(16),repeat=3) if T_B_mod2[a][b][c] != 0)
print(f"T_B mod 2 nonzeros: {nnz_mod2} / 4096")

# Mod-2 flattening ranks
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

f1m2 = flatten_mode1(T_B_mod2)
f2m2 = flatten_mode2(T_B_mod2)
f3m2 = flatten_mode3(T_B_mod2)
print(f"T_B mod 2: mode-1 rank={rank_mod_p(f1m2,2)}, mode-2 rank={rank_mod_p(f2m2,2)}, mode-3 rank={rank_mod_p(f3m2,2)}")

# ---------- Check if T_B is related to known tensors ----------
print("\n=== Is T_B a known tensor? ===")
# Check if T_core (8x8x8) is perhaps 2*<2,2,2> or <2,2,2> direct sum something
# <2,2,2> MM tensor is 4x4x4 with rank 7.
# An 8x8x8 tensor could be <2,2,2> ⊕ <2,2,2> (two copies on disjoint 4-dim subspaces)
# or could be <4,4,4> restricted, etc.

# Let's check the flattening ranks of T_core
if core_int:
    def flatten_core_m1(T):
        return [[T[i][j][k] for j in range(8) for k in range(8)] for i in range(8)]
    def flatten_core_m2(T):
        return [[T[i][j][k] for i in range(8) for k in range(8)] for j in range(8)]
    def flatten_core_m3(T):
        return [[T[i][j][k] for i in range(8) for j in range(8)] for k in range(8)]
    
    fc1 = flatten_core_m1(T_core_int)
    fc2 = flatten_core_m2(T_core_int)
    fc3 = flatten_core_m3(T_core_int)
    print(f"T_core: mode-1 rank={rank_exact([[F(x) for x in row] for row in fc1])}, "
          f"mode-2 rank={rank_exact([[F(x) for x in row] for row in fc2])}, "
          f"mode-3 rank={rank_exact([[F(x) for x in row] for row in fc3])}")
    print(f"T_core mod 2: mode-1 rank={rank_mod_p(fc1,2)}, "
          f"mode-2 rank={rank_mod_p(fc2,2)}, mode-3 rank={rank_mod_p(fc3,2)}")

def rank_exact(M):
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

print("\nDone with Peel 2b.")
