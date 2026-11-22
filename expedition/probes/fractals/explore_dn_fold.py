#!/usr/bin/env python3
"""Exploratory exact probe: can the n-dimensional bridged cross-polytope F_n
fold via an m=1 rigid-motif curve L_i(s) = 2 e_i + b_i(s) (|b_i|^2 = 2)
to the D_n checkerboard sphere packing (covolume 4n, kissing number 2n(n-1))?
"""
from fractions import Fraction
import itertools
import numpy as np


def roots_Dn(n, forbid_diag_neg1=True):
    """Integer vectors b in Z^n with |b|^2 = 2."""
    res = []
    for j in range(n):
        for k in range(j + 1, n):
            for sj in (-1, 1):
                for sk in (-1, 1):
                    v = [0] * n
                    v[j] = sj
                    v[k] = sk
                    res.append(tuple(v))
    return res


def check_Dn_endpoint(L_int):
    """Exact check whether integer matrix L (rows L_i) is an index-2n sublattice of D_n
    whose cosets of P_n = {+-e_i} partition D_n + e_1 (i.e., exact D_n sphere packing)."""
    n = len(L_int)
    # 1. Check every row in D_n (even sum) and |L_i - 2 e_i|^2 == 2
    for i in range(n):
        row = L_int[i]
        if sum(row) % 2 != 0:
            return False, "odd_row_sum"
        b = [row[j] - (2 if j == i else 0) for j in range(n)]
        if sum(x * x for x in b) != 2:
            return False, "bar_length_fail"
    # 2. Exact determinant via Fraction Gaussian elimination
    M = [[Fraction(x) for x in row] for row in L_int]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            return False, "singular"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                fac = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= fac * M[col][c]
    det_abs = abs(int(det))
    if det_abs != 4 * n:
        return False, f"det={det_abs}!=4n={4*n}"
    # 3. Check no nonzero motif difference p - q lies in Lambda = Z^n L
    # Motif differences are +-2 e_i and +-e_i +- e_j (i != j).
    # Compute L^{-1} exactly!
    A = [[Fraction(L_int[r][c]) for c in range(n)] + [Fraction(1 if r == c else 0) for c in range(n)]
         for r in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if A[r][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x / pv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[col][c] for c in range(2 * n)]
    Linv = [row[n:] for row in A]

    def in_lattice(v):
        # Check if v * L^{-1} is in Z^n
        for c in range(n):
            val = sum(v[r] * Linv[r][c] for r in range(n))
            if val.denominator != 1:
                return False
        return True

    # Check +-2 e_i
    for i in range(n):
        v = [2 if k == i else 0 for k in range(n)]
        if in_lattice(v):
            return False, f"collision_2e_{i}"
    # Check e_i +- e_j
    for i in range(n):
        for j in range(i + 1, n):
            for s in (-1, 1):
                v = [0] * n
                v[i] = 1
                v[j] = s
                if in_lattice(v):
                    return False, f"collision_e{i}_{s}e{j}"
    return True, f"EXACT_Dn_PACKING(det={det_abs})"


def test_structured_C(n):
    """Test natural generalizations of the n=3 matrix C = [[0,-1,-1],[1,0,-1],[1,-1,0]]."""
    print(f"\n=== Dimension n = {n} (target |det| = {4*n}) ===")
    # Candidate 1: cyclic / banded / tridiagonal / skew-perturbed matrices where each row has 2 nonzero +-1 off-diag
    # First: for n = 4, exhaustively search ALL C with C_ii = 0 and |C_i|^2 = 2?
    # For n = 4, each row has C(3,2)*4 = 12 choices -> 12^4 = 20,736 matrices! Instant in Python/NumPy!
    if n <= 4:
        row_choices = []
        for i in range(n):
            rc = []
            others = [j for j in range(n) if j != i]
            for j, k in itertools.combinations(others, 2):
                for sj in (-1, 1):
                    for sk in (-1, 1):
                        row = [0] * n
                        row[j] = sj
                        row[k] = sk
                        rc.append(tuple(row))
            row_choices.append(rc)
        print(f"Exhaustive Type-I (C_ii=0, |C_i|^2=2) search space: {len(row_choices[0])}^{n} = {len(row_choices[0])**n}")
        det_hist = {}
        valid_Dn = []
        for rows in itertools.product(*row_choices):
            L = [[(2 if j == i else 0) + rows[i][j] for j in range(n)] for i in range(n)]
            d = int(round(abs(np.linalg.det(np.array(L, dtype=float)))))
            det_hist[d] = det_hist.get(d, 0) + 1
            if d == 4 * n:
                ok, msg = check_Dn_endpoint(L)
                if ok:
                    valid_Dn.append((rows, L))
        print(f"Determinant histogram (sorted): {sorted(det_hist.items())[:15]}")
        print(f"Valid EXACT D_{n} endpoints (Type-I C_ii=0): {len(valid_Dn)}")
        if valid_Dn:
            # Test how many also have strictly positive symmetric part or non-overlapping curve!
            print("Sample valid C and L = 2I + C:")
            for C, L in valid_Dn[:5]:
                M = np.array(C, dtype=float)
                sym_eigs = np.linalg.eigvalsh((M + M.T) / 2)
                print(f"  C={C}, det(2I+C)={int(round(np.linalg.det(2*np.eye(n)+M)))}, min_eig((C+C^T)/2)={sym_eigs[0]:.4f}")

        # Also check ALL roots b_i in Phi(D_n) INCLUDING b_ii = +1 (Type III, 2(n-1) extra choices per row)!
        # Wait: b_ii = -1 gives L_i = e_i +- e_j which ALWAYS collides with motif diff e_i - (-+ e_j).
        # Let's check Type I + Type III for n=3 and n=4 (or sampled/full)!
        if n == 4:
            # Check min |det| with positive-def (L+L^T)/2 along curve s in [0,1]
            best_sym = max(valid_Dn, key=lambda x: np.linalg.eigvalsh((np.array(x[0]) + np.array(x[0]).T) / 2)[0]) if valid_Dn else None
            if best_sym:
                C = np.array(best_sym[0])
                print(f"Best min_eig((C+C^T)/2) among valid D_4 Type-I endpoints: {np.linalg.eigvalsh((C+C.T)/2)[0]:.4f}")
                print("Best C:\n", C)


if __name__ == "__main__":
    for n in (3, 4):
        test_structured_C(n)
