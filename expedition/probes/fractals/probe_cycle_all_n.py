#!/usr/bin/env python3
"""Test ALL cycle-graph Type-I matrices C_n for n=3..8 with |det(2I_n + C_n)| = 4n:
Do they yield an EXPLICIT ALL-n FAMILY folding F_n -> D_n continuously, bar-preserving,
overlap-free, with strictly monotone density?!
"""
from fractions import Fraction
import itertools
import math
import numpy as np
from probe_dn_census import exact_det_and_check_Dn, check_curve_overlap_fast


def analyze_cycle_family(n):
    print(f"\n=== Cycle-Graph Type-I Family: n = {n} (target |det| = {4*n}) ===")
    # A cycle-graph matrix C has nonzero entries at (i, (i-1)%n) and (i, (i+1)%n), each +-1.
    # For n=3..7, 2^(2n) <= 16384; for n=8, 65536 (fast in vectorized numpy or loop!).
    # Wait: up to diagonal sign flips D C D (D = diag(+-1)), we can fix n-1 signs on edges (0,1),(1,2),...,(n-2,n-1)
    # Wait: D C D multiplies C_{i,j} by d_i d_j! That preserves det(2I+C), overlap, AND symmetric part spectrum!
    # So we can gauge-fix C_{0,1} = C_{1,2} = ... = C_{n-2, n-1} = -1 WITHOUT LOSS OF GENERALITY!
    # That shrinks the search space from 2^(2n) to 2^(n+1)!! Even for n=12 that's only 8192!!
    valid_Dn = []
    of_valid = []
    for mask in range(1 << (n + 1)):
        C = [[0] * n for _ in range(n)]
        # Upper cycle edges (i -> (i+1)%n): fix i=0..n-2 to -1; bit 0 is C[n-1][0]
        for i in range(n - 1):
            C[i][i + 1] = -1
        C[n - 1][0] = 1 if (mask & 1) else -1
        # Lower cycle edges (i -> (i-1)%n): bits 1..n
        for i in range(n):
            C[i][(i - 1) % n] = 1 if ((mask >> (i + 1)) & 1) else -1
        M = np.array(C, dtype=float)
        L = 2.0 * np.eye(n) + M
        d = abs(np.linalg.det(L))
        if abs(d - 4 * n) > 0.1:
            continue
        ok, det_int, msg = exact_det_and_check_Dn(C)
        if not ok:
            continue
        me_S = float(np.linalg.eigvalsh(2.0 * np.eye(n) + 0.5 * (M + M.T))[0])  # min_eig(2I + S)
        valid_Dn.append((me_S, det_int, C))
        if n <= 6:
            of, min_sv, mono, md2 = check_curve_overlap_fast(C, n_grid=21)
            if of:
                of_valid.append((min_sv, me_S, mono, md2, det_int, C))
    print(f"Gauge-fixed search (2^{n+1}={1<<(n+1)}): valid D_{n} endpoints = {len(valid_Dn)}")
    if valid_Dn:
        valid_Dn.sort(key=lambda x: x[0], reverse=True)
        print(f"  Best min_eig(2I + (C+C^T)/2) = {valid_Dn[0][0]:.6f}")
        print(f"  Best valid C (by sym-part): {valid_Dn[0][2]}")
        # Also print signature (how many symmetric -1, symmetric +1, skew edges)
        C0 = valid_Dn[0][2]
        sym_neg = sym_pos = skew = 0
        for i in range(n):
            j = (i + 1) % n
            a, b = C0[i][j], C0[j][i]
            if a == b == -1: sym_neg += 1
            elif a == b == 1: sym_pos += 1
            else: skew += 1
        print(f"  Edge types on best C: sym(-1)={sym_neg}, sym(+1)={sym_pos}, skew={skew}")
    if n <= 6:
        print(f"  OVERLAP-FREE along L(s)=(2+a)I+tC: {len(of_valid)}")
        if of_valid:
            of_valid.sort(key=lambda x: (x[2], x[1], x[0]), reverse=True)
            best = of_valid[0]
            print(f"  BEST OVERLAP-FREE: min_sv={best[0]:.4f}, min_eig(2I+S)={best[1]:.4f}, mono={best[2]}, min_d2={best[3]:.4f}, det={best[4]}")
            print(f"    C = {best[5]}")
            # Print characteristic polynomial of C (exact eigenvalues / det(dI + tC))!
            M = np.array(best[5], dtype=float)
            # Compute det(x I + C) via polynomial interpolation at x = 0..n
            print(f"    C^2 nonzero entries: {int(np.sum(np.array(best[5]) @ np.array(best[5]) != 0))}")


if __name__ == "__main__":
    for n in (3, 4, 5, 6, 7, 8):
        analyze_cycle_family(n)
