#!/usr/bin/env python3
"""
Zero-shared-code independent verification of weft-loom#63 Z1A-G08 correction.

Claim under test (README Section 5, AUDIT_LOG row Z1A-G08):
  On G = J_d - I_d (zeros on diagonal, ones elsewhere), for d >= 3,
  evaluating distortion on octagonal queries e_i and e_i +/- e_j (k=2 sparse):
    Per-row subsets at rank 2 <= r < d:  best distortion = d - r      (NOT d - r + 1)
    Shared subsets  at rank 2 <= r < d:  best distortion = d - r + 1
    Rank r = 1 (both classes):            d - 1

TASK_SPEC Part 5 originally claimed d - r + 1 for per-row (C_coord).
The PR corrects this to d - r. This script independently verifies the correction.

Zero shared code with src/verify_z1a_zonotope.py. Pure Fraction + int stdlib.
"""

from fractions import Fraction
from itertools import product, combinations


def build_J_minus_I(d):
    return [[Fraction(1) if i != j else Fraction(0) for j in range(d)] for i in range(d)]


def width(G, u):
    """h_G(u) = sum_j |sum_i G[i][j] * u[i]|."""
    d = len(G)
    m = len(G[0])
    total = Fraction(0)
    for j in range(m):
        s = Fraction(0)
        for i in range(d):
            s += G[i][j] * u[i]
        total += abs(s)
    return total


def code_width(H, rho, u):
    return width(H, u) + sum(rho[i] * abs(u[i]) for i in range(len(u)))


def octagonal_directions(d):
    """All e_i and e_i +/- e_j for i != j. These are the k=2 sparse queries."""
    dirs = []
    for i in range(d):
        u = [Fraction(0)] * d
        u[i] = Fraction(1)
        dirs.append(u)
    for i in range(d):
        for j in range(d):
            if i == j:
                continue
            for sign in (1, -1):
                u = [Fraction(0)] * d
                u[i] = Fraction(1)
                u[j] = Fraction(sign)
                dirs.append(u)
    return dirs


def distortion_on_directions(G, H, rho, directions):
    """Max ratio (code_width / h_G) over given directions where h_G > 0."""
    best = Fraction(0)
    for u in directions:
        hg = width(G, u)
        if hg == 0:
            cw = code_width(H, rho, u)
            if cw > 0:
                return None  # infinite
            continue
        ratio = code_width(H, rho, u) / hg
        if ratio > best:
            best = ratio
    return best


def per_row_code_JI(d, r):
    """
    README construction: row i <= r keeps columns 0..r except i;
    rows i > r keep columns 0..r-1. Dropped entries go to rho_i.
    """
    G = build_J_minus_I(d)
    H = [[Fraction(0) for _ in range(d)] for _ in range(d)]
    rho = [Fraction(0) for _ in range(d)]
    for i in range(d):
        if i <= r:
            keep = [j for j in range(r + 1) if j != i]
        else:
            keep = list(range(r))
        for j in keep:
            H[i][j] = G[i][j]
        rho[i] = sum(abs(G[i][j]) for j in range(d) if j not in keep)
    return G, H, rho


def shared_subset_code_JI(d, cols):
    G = build_J_minus_I(d)
    H = [[Fraction(0) for _ in range(d)] for _ in range(d)]
    rho = [Fraction(0) for _ in range(d)]
    colset = set(cols)
    for i in range(d):
        for j in colset:
            H[i][j] = G[i][j]
        rho[i] = sum(abs(G[i][j]) for j in range(d) if j not in colset)
    return G, H, rho


def main():
    print("Z1A-G08 independent cross-check: J_d - I_d octagonal (k=2) distortion")
    print("=" * 64)

    test_pairs = [(3, 2), (4, 2), (4, 3), (5, 2), (5, 3)]
    all_ok = True

    for d, r in test_pairs:
        print(f"\n--- d={d}, r={r} ---")
        dirs = octagonal_directions(d)
        print(f"  {len(dirs)} octagonal directions (e_i, e_i +/- e_j)")

        # === Per-row construction ===
        G, H, rho = per_row_code_JI(d, r)
        dist_pr = distortion_on_directions(G, H, rho, dirs)
        expected_pr = Fraction(d - r)
        false_bound = Fraction(d - r + 1)
        print(f"  Per-row construction: distortion = {dist_pr} (float {float(dist_pr):.6f})")
        print(f"    expected d - r     = {expected_pr}")
        print(f"    TASK_SPEC claim    = d - r + 1 = {false_bound} (allegedly false)")
        if dist_pr is None:
            print("    FAIL: infinite distortion"); all_ok = False
        elif dist_pr != expected_pr:
            print(f"    FAIL: got {dist_pr}, expected {expected_pr}"); all_ok = False
        elif dist_pr >= false_bound:
            print(f"    FAIL: {dist_pr} >= {false_bound}, correction not confirmed"); all_ok = False
        else:
            print(f"    OK: {dist_pr} = d - r < d - r + 1. Correction confirmed.")

        # === Per-row exhaustive (d <= 4) ===
        if d <= 4:
            row_nz = [[j for j in range(d) if j != i] for i in range(d)]
            opts_per_row = []
            for i in range(d):
                opts = []
                nz = row_nz[i]
                for sz in range(0, min(r, len(nz)) + 1):
                    for c in combinations(nz, sz):
                        opts.append(set(c))
                opts_per_row.append(opts)
            best_ex = None
            count = 0
            for choice in product(*opts_per_row):
                count += 1
                Hx = [[Fraction(0) for _ in range(d)] for _ in range(d)]
                rx = [Fraction(0) for _ in range(d)]
                for i in range(d):
                    for j in choice[i]:
                        Hx[i][j] = G[i][j]
                    rx[i] = sum(abs(G[i][j]) for j in range(d) if j not in choice[i])
                dx = distortion_on_directions(G, Hx, rx, dirs)
                if dx is not None and (best_ex is None or dx < best_ex):
                    best_ex = dx
            print(f"  Per-row exhaustive ({count} codes): best = {best_ex}")
            if best_ex != expected_pr:
                print(f"    FAIL: exhaustive {best_ex} != d-r {expected_pr}"); all_ok = False
            else:
                print(f"    OK: exhaustive confirms d - r = {expected_pr} is optimal")

        # === Shared subset exhaustive ===
        best_sh = None
        best_cols = None
        n_subs = 0
        for cols in combinations(range(d), r):
            n_subs += 1
            Gs, Hs, rs = shared_subset_code_JI(d, cols)
            ds = distortion_on_directions(Gs, Hs, rs, dirs)
            if ds is not None and (best_sh is None or ds < best_sh):
                best_sh = ds
                best_cols = cols
        expected_sh = Fraction(d - r + 1)
        print(f"  Shared exhaustive ({n_subs} subsets): best = {best_sh} at {best_cols}")
        print(f"    expected d - r + 1 = {expected_sh}")
        if best_sh != expected_sh:
            print(f"    FAIL: {best_sh} != {expected_sh}"); all_ok = False
        else:
            print(f"    OK: shared lower bound d - r + 1 = {expected_sh} confirmed")

    # === Rank r=1 cases ===
    print("\n--- Rank r=1 spot checks ---")
    for d in (3, 4, 5):
        dirs = octagonal_directions(d)
        # Per-row r=1: each row keeps at most 1 column
        G = build_J_minus_I(d)
        best_pr1 = None
        row_nz = [[j for j in range(d) if j != i] for i in range(d)]
        opts_per_row = []
        for i in range(d):
            opts = [set()] + [{j} for j in row_nz[i]]
            opts_per_row.append(opts)
        for choice in product(*opts_per_row):
            Hx = [[Fraction(0) for _ in range(d)] for _ in range(d)]
            rx = [Fraction(0) for _ in range(d)]
            for i in range(d):
                for j in choice[i]:
                    Hx[i][j] = G[i][j]
                rx[i] = sum(abs(G[i][j]) for j in range(d) if j not in choice[i])
            dx = distortion_on_directions(G, Hx, rx, dirs)
            if dx is not None and (best_pr1 is None or dx < best_pr1):
                best_pr1 = dx
        # Shared r=1
        best_sh1 = None
        for c in range(d):
            Gs, Hs, rs = shared_subset_code_JI(d, [c])
            ds = distortion_on_directions(Gs, Hs, rs, dirs)
            if ds is not None and (best_sh1 is None or ds < best_sh1):
                best_sh1 = ds
        exp1 = Fraction(d - 1)
        ok_pr = (best_pr1 == exp1)
        ok_sh = (best_sh1 == exp1)
        print(f"  d={d}, r=1: per-row best={best_pr1} (exp {exp1}) {'OK' if ok_pr else 'FAIL'}, "
              f"shared best={best_sh1} (exp {exp1}) {'OK' if ok_sh else 'FAIL'}")
        if not ok_pr or not ok_sh:
            all_ok = False

    print("\n" + "=" * 64)
    if all_ok:
        print("ALL CHECKS PASSED")
        print("Z1A-G08 confirmed: per-row = d-r (TASK_SPEC's d-r+1 is false), shared = d-r+1, r=1: d-1")
    else:
        print("SOME CHECKS FAILED")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
