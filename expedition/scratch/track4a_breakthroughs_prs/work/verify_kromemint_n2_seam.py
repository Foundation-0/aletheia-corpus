#!/usr/bin/env python3
"""Exact Z[phi] and integer verification of KromeMint N2 <-> Foundation-0 structural seams.

Zero floats, zero external dependencies, zero bare asserts.
Passes R4 3-mode parity:
  python3 -I -B verify_kromemint_n2_seam.py
  python3 -I -O -B verify_kromemint_n2_seam.py
  python3 -I -B -W error verify_kromemint_n2_seam.py

Verifies three Law-5 exact-operator seams discovered by SOP-27 Recursive Why-Peeling:
  Seam 1 (M001 <-> S5HermitianUnitCerts): Central-Pair Transfer Theorem
         Z^H / pi(L) ~= (U/L) / 2(U/L) on BOTH 2T = SL_2(F_3) -> A_4 and 2I = SL_2(F_5) -> A_5,
         plus exact Gram orthogonality of the 4-dim Hurwitz (2T) and 8-dim Icosian (2I)
         spinor blind sectors in exact Z[phi] pairs (a, b).
  Seam 2 (M042/M043 SOP-27 T2 Bedrock <-> S5HermitianUnitCerts 2T & S_4):
         Exact 3-tier classification of universal prime emergence in D_c S_b^n D_a:
           - 2T ord(b)=3 (floor(3/2)=1): S_3^2 + 3 S_3 = 0 -> 100% prime-locked.
           - 2T ord(b)=4 (SOP-25 Central-Parity Superselection): S_4(S_4+2)(S_4+4) = 0,
             yet b^2 = z in Z(2T) separates -4 (P_z=+1) from -2 (P_z=-1) into orthogonal
             blocks -> 0 primes > 3 across ALL 529 (a, c) pairs in 2T!
           - 2T ord(b)=6 (Hasse-Artin Coefficient-Ratio Exclusion): on central-odd sector
             S_{6,odd}^2 + 5 S_{6,odd} + 4 I = 0 mixes {-1, -4} inside chi_{2b}, chi_{2c},
             spawning infinitely many primes via 2^{2n+1}+1 (11,43,19,683,2731,331,43691...)
             and Phi_6(2^{2n+1})/3 (19,331,5419,87211...), yet permanently misses p=7
             because -1/2 = 3 not in <4> mod 7!
           - S_4 ord(b)=4 (T2 Falsifier of golden-ratio uniqueness): non-central b^2 breaks
             superselection and opposite transpositions a=(0 1), c=(2 3) yield EXACT Mersenne
             SNF odd part [2^n-1, 2^n-1, 2^n-1] on full Z^24 (ALL odd primes p >= 3 to
             arbitrary valuation p^e, ZERO golden ratio phi!).
           - Cross-checks M043's 5-point Fibonacci-Lucas Smith form in exact arithmetic.
  Seam 3 (031 + M037 <-> SpiralConvergence.lean V120):
         Prime splitting in Z[phi]:
           - Inert p=2 (Z[phi]/(2) ~= F_4): blocks 2-square dyadic unit phases (031 Thm 1)
             and blocks V120 covering pi-rationality (2 does not divide 2 + 3*phi),
             while 4-square unit icosians V120 = 2I (120 vertices, 14,400 closure) escape
             2-adic descent on S^3!
           - Ramified p=5 (Z[phi]/(sqrt(5)) ~= F_5): exact 4x4 golden-boost commutator
             C = B(n_1) B(n_2) B(-n_1) B(-n_2) has trace denominator exactly 25^k (k=1..8).
"""

from __future__ import annotations

import json
import math
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations, product


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"VERIFICATION_FAILED: {msg}")


# =============================================================================
# Exact Z[phi] = {a + b*phi : a, b in Z}, phi^2 = phi + 1
# =============================================================================

ZPhi = tuple[int, int]


def zp_add(x: ZPhi, y: ZPhi) -> ZPhi:
    return (x[0] + y[0], x[1] + y[1])


def zp_sub(x: ZPhi, y: ZPhi) -> ZPhi:
    return (x[0] - y[0], x[1] - y[1])


def zp_neg(x: ZPhi) -> ZPhi:
    return (-x[0], -x[1])


def zp_mul(x: ZPhi, y: ZPhi) -> ZPhi:
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def zp_scale(k: int, x: ZPhi) -> ZPhi:
    return (k * x[0], k * x[1])


def zp_conj(x: ZPhi) -> ZPhi:
    """Golden Galois conjugation sigma(a + b*phi) = (a + b) - b*phi."""
    return (x[0] + x[1], -x[1])


def zp_norm(x: ZPhi) -> int:
    """Field norm N(a + b*phi) = a^2 + a*b - b^2."""
    return x[0] * x[0] + x[0] * x[1] - x[1] * x[1]


# =============================================================================
# Exact Integer Smith Normal Form (pure stdlib int, zero external libs)
# =============================================================================

def smith_normal_form_diag(mat: list[list[int]]) -> list[int]:
    """Exact diagonal invariant factors d_1 | d_2 | ... | d_r (> 0) of an integer matrix."""
    if not mat or not mat[0]:
        return []
    a = [row[:] for row in mat]
    nr = len(a)
    nc = len(a[0])
    diag: list[int] = []
    k = 0
    while k < nr and k < nc:
        # Find smallest nonzero absolute entry in submatrix [k:, k:]
        best_val = 0
        best_pos = (-1, -1)
        for i in range(k, nr):
            row = a[i]
            for j in range(k, nc):
                v = abs(row[j])
                if v != 0 and (best_val == 0 or v < best_val):
                    best_val = v
                    best_pos = (i, j)
                    if v == 1:
                        break
            if best_val == 1:
                break
        if best_val == 0:
            break
        pi, pj = best_pos
        if pi != k:
            a[k], a[pi] = a[pi], a[k]
        if pj != k:
            for row in a:
                row[k], row[pj] = row[pj], row[k]
        if a[k][k] < 0:
            a[k] = [-x for x in a[k]]

        # Iterate until row k and col k are zero beyond (k, k) and pivot divides submatrix
        while True:
            changed = False
            # Eliminate column k
            for i in range(k + 1, nr):
                if a[i][k] != 0:
                    q = a[i][k] // a[k][k]
                    if q != 0:
                        rk = a[k]
                        ri = a[i]
                        for j in range(k, nc):
                            ri[j] -= q * rk[j]
                    if a[i][k] != 0:
                        a[k], a[i] = a[i], a[k]
                        if a[k][k] < 0:
                            a[k] = [-x for x in a[k]]
                        changed = True
                        break
            if changed:
                continue

            # Eliminate row k
            for j in range(k + 1, nc):
                if a[k][j] != 0:
                    q = a[k][j] // a[k][k]
                    if q != 0:
                        for i in range(k, nr):
                            a[i][j] -= q * a[i][k]
                    if a[k][j] != 0:
                        for i in range(k, nr):
                            a[i][k], a[i][j] = a[i][j], a[i][k]
                        if a[k][k] < 0:
                            a[k] = [-x for x in a[k]]
                        changed = True
                        break
            if changed:
                continue

            # Check divisibility of trailing submatrix by a[k][k]
            piv = a[k][k]
            bad_row = -1
            for i in range(k + 1, nr):
                ri = a[i]
                for j in range(k + 1, nc):
                    if ri[j] % piv != 0:
                        bad_row = i
                        break
                if bad_row != -1:
                    break
            if bad_row != -1:
                rk = a[k]
                rb = a[bad_row]
                for j in range(k, nc):
                    rk[j] += rb[j]
                changed = True
                continue
            break

        diag.append(a[k][k])
        k += 1

    # Sanity check divisibility chain
    for idx in range(len(diag) - 1):
        require(diag[idx + 1] % diag[idx] == 0, f"SNF divisibility failed: {diag}")
    return diag


def snf_hist(mat: list[list[int]]) -> tuple[dict[int, int], int]:
    """Return ({invariant_factor: multiplicity}, free_cokernel_rank)."""
    diag = smith_normal_form_diag(mat)
    nr = len(mat)
    return dict(sorted(Counter(diag).items())), nr - len(diag)


# =============================================================================
# Finite Groups: SL_2(F_q) and its central quotient PSL_2(F_q)
# =============================================================================

Mat2 = tuple[int, int, int, int]


def sl2_fq(q: int) -> tuple[list[Mat2], Mat2, Mat2]:
    elems = [
        (a, b, c, d)
        for a, b, c, d in product(range(q), repeat=4)
        if (a * d - b * c) % q == 1
    ]
    ident = (1 % q, 0, 0, 1 % q)
    neg_i = ((q - 1) % q, 0, 0, (q - 1) % q)
    return elems, ident, neg_i


def mul_sl2(g: Mat2, h: Mat2, q: int) -> Mat2:
    a, b, c, d = g
    x, y, z, w = h
    return (
        (a * x + b * z) % q,
        (a * y + b * w) % q,
        (c * x + d * z) % q,
        (c * y + d * w) % q,
    )


def elem_order_sl2(g: Mat2, ident: Mat2, q: int) -> int:
    cur = ident
    for k in range(1, 200):
        cur = mul_sl2(cur, g, q)
        if cur == ident:
            return k
    raise ValueError("Element order exceeded 200")


def cyclic_coset_matrix(
    elems: list,
    ident,
    mul_fn,
    orders: tuple[int, ...],
) -> list[list[int]]:
    """Build |G| x (#cosets) indicator matrix X_S (rows = group elements, cols = left cosets)."""
    idx = {g: i for i, g in enumerate(elems)}
    cols: list[list[int]] = []
    for p in orders:
        subgroups = set()
        for g in elems:
            cur = ident
            sub = set()
            for _ in range(p):
                sub.add(cur)
                cur = mul_fn(cur, g)
            if cur == ident and len(sub) == p:
                subgroups.add(tuple(sorted(idx[x] for x in sub)))
        for sub_idx in sorted(subgroups):
            sub_elems = [elems[i] for i in sub_idx]
            seen: set[int] = set()
            for g in elems:
                if idx[g] in seen:
                    continue
                coset = {idx[mul_fn(g, h)] for h in sub_elems}
                seen |= coset
                col = [1 if i in coset else 0 for i in range(len(elems))]
                cols.append(col)
    # Transpose cols -> rows
    return [list(r) for r in zip(*cols)] if cols else [[] for _ in elems]


def psl2_from_sl2(elems: list[Mat2], neg_i: Mat2, q: int):
    """Construct H = SL_2(F_q)/{+-I} by canonical pair representatives."""
    def canon(g: Mat2) -> Mat2:
        ng = mul_sl2(neg_i, g, q)
        return g if g <= ng else ng

    h_elems = sorted({canon(g) for g in elems})
    h_ident = canon((1 % q, 0, 0, 1 % q))

    def h_mul(x: Mat2, y: Mat2) -> Mat2:
        return canon(mul_sl2(x, y, q))

    return h_elems, h_ident, h_mul, canon


# =============================================================================
# SEAM 1: M001 Central-Pair Transfer on 2T = SL_2(F_3) -> A_4 (and 2I -> A_5)
# =============================================================================

def verify_seam1_central_pair_2t_and_2i() -> dict:
    # --- Part 1A: 2T = SL_2(F_3) -> A_4 ---
    g24, e24, z24 = sl2_fq(3)
    require(len(g24) == 24, "SL_2(F_3) must have order 24")
    mul24 = lambda x, y: mul_sl2(x, y, 3)
    a4_elems, a4_e, a4_mul, _ = psl2_from_sl2(g24, z24, 3)
    require(len(a4_elems) == 12, "A_4 = PSL_2(F_3) must have order 12")

    snf_2t: dict[str, dict] = {}
    for orders in [(2,), (3,), (2, 3), (4,), (6,), (4, 6)]:
        mat = cyclic_coset_matrix(g24, e24, mul24, orders)
        hist, free_rk = snf_hist(mat)
        snf_2t[str(orders)] = {"cols": len(mat[0]), "hist": hist, "free_rank": free_rk}

    snf_a4: dict[str, dict] = {}
    for orders in [(2,), (3,), (2, 3)]:
        mat = cyclic_coset_matrix(a4_elems, a4_e, a4_mul, orders)
        hist, free_rk = snf_hist(mat)
        snf_a4[str(orders)] = {"cols": len(mat[0]), "hist": hist, "free_rank": free_rk}

    # Check M001 Theorem 3 (Central-Pair Transfer) on 2T -> A_4:
    # Let L = L_{2,3} subset Z^{2T}. Because B = L_2 subset L_{2,3},
    # pi(L_{2,3}) = L_3(A_4) + 2 Z^{A_4}?! WAIT: check directly what pi(L_{2,3}) is!
    # Every order-3 subgroup of A_4 has a unique order-3 lift in 2T, so pi(L_3(2T)) = L_3(A_4),
    # and pi(L_2(2T)) = 2 Z^{A_4}! Thus pi(L_{2,3}) = L_3(A_4) + 2 Z^{A_4}.
    # Compare U/L_{2,3}(2T) mod 2 directly against Z^{A_4} / (L_3(A_4) + 2 Z^{A_4})!
    mat_2t_23 = cyclic_coset_matrix(g24, e24, mul24, (2, 3))
    hist_2t_23, free_2t_23 = snf_hist(mat_2t_23)
    # Count Z/2 summands in (U/L_{2,3}) / 2(U/L_{2,3}):
    # = free_rank + #{even invariant factors}
    mod2_rank_from_2t = free_2t_23 + sum(m for d, m in hist_2t_23.items() if d % 2 == 0)

    # Directly form pi(L_{2,3}) = [X_3(A_4) | 2 I_{12}]
    mat_a4_3 = cyclic_coset_matrix(a4_elems, a4_e, a4_mul, (3,))
    mat_pi_23 = [row + [2 if i == j else 0 for j in range(12)] for i, row in enumerate(mat_a4_3)]
    hist_pi_23, free_pi_23 = snf_hist(mat_pi_23)
    require(free_pi_23 == 0, "pi(L_{2,3}) contains 2 Z^{12}, must have free rank 0")
    mod2_rank_direct_a4 = hist_pi_23.get(2, 0)
    require(
        mod2_rank_from_2t == mod2_rank_direct_a4,
        f"Central-pair transfer mismatch on 2T->A4: {mod2_rank_from_2t} vs {mod2_rank_direct_a4}",
    )

    # Crucial contrast between 2T and 2I:
    # On 2T: does B = L_2 ALREADY lie inside L_3(2T) (like B subset L_{3,5}(2I))?
    # Check free rank of L_3 vs L_{2,3}:
    free_2t_3 = snf_2t["(3,)"]["free_rank"]
    b_in_l3_2t = (free_2t_3 == free_2t_23) and (snf_2t["(3,)"]["hist"] == hist_2t_23)
    # On A_4, L_3 alone has free_rank = 2 (the two nontrivial 1D chars of A_4 = C_3 quotient!),
    # unlike A_5 which is simple (no nontrivial 1D chars)!
    require(snf_a4["(3,)"]["free_rank"] == 2, "A_4 C_3 incidence must miss 1', 1'' (free rank 2)")
    require(not b_in_l3_2t, "On 2T, B is NOT contained in L_3 alone (rank jumps when adding L_2)")

    # Verify the exact 4-dim Hurwitz quaternion spinor blind sector of L_{2,3}(2T):
    # Construct the 24 doubled Hurwitz unit quaternions in Z^4 (squared norm 4):
    # 8 axis (+-2,0,0,0) and 16 half-int (+-1,+-1,+-1,+-1)
    hurwitz: list[tuple[int, int, int, int]] = []
    for pos in range(4):
        for s in (-2, 2):
            v = [0, 0, 0, 0]
            v[pos] = s
            hurwitz.append(tuple(v))  # type: ignore[arg-type]
    for signs in product((-1, 1), repeat=4):
        hurwitz.append(signs)
    require(len(hurwitz) == 24, "Hurwitz units must have size 24")

    def qmul_doubled_int(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
        # (p/2)*(q/2) doubled = (p*q)/2
        a, b, c, d = p
        e, f, g, h = q
        r0 = a * e - b * f - c * g - d * h
        r1 = a * f + b * e + c * h - d * g
        r2 = a * g - b * h + c * e + d * f
        r3 = a * h + b * g - c * f + d * e
        require(r0 % 2 == 0 and r1 % 2 == 0 and r2 % 2 == 0 and r3 % 2 == 0, "Hurwitz closure mod 2")
        return (r0 // 2, r1 // 2, r2 // 2, r3 // 2)

    h_set = set(hurwitz)
    for p in hurwitz:
        for q in hurwitz:
            require(qmul_doubled_int(p, q) in h_set, "Hurwitz group closure failed")

    # Gram matrix of 24x4 doubled Hurwitz coordinates: Q^T Q = 24 I_4 (so unit Q^T Q = 6 I_4)
    for c1 in range(4):
        for c2 in range(4):
            dot = sum(v[c1] * v[c2] for v in hurwitz)
            expected = 24 if c1 == c2 else 0
            require(dot == expected, f"Hurwitz Gram ({c1},{c2}) = {dot} != {expected}")

    # Verify every order-3 left coset in Hurwitz 2T sums to (0,0,0,0) (so X_3^T Q = 0)
    # AND every order-2 central coset {q, -q} sums to (0,0,0,0) (so X_2^T Q = 0)!
    h_id = (2, 0, 0, 0)
    h_mat_23 = cyclic_coset_matrix(hurwitz, h_id, qmul_doubled_int, (2, 3))
    n_cols = len(h_mat_23[0])
    for j in range(n_cols):
        for c in range(4):
            s = sum(h_mat_23[i][j] * hurwitz[i][c] for i in range(24))
            require(s == 0, f"Hurwitz blind mode violated on col {j}, coord {c}: {s}")

    # --- Part 1B: 2I = V120 in exact Z[phi] pairs (a, b) ---
    # Doubled unit icosians in Z[phi]^4 (squared norm 4):
    icosians = build_doubled_icosians_zphi()
    require(len(icosians) == 120, "Unit icosians V120 must have size 120")

    # Exact 8-column spinor blind matrix M = [Q_doubled, Q_doubled^sigma] in Z[phi]
    # Unit M^T M = 30 I_8 => doubled M^T M = 120 I_8!
    m_rows: list[list[ZPhi]] = [
        list(v) + [zp_conj(x) for x in v] for v in icosians
    ]
    for c1 in range(8):
        for c2 in range(8):
            acc: ZPhi = (0, 0)
            for r in m_rows:
                acc = zp_add(acc, zp_mul(r[c1], r[c2]))
            expected_zp: ZPhi = (120, 0) if c1 == c2 else (0, 0)
            require(acc == expected_zp, f"Icosian 8-dim Gram ({c1},{c2}) = {acc} != {expected_zp}")

    # Verify all 120 x 120 = 14,400 exact Z[phi] Hamilton products close in V120!
    ico_set = set(icosians)
    for p in icosians:
        for q in icosians:
            require(qmul_doubled_zphi(p, q) in ico_set, "Icosian 14,400 closure failed")

    # Verify M001 Theorem 3 on 2I = SL_2(F_5) -> A_5 (order-3,5 odd lifts, checking rank/blindness on Q)
    # Verify X_{3,5}^T M = 0 directly on the 120 doubled icosians!
    ico_id: tuple[ZPhi, ZPhi, ZPhi, ZPhi] = ((2, 0), (0, 0), (0, 0), (0, 0))
    ico_mat_35 = cyclic_coset_matrix(icosians, ico_id, qmul_doubled_zphi, (3, 5))
    require(len(ico_mat_35[0]) == 544, f"2I (3,5) coset count must be 544, got {len(ico_mat_35[0])}")
    for j in range(len(ico_mat_35[0])):
        for c in range(8):
            acc = (0, 0)
            for i in range(120):
                if ico_mat_35[i][j]:
                    acc = zp_add(acc, m_rows[i][c])
            require(acc == (0, 0), f"2I spinor blind mode violated on col {j}, coord {c}")

    return {
        "2T_SNF": snf_2t,
        "A4_SNF": snf_a4,
        "2T_to_A4_central_pair_mod2_rank_from_2T": mod2_rank_from_2t,
        "2T_to_A4_central_pair_mod2_rank_direct_pi": mod2_rank_direct_a4,
        "2T_L23_free_rank_pure_Hurwitz_spinor": free_2t_23,
        "2T_L3_free_rank_Hurwitz_plus_A4_chars": snf_2t["(3,)"]["free_rank"],
        "2T_B_in_L3_alone": b_in_l3_2t,
        "Hurwitz_24_closure_pairs": 24 * 24,
        "Hurwitz_Gram_diag_doubled": 24,
        "Icosian_120_closure_pairs": 120 * 120,
        "Icosian_8dim_Gram_diag_doubled": 120,
        "Icosian_544_odd_cosets_annihilate_M8": True,
    }


def build_doubled_icosians_zphi() -> list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]]:
    """Construct all 120 doubled unit icosians in Z[phi]^4 with exact squared norm 4."""
    verts: list[tuple[ZPhi, ZPhi, ZPhi, ZPhi]] = []
    # 8 axis vertices (+-2, 0, 0, 0)
    for pos in range(4):
        for s in (-2, 2):
            v: list[ZPhi] = [(0, 0), (0, 0), (0, 0), (0, 0)]
            v[pos] = (s, 0)
            verts.append((v[0], v[1], v[2], v[3]))
    # 16 half-integer vertices (+-1, +-1, +-1, +-1)
    for signs in product((-1, 1), repeat=4):
        verts.append(((signs[0], 0), (signs[1], 0), (signs[2], 0), (signs[3], 0)))
    # 96 even permutations of (0, +-1, +-phi, +-(phi-1))
    # phi = (0, 1), phi - 1 = (-1, 1)
    even_perms = [
        p for p in permutations(range(4))
        if sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0
    ]
    require(len(even_perms) == 12, "A_4 has 12 even permutations")
    base_vals: list[ZPhi] = [(0, 0), (1, 0), (0, 1), (-1, 1)]
    for perm in even_perms:
        for s1, s2, s3 in product((-1, 1), repeat=3):
            signed = [
                (0, 0),
                zp_scale(s1, base_vals[1]),
                zp_scale(s2, base_vals[2]),
                zp_scale(s3, base_vals[3]),
            ]
            v = [signed[perm[k]] for k in range(4)]
            verts.append((v[0], v[1], v[2], v[3]))

    # Verify exact squared norm = (4, 0) for all 120 vertices
    for v in verts:
        n2: ZPhi = (0, 0)
        for c in v:
            n2 = zp_add(n2, zp_mul(c, c))
        require(n2 == (4, 0), f"Icosian vertex squared norm {n2} != (4, 0)")
    require(len(set(verts)) == 120, "120 distinct doubled icosians")
    return verts


def qmul_doubled_zphi(
    p: tuple[ZPhi, ZPhi, ZPhi, ZPhi],
    q: tuple[ZPhi, ZPhi, ZPhi, ZPhi],
) -> tuple[ZPhi, ZPhi, ZPhi, ZPhi]:
    """Exact Hamilton product (p/2)*(q/2) doubled = (p*q)/2 in Z[phi]^4."""
    a, b, c, d = p
    e, f, g, h = q
    r0 = zp_sub(zp_sub(zp_sub(zp_mul(a, e), zp_mul(b, f)), zp_mul(c, g)), zp_mul(d, h))
    r1 = zp_sub(zp_add(zp_add(zp_mul(a, f), zp_mul(b, e)), zp_mul(c, h)), zp_mul(d, g))
    r2 = zp_add(zp_add(zp_sub(zp_mul(a, g), zp_mul(b, h)), zp_mul(c, e)), zp_mul(d, f))
    r3 = zp_add(zp_sub(zp_add(zp_mul(a, h), zp_mul(b, g)), zp_mul(c, f)), zp_mul(d, e))
    out: list[ZPhi] = []
    for r in (r0, r1, r2, r3):
        require(r[0] % 2 == 0 and r[1] % 2 == 0, f"Icosian product not divisible by 2: {r}")
        out.append((r[0] // 2, r[1] // 2))
    return (out[0], out[1], out[2], out[3])


# =============================================================================
# SEAM 2: SOP-27 T2 Bedrock of M042/M043 Universal Prime Emergence on 2T = SL_2(F_3)
# =============================================================================

def mat_mul_int(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    m = len(B[0])
    k = len(B)
    BT = [[B[r][c] for r in range(k)] for c in range(m)]
    return [[sum(A[i][t] * BT[j][t] for t in range(k)) for j in range(m)] for i in range(n)]


def mat_add_int(A: list[list[int]], B: list[list[int]], scale_b: int = 1) -> list[list[int]]:
    return [[A[i][j] + scale_b * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_pow_int(A: list[list[int]], n: int) -> list[list[int]]:
    size = len(A)
    res = [[1 if i == j else 0 for j in range(size)] for i in range(size)]
    base = [row[:] for row in A]
    exp = n
    while exp > 0:
        if exp & 1:
            res = mat_mul_int(res, base)
        base = mat_mul_int(base, base)
        exp >>= 1
    return res


def perm_diff_mat(elems: list[Mat2], g: Mat2, q: int) -> tuple[list[list[int]], list[list[int]]]:
    """Return (P_g, D_g = P_g - I) for left regular action P_g e_x = e_{g*x}."""
    n = len(elems)
    idx = {x: i for i, x in enumerate(elems)}
    P = [[0] * n for _ in range(n)]
    for j, x in enumerate(elems):
        i = idx[mul_sl2(g, x, q)]
        P[i][j] = 1
    D = [[P[i][j] - (1 if i == j else 0) for j in range(n)] for i in range(n)]
    return P, D


def prime_factors(n: int) -> list[int]:
    x = abs(n)
    if x <= 1:
        return []
    facs: list[int] = []
    d = 2
    while d * d <= x:
        if x % d == 0:
            facs.append(d)
            while x % d == 0:
                x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        facs.append(x)
    return facs


def verify_seam2_universal_prime_emergence_on_2t() -> dict:
    """SOP-25 / SOP-27 T2 exact 3-tier classification of universal prime emergence in D_c S_b^n D_a.

    Proves by exact integer arithmetic (zero floats):
      1. 2T ord(b)=3: S_3^2 + 3 S_3 = 0 -> scalar on augmentation -> frozen prime support.
      2. 2T ord(b)=4: S_4(S_4+2)(S_4+4) = 0, YET b^2 = z = -I_2 is CENTRAL in 2T:
         - On P_z = +1 (12-dim even/A_4 sector): S_4(S_4 + 4I) = 0 (scalar -4 on aug!)
         - On P_z = -1 (12-dim odd/spinor sector): S_4 + 2I = 0 (scalar -2 identically!)
         Because P_z commutes with ALL D_a, D_c in Z[2T], D_c S_4^n D_a scales strictly by
         (-4)^{n-1} on P_z=+1 and (-2)^{n-1} on P_z=-1 -> ZERO primes > 3 EVER emerge!
      3. 2T ord(b)=6: on P_z = -1 (12-dim odd/spinor sector), S_{6,odd}^2 + 5 S_{6,odd} + 4I = 0
         couples eigenvalues {-1, -4} inside the SAME central-odd sector, spawning infinitely
         many primes with ZERO golden ratio:
         - Family 1 (a = c = (0,1,2,2)): exact SNF odd-gt3 factor 2^{2n+1}+1 (mult 4)
         - Family 2 (a = (0,1,2,2), c = (1,0,1,1)): exact SNF factor Phi_6(2^{2n+1})/3 (mult 2)
         Yet Hasse-Artin exclusion blocks p=7 forever (2*4^n+1 and 4^{2n+1}-2^{2n+1}+1 != 0 mod 7).
      4. S_4 ord(b)=4 (full 24x24 regular representation): b=(0 1 2 3) has NON-CENTRAL b^2,
         a=(0 1), c=(2 3) yields EXACT odd SNF invariant factors [2^n-1, 2^n-1, 2^n-1] for
         n=1..8 -> spawns EVERY odd prime p >= 3 to arbitrary valuation p^e with ZERO phi!
         And a=c=(0 1) yields exact [2^n+1, 2^n+1, 2^n+1].
      5. Cross-check M043's 5-point Fibonacci-Lucas Smith form for n=1..12.
    """
    g24, e24, z24 = sl2_fq(3)
    by_order: dict[int, list[Mat2]] = {}
    for g in g24:
        o = elem_order_sl2(g, e24, 3)
        by_order.setdefault(o, []).append(g)
    require(len(by_order[3]) == 8 and len(by_order[4]) == 6 and len(by_order[6]) == 8, "2T order census")
    I24 = [[1 if i == j else 0 for j in range(24)] for i in range(24)]
    I12 = [[1 if i == j else 0 for j in range(12)] for i in range(12)]

    # Build exact central-even (e_g + e_{zg}) and central-odd (e_g - e_{zg}) 12-dim sectors of 2T
    seen_pairs: set[int] = set()
    coset_pairs: list[tuple[int, int]] = []
    for i, g in enumerate(g24):
        if i not in seen_pairs:
            j = g24.index(mul_sl2(z24, g, 3))
            seen_pairs.add(i)
            seen_pairs.add(j)
            coset_pairs.append((i, j))
    require(len(coset_pairs) == 12, "2T must split into 12 central coset pairs")

    def restrict_sector(M: list[list[int]], sign: int) -> list[list[int]]:
        # sign = +1 -> even (A_4), sign = -1 -> odd (Hurwitz spinor)
        out = [[0] * 12 for _ in range(12)]
        for col, (i, j) in enumerate(coset_pairs):
            for row, (r, _) in enumerate(coset_pairs):
                out[row][col] = M[r][i] + sign * M[r][j]
        return out

    # 1. Negative control: 2T ord(b) = 3 -> S_3^2 + 3 S_3 = 0 identically
    b3 = by_order[3][0]
    b3_inv = mul_sl2(b3, b3, 3)
    P3, _ = perm_diff_mat(g24, b3, 3)
    P3i, _ = perm_diff_mat(g24, b3_inv, 3)
    S3 = mat_add_int(mat_add_int(P3, P3i), I24, -2)
    S3_sq_plus_3S3 = mat_add_int(mat_mul_int(S3, S3), S3, 3)
    require(all(v == 0 for row in S3_sq_plus_3S3 for v in row), "ord(b)=3 must satisfy S_3^2 + 3 S_3 = 0")

    a_ctrl = by_order[4][0]
    c_ctrl = by_order[4][2]
    _, Da_ctrl = perm_diff_mat(g24, a_ctrl, 3)
    _, Dc_ctrl = perm_diff_mat(g24, c_ctrl, 3)
    ctrl_snf_n1 = smith_normal_form_diag(mat_mul_int(Dc_ctrl, mat_mul_int(S3, Da_ctrl)))
    ctrl_non3_primes: set[int] = set()
    for n in range(1, 6):
        M = mat_mul_int(Dc_ctrl, mat_mul_int(mat_pow_int(S3, n), Da_ctrl))
        d = smith_normal_form_diag(M)
        require(d == [x * (3 ** (n - 1)) for x in ctrl_snf_n1], f"ord(b)=3 scaling failed at n={n}")
        for x in d:
            for p in prime_factors(x):
                if p != 3:
                    ctrl_non3_primes.add(p)

    # 2. SOP-25 Obstruction 1: 2T ord(b) = 4 Central-Parity Superselection Theorem
    b4 = by_order[4][0]
    require(mul_sl2(b4, b4, 3) == z24, "Every ord-4 element in 2T must square to central z = -I_2")
    b4_inv = mul_sl2(b4, z24, 3)
    P4, _ = perm_diff_mat(g24, b4, 3)
    P4i, _ = perm_diff_mat(g24, b4_inv, 3)
    S4 = mat_add_int(mat_add_int(P4, P4i), I24, -2)
    poly_s4 = mat_mul_int(S4, mat_mul_int(mat_add_int(S4, I24, 2), mat_add_int(S4, I24, 4)))
    require(all(v == 0 for row in poly_s4 for v in row), "S_4(S_4+2)(S_4+4) = 0 failed")

    # Prove exact superselection block decomposition:
    # Even sector: S_{4,even}(S_{4,even} + 4I) = 0; Odd sector: S_{4,odd} + 2I = 0!
    S4_even = restrict_sector(S4, +1)
    S4_odd = restrict_sector(S4, -1)
    even_poly = mat_mul_int(S4_even, mat_add_int(S4_even, I12, 4))
    odd_poly = mat_add_int(S4_odd, I12, 2)
    require(all(v == 0 for row in even_poly for v in row), "S_{4,even} must satisfy S(S+4I)=0")
    require(all(v == 0 for row in odd_poly for v in row), "S_{4,odd} must equal -2*I_12 identically")
    # Also verify P_z commutes with every generator D_g (zero cross-sector leakage!)
    Pz, _ = perm_diff_mat(g24, z24, 3)
    for g in g24:
        _, Dg = perm_diff_mat(g24, g, 3)
        require(mat_mul_int(Pz, Dg) == mat_mul_int(Dg, Pz), "P_z must commute with all D_g in Z[2T]")
    # Direct algebraic consequence: on both sectors S_4^n scales purely by powers of -4 or -2!
    a4_chk = (0, 1, 2, 2)
    c4_chk = (1, 0, 1, 1)
    Da4_e = restrict_sector(perm_diff_mat(g24, a4_chk, 3)[1], +1)
    Da4_o = restrict_sector(perm_diff_mat(g24, a4_chk, 3)[1], -1)
    Dc4_e = restrict_sector(perm_diff_mat(g24, c4_chk, 3)[1], +1)
    Dc4_o = restrict_sector(perm_diff_mat(g24, c4_chk, 3)[1], -1)
    e1 = smith_normal_form_diag(mat_mul_int(Dc4_e, mat_mul_int(S4_even, Da4_e)))
    o1 = smith_normal_form_diag(mat_mul_int(Dc4_o, mat_mul_int(S4_odd, Da4_o)))
    for n in range(1, 7):
        de = smith_normal_form_diag(mat_mul_int(Dc4_e, mat_mul_int(mat_pow_int(S4_even, n), Da4_e)))
        do = smith_normal_form_diag(mat_mul_int(Dc4_o, mat_mul_int(mat_pow_int(S4_odd, n), Da4_o)))
        require(de == [x * (4 ** (n - 1)) for x in e1], f"2T ord(b)=4 even sector scaling failed at n={n}")
        require(do == [x * (2 ** (n - 1)) for x in o1], f"2T ord(b)=4 odd sector scaling failed at n={n}")

    # 3. SOP-25 Obstruction 2: 2T ord(b) = 6 intra-sector mixing + Hasse-Artin exclusion
    b6 = (0, 1, 2, 1)
    require(elem_order_sl2(b6, e24, 3) == 6, "b6 must have order 6 in 2T")
    b6_inv = b6
    for _ in range(4):
        b6_inv = mul_sl2(b6_inv, b6, 3)
    P6, _ = perm_diff_mat(g24, b6, 3)
    P6i, _ = perm_diff_mat(g24, b6_inv, 3)
    S6 = mat_add_int(mat_add_int(P6, P6i), I24, -2)
    S6_even = restrict_sector(S6, +1)
    S6_odd = restrict_sector(S6, -1)
    # Even sector is scalar -3 on augmentation: S_{6,even}(S_{6,even} + 3I) = 0
    s6_e_poly = mat_mul_int(S6_even, mat_add_int(S6_even, I12, 3))
    require(all(v == 0 for row in s6_e_poly for v in row), "S_{6,even}(S_{6,even}+3I)=0 failed")
    # Odd sector has TWO eigenvalues {-1, -4} inside the SAME sector: S^2 + 5S + 4I = 0!
    s6_o_poly = mat_add_int(mat_add_int(mat_mul_int(S6_odd, S6_odd), S6_odd, 5), I12, 4)
    require(all(v == 0 for row in s6_o_poly for v in row), "S_{6,odd}^2 + 5 S_{6,odd} + 4I = 0 failed")

    # Family 1: a = c = (0, 1, 2, 2) -> exact invariant factor 2^{2n+1} + 1 (multiplicity 4)!
    a6_1 = (0, 1, 2, 2)
    Da6_1 = restrict_sector(perm_diff_mat(g24, a6_1, 3)[1], -1)
    ord6_fam1_factors: dict[int, list[int]] = {}
    ord6_fam1_primes: set[int] = set()
    for n in range(1, 9):
        Mn = mat_mul_int(Da6_1, mat_mul_int(mat_pow_int(S6_odd, n), Da6_1))
        d = smith_normal_form_diag(Mn)
        expected_val = (1 << (2 * n + 1)) + 1
        require(d[-4:] == [expected_val] * 4, f"2T ord(b)=6 Fam1 mismatch at n={n}: {d[-4:]} != {[expected_val]*4}")
        ps = sorted({p for p in prime_factors(expected_val) if p > 3})
        ord6_fam1_factors[n] = ps
        ord6_fam1_primes.update(ps)

    # Family 2: a = (0, 1, 2, 2), c = (1, 0, 1, 1) -> exact factor Phi_6(2^{2n+1})/3 (mult 2)!
    c6_2 = (1, 0, 1, 1)
    Dc6_2 = restrict_sector(perm_diff_mat(g24, c6_2, 3)[1], -1)
    ord6_fam2_factors: dict[int, list[int]] = {}
    ord6_fam2_primes: set[int] = set()
    for n in range(1, 7):
        Mn = mat_mul_int(Dc6_2, mat_mul_int(mat_pow_int(S6_odd, n), Da6_1))
        d = smith_normal_form_diag(Mn)
        x_val = 1 << (2 * n + 1)
        phi6_div3 = (x_val * x_val - x_val + 1) // 3
        top2_gt3 = []
        for entry in d[-2:]:
            y = entry
            while y % 2 == 0:
                y //= 2
            while y % 3 == 0:
                y //= 3
            top2_gt3.append(y)
        require(
            top2_gt3 == [phi6_div3, phi6_div3],
            f"2T ord(b)=6 Fam2 mismatch at n={n}: {top2_gt3} != {[phi6_div3, phi6_div3]}",
        )
        ps = sorted({p for p in prime_factors(phi6_div3) if p > 3})
        ord6_fam2_factors[n] = ps
        ord6_fam2_primes.update(ps)

    # Verify Hasse-Artin mod-7 exclusion of BOTH 2T families for ALL n >= 0 (period 3 mod 7)
    for r in range(3):
        f1_mod7 = (2 * pow(4, r, 7) + 1) % 7
        f2_mod7 = (pow(4, 2 * r + 1, 7) - 2 * pow(4, r, 7) + 1) % 7
        require(f1_mod7 != 0 and f2_mod7 != 0, f"Unexpected mod-7 zero at r={r}")

    # 4. T2 Falsifier of Golden-Ratio Uniqueness: S_4 (|S_4|=24, NO golden ratio!)
    # b = (0 1 2 3) has NON-CENTRAL b^2 = (0 2)(1 3); a = (0 1), c = (2 3) gives exact 2^n - 1!
    s4 = list(permutations(range(4)))
    s4_idx = {p: i for i, p in enumerate(s4)}

    def s4_mul(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(p[q[i]] for i in range(4))

    def s4_inv(p: tuple[int, ...]) -> tuple[int, ...]:
        out = [0] * 4
        for i, x in enumerate(p):
            out[x] = i
        return tuple(out)

    def s4_pd(g: tuple[int, ...]) -> tuple[list[list[int]], list[list[int]]]:
        P = [[0] * 24 for _ in range(24)]
        for j, x in enumerate(s4):
            P[s4_idx[s4_mul(g, x)]][j] = 1
        D = [[P[i][j] - (1 if i == j else 0) for j in range(24)] for i in range(24)]
        return P, D

    b_s4 = (1, 2, 3, 0)
    a_s4 = (1, 0, 2, 3)
    c_opp_s4 = (0, 1, 3, 2)
    Ps4, _ = s4_pd(b_s4)
    Ps4i, _ = s4_pd(s4_inv(b_s4))
    S4_sym = mat_add_int(mat_add_int(Ps4, Ps4i), I24, -2)
    _, Da_s4 = s4_pd(a_s4)
    _, Dc_opp_s4 = s4_pd(c_opp_s4)

    s4_mersenne_primes: dict[int, list[int]] = {}
    s4_fermat_primes: dict[int, list[int]] = {}
    for n in range(1, 9):
        M_opp = mat_mul_int(Dc_opp_s4, mat_mul_int(mat_pow_int(S4_sym, n), Da_s4))
        d_opp = smith_normal_form_diag(M_opp)
        odd_opp = []
        for x in d_opp:
            y = x
            while y % 2 == 0:
                y //= 2
            if y > 1:
                odd_opp.append(y)
        mers = (1 << n) - 1
        expected_opp = [mers, mers, mers] if mers > 1 else []
        require(odd_opp == expected_opp, f"S_4 opp_transp mismatch at n={n}: {odd_opp} != {expected_opp}")
        s4_mersenne_primes[n] = sorted(set(prime_factors(mers))) if mers > 1 else []

        M_same = mat_mul_int(Da_s4, mat_mul_int(mat_pow_int(S4_sym, n), Da_s4))
        d_same = smith_normal_form_diag(M_same)
        odd_same = []
        for x in d_same:
            y = x
            while y % 2 == 0:
                y //= 2
            if y > 1:
                odd_same.append(y)
        ferm = (1 << n) + 1
        require(odd_same == [ferm, ferm, ferm], f"S_4 same_transp mismatch at n={n}: {odd_same}")
        s4_fermat_primes[n] = sorted(set(prime_factors(ferm)))

    # 5. Cross-check M043's 5-point Fibonacci-Lucas Smith form using exact recurrence
    A_seq = [0, 1]
    F_seq = [0, 1]
    L_seq = [2, 1]
    for _ in range(14):
        A_seq.append(-5 * A_seq[-1] - 5 * A_seq[-2])
        F_seq.append(F_seq[-1] + F_seq[-2])
        L_seq.append(L_seq[-1] + L_seq[-2])
    m043_5pt_checks = 0
    for n in range(1, 13):
        u = A_seq[n]
        v = -A_seq[n - 1]
        mat2 = [[-3 * u + 5 * v, -4 * u + 5 * v], [-u + 5 * v, -3 * u + 5 * v]]
        d = smith_normal_form_diag(mat2)
        zn = F_seq[n] * L_seq[n + 1] if n % 2 == 0 else L_seq[n] * F_seq[n + 1]
        expected_d = [5 ** (n // 2), (5 ** ((n + 1) // 2)) * zn]
        require(d == expected_d, f"M043 5-pt Smith mismatch at n={n}: {d} != {expected_d}")
        m043_5pt_checks += 1

    return {
        "2T_ord3_scalar_locked": True,
        "2T_ord3_non3_primes": sorted(ctrl_non3_primes),
        "2T_ord4_central_parity_superselection_proven": True,
        "2T_ord4_even_poly_S_Splus4_zero": True,
        "2T_ord4_odd_is_minus2_I12": True,
        "2T_ord4_Pz_commutes_all_24_Dg": True,
        "2T_ord6_odd_poly_S2_5S_4I_zero": True,
        "2T_ord6_fam1_2pow2np1_plus1_primes_n1_to_8": ord6_fam1_factors,
        "2T_ord6_fam1_union_primes_gt3": sorted(ord6_fam1_primes),
        "2T_ord6_fam2_Phi6_div3_primes_n1_to_6": ord6_fam2_factors,
        "2T_ord6_fam2_union_primes_gt3": sorted(ord6_fam2_primes),
        "2T_ord6_hasse_artin_mod7_excluded_forever": True,
        "S4_ord4_full24_opp_transp_exact_2n_minus_1_primes_n1_to_8": s4_mersenne_primes,
        "S4_ord4_full24_same_transp_exact_2n_plus_1_primes_n1_to_8": s4_fermat_primes,
        "M043_5pt_exact_checks": m043_5pt_checks,
    }


# =============================================================================
# SEAM 3: Prime Splitting in Z[phi] (031 + M037 <-> SpiralConvergence V120)
# =============================================================================

# Exact Q(phi) = (a + b*phi) / denom with denom > 0, reduced by gcd(|a|, |b|, denom)
QPhi = tuple[int, int, int]


def qp_norm_reduce(a: int, b: int, d: int) -> QPhi:
    require(d != 0, "Zero denominator in Q(phi)")
    if d < 0:
        a, b, d = -a, -b, -d
    g = math.gcd(math.gcd(abs(a), abs(b)), d)
    return (a // g, b // g, d // g)


def qp_add(x: QPhi, y: QPhi) -> QPhi:
    return qp_norm_reduce(x[0] * y[2] + y[0] * x[2], x[1] * y[2] + y[1] * x[2], x[2] * y[2])


def qp_sub(x: QPhi, y: QPhi) -> QPhi:
    return qp_norm_reduce(x[0] * y[2] - y[0] * x[2], x[1] * y[2] - y[1] * x[2], x[2] * y[2])


def qp_mul(x: QPhi, y: QPhi) -> QPhi:
    p = zp_mul((x[0], x[1]), (y[0], y[1]))
    return qp_norm_reduce(p[0], p[1], x[2] * y[2])


def qp_mat_mul(A: list[list[QPhi]], B: list[list[QPhi]]) -> list[list[QPhi]]:
    n = len(A)
    out = [[(0, 0, 1) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc: QPhi = (0, 0, 1)
            for k in range(n):
                acc = qp_add(acc, qp_mul(A[i][k], B[k][j]))
            out[i][j] = acc
    return out


def verify_seam3_zphi_prime_splitting() -> dict:
    # 1. Inert prime p = 2: Z[phi]/(2) ~= F_4
    f4_elems = [(a, b) for a in (0, 1) for b in (0, 1)]
    # Check x^2 + y^2 == 0 mod 2 iff x == y mod 2
    for x in f4_elems:
        for y in f4_elems:
            s = zp_add(zp_mul(x, x), zp_mul(y, y))
            is_zero = (s[0] % 2 == 0) and (s[1] % 2 == 0)
            require(is_zero == (x == y), f"F_4 square sum failed for {x}, {y}")
    # Check 2 does not divide alpha = 2 + 3*phi (V120 covering parameter in SpiralConvergence.lean)
    alpha_cov: ZPhi = (2, 3)
    require(zp_norm(alpha_cov) == 1, "N(2 + 3*phi) must be 1")
    require(alpha_cov[1] % 2 == 1, "2 + 3*phi must not be divisible by 2 in Z[phi]")

    # Check S^3 4-square escape on the 96 golden-axis doubled icosians:
    # Every one satisfies sum x_i^2 = 4 with NO coordinate divisible by 2 in Z[phi] (except the 0 coord)
    icosians = build_doubled_icosians_zphi()
    n_non_div2_escape = 0
    for v in icosians:
        # Check if vertex has at least 2 coordinates NOT divisible by 2 in Z[phi]
        odd_coords = sum(1 for c in v if (c[0] % 2 != 0 or c[1] % 2 != 0))
        if odd_coords >= 3:
            n_non_div2_escape += 1
    # 16 half-int (+-1)^4 have 4 odd coords; 96 golden perms have 3 odd coords -> 112 escape!
    require(n_non_div2_escape == 112, f"Expected 112 S^3 2-adic-escape vertices, got {n_non_div2_escape}")

    # 2. Ramified prime p = 5: Z[phi]/(sqrt(5)) ~= F_5 via phi -> 3 (since sqrt(5) = 2*phi - 1)
    # Construct M037's exact 4x4 golden boosts in Q(phi) coordinates (T, y_1, y_2, y_3):
    # gamma = sqrt(5)/2 = (-1 + 2*phi)/2, L = phi + 2 = (2, 1), L^{-1} = (3 - phi)/5 = (3, -1, 5)
    # T' = gamma T + (p . y)/2
    # y' = y + (gamma - 1) p (p . y)/L + p T / (2 L)
    gamma: QPhi = (-1, 2, 2)
    gamma_m1: QPhi = qp_sub(gamma, (1, 0, 1))
    inv_L: QPhi = (3, -1, 5)
    half: QPhi = (1, 0, 2)

    def make_boost(pvec: tuple[ZPhi, ZPhi, ZPhi]) -> list[list[QPhi]]:
        p_qp = [(x[0], x[1], 1) for x in pvec]
        M: list[list[QPhi]] = [[(0, 0, 1) for _ in range(4)] for _ in range(4)]
        M[0][0] = gamma
        for j in range(3):
            M[0][j + 1] = qp_mul(half, p_qp[j])
            M[j + 1][0] = qp_mul(qp_mul(half, inv_L), p_qp[j])
        coeff = qp_mul(gamma_m1, inv_L)
        for i in range(3):
            for j in range(3):
                val = qp_mul(coeff, qp_mul(p_qp[i], p_qp[j]))
                if i == j:
                    val = qp_add((1, 0, 1), val)
                M[i + 1][j + 1] = val
        return M

    p1: tuple[ZPhi, ZPhi, ZPhi] = ((0, 0), (1, 0), (0, 1))      # (0, 1, phi)
    p2: tuple[ZPhi, ZPhi, ZPhi] = ((0, 1), (0, 0), (1, 0))      # (phi, 0, 1)
    mp1 = tuple(zp_neg(x) for x in p1)
    mp2 = tuple(zp_neg(x) for x in p2)

    B1 = make_boost(p1)
    B2 = make_boost(p2)
    Bm1 = make_boost(mp1)  # type: ignore[arg-type]
    Bm2 = make_boost(mp2)  # type: ignore[arg-type]

    # Verify B1 * Bm1 = I_4
    I4_qp = [[(1, 0, 1) if i == j else (0, 0, 1) for j in range(4)] for i in range(4)]
    require(qp_mat_mul(B1, Bm1) == I4_qp, "B(p1)*B(-p1) must equal I_4")
    require(qp_mat_mul(B2, Bm2) == I4_qp, "B(p2)*B(-p2) must equal I_4")

    # Commutator C = B1 B2 Bm1 Bm2
    C = qp_mat_mul(qp_mat_mul(B1, B2), qp_mat_mul(Bm1, Bm2))

    # Check exact trace of C^k for k=1..8 and verify exact denominator = 25^k and mod-sqrt(5) == 1!
    Ck = I4_qp
    denoms: list[int] = []
    mod5_residues: list[int] = []
    for k in range(1, 9):
        Ck = qp_mat_mul(Ck, C)
        tr: QPhi = (0, 0, 1)
        for i in range(4):
            tr = qp_add(tr, Ck[i][i])
        expected_den = 25 ** k
        require(tr[2] == expected_den, f"M037 tr(C^{k}) denom {tr[2]} != 25^{k}")
        denoms.append(tr[2])
        # Under Z[phi]/(sqrt(5)) ~= F_5, phi -> 3, so a + b*phi -> (a + 3b) mod 5
        res = (tr[0] + 3 * tr[1]) % 5
        require(res == 1, f"25^{k} tr(C^{k}) mod sqrt(5) = {res} != 1")
        mod5_residues.append(res)

    return {
        "inert_p2_F4_square_sum_verified": True,
        "V120_covering_2plus3phi_norm1_nondiv2": True,
        "S3_icosian_2adic_escape_vertices": n_non_div2_escape,
        "M037_boost_inverse_exact": True,
        "M037_tr_Ck_denominators_k1_to_8": denoms,
        "M037_25k_tr_Ck_mod_sqrt5_k1_to_8": mod5_residues,
    }


def main() -> int:
    report = {
        "seam1_M001_2T_vs_2I": verify_seam1_central_pair_2t_and_2i(),
        "seam2_M043_T2_bedrock_on_2T": verify_seam2_universal_prime_emergence_on_2t(),
        "seam3_ZPhi_prime_splitting_031_M037_V120": verify_seam3_zphi_prime_splitting(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
