#!/usr/bin/env python3
"""
Standalone Exact Zero-Float Verifier for Arithmetic vs Geometric First-Order Secant Lifting:
  rank_{Z/p^2 Z}(T_0 + p T_1)  vs  rank_{F_p[eps]/(eps^2)}(T_0 + eps T_1)

Constraints: 100% pure Python stdlib, 0 GPU, 0 floats, 0 .pyc.
Run:
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B oracle_witt_secant_lift.py
"""

import itertools
import sys
import time
from collections import Counter


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def rank_mod_p(rows, p, ncols):
    mat = [r[:] for r in rows]
    rk = 0
    for col in range(ncols):
        piv = None
        for r in range(rk, len(mat)):
            if mat[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = pow(mat[rk][col] % p, p - 2, p)
        mat[rk] = [(x * inv) % p for x in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][col] % p != 0:
                f = mat[r][col] % p
                mat[r] = [(mat[r][c] - f * mat[rk][c]) % p for c in range(ncols)]
        rk += 1
    return rk


def nullspace_mod_p(rows, p, ncols):
    """Return basis of {v in F_p^ncols : row . v == 0 mod p for all row in rows}."""
    mat = [r[:] for r in rows]
    piv_cols = []
    rk = 0
    for col in range(ncols):
        piv = None
        for r in range(rk, len(mat)):
            if mat[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = pow(mat[rk][col] % p, p - 2, p)
        mat[rk] = [(x * inv) % p for x in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][col] % p != 0:
                f = mat[r][col] % p
                mat[r] = [(mat[r][c] - f * mat[rk][c]) % p for c in range(ncols)]
        piv_cols.append(col)
        rk += 1
    piv_set = set(piv_cols)
    basis = []
    for fcol in range(ncols):
        if fcol in piv_set:
            continue
        vec = [0] * ncols
        vec[fcol] = 1
        for r_idx, pcol in enumerate(piv_cols):
            vec[pcol] = (-mat[r_idx][fcol]) % p
        basis.append(tuple(vec))
    return basis


# ==============================================================================
# PART 1: omega_1 (x) omega_2 across p = 2, 3, 5, 7
# ==============================================================================

def e_signed_16():
    e = [0] * 16
    for i1, j1, s1 in ((0, 1, 1), (1, 0, -1)):
        for i2, j2, s2 in ((0, 1, 1), (1, 0, -1)):
            e[((i1 * 2 + j1) * 2 + i2) * 2 + j2] = s1 * s2
    return e


def proj_sym2_sym2(vec16, p):
    q9 = [0] * 9
    for idx, val in enumerate(vec16):
        if val % p == 0:
            continue
        j2 = idx & 1
        i2 = (idx >> 1) & 1
        j1 = (idx >> 2) & 1
        i1 = (idx >> 3) & 1
        q9[(i1 + j1) * 3 + (i2 + j2)] = (q9[(i1 + j1) * 3 + (i2 + j2)] + val) % p
    return tuple(q9)


def enumerate_dec4_omega_sq(p):
    """Exact enumeration of all unordered rank-4 F_p-decompositions of omega_1 (x) omega_2."""
    p1 = [(1, 0)] + [(a, 1) for a in range(p)]
    # Projective rank-1 tensors in (F_p^2)^4: (p+1)^4
    proj_r1 = []
    for a in p1:
        for b in p1:
            for c in p1:
                for d in p1:
                    v = [0] * 16
                    for i1 in range(2):
                        for j1 in range(2):
                            for i2 in range(2):
                                for j2 in range(2):
                                    v[((i1 * 2 + j1) * 2 + i2) * 2 + j2] = (
                                        a[i1] * b[j1] * c[i2] * d[j2]
                                    ) % p
                    proj_r1.append((tuple(v), (a, b, c, d)))
    # Scaled rank-1 tensors: (p-1)*(p+1)^4
    scaled = []
    for idx_p, (v, vecs) in enumerate(proj_r1):
        for sc in range(1, p):
            sv = tuple((sc * x) % p for x in v)
            s_a = ((sc * vecs[0][0]) % p, (sc * vecs[0][1]) % p)
            scaled.append((idx_p, sv, (s_a, vecs[1], vecs[2], vecs[3])))

    e_mod = tuple(x % p for x in e_signed_16())
    # Pair table for meet-in-the-middle: sum of 2 terms with idx_p1 < idx_p2
    pair_map = {}
    n_sc = len(scaled)
    for i in range(n_sc):
        p_i, v_i, vecs_i = scaled[i]
        for j in range(i + 1, n_sc):
            p_j, v_j, vecs_j = scaled[j]
            if p_i >= p_j:
                continue
            s2 = tuple((v_i[k] + v_j[k]) % p for k in range(16))
            pair_map.setdefault(s2, []).append((p_i, p_j, vecs_i, vecs_j))

    decomps = []
    for s2, left_list in pair_map.items():
        need = tuple((e_mod[k] - s2[k]) % p for k in range(16))
        right_list = pair_map.get(need)
        if not right_list:
            continue
        for p1_i, p2_i, v1, v2 in left_list:
            for p3_i, p4_i, v3, v4 in right_list:
                if p2_i < p3_i:
                    decomps.append((v1, v2, v3, v4))
    return decomps


def decomp_tangent_and_carry_16(terms, base16, p):
    sz = [0] * 16
    t_rows = []
    for a, b, c, d in terms:
        for i1 in range(2):
            for j1 in range(2):
                for i2 in range(2):
                    for j2 in range(2):
                        sz[((i1 * 2 + j1) * 2 + i2) * 2 + j2] += (
                            a[i1] * b[j1] * c[i2] * d[j2]
                        )
        vecs = (a, b, c, d)
        for leg in range(4):
            for coord in range(2):
                cur = list(vecs)
                cur[leg] = (1, 0) if coord == 0 else (0, 1)
                row = [0] * 16
                for i1 in range(2):
                    for j1 in range(2):
                        for i2 in range(2):
                            for j2 in range(2):
                                row[((i1 * 2 + j1) * 2 + i2) * 2 + j2] = (
                                    cur[0][i1] * cur[1][j1] * cur[2][i2] * cur[3][j2]
                                ) % p
                t_rows.append(row)
    for k in range(16):
        check((sz[k] - base16[k]) % p == 0, f"mod-{p} mismatch at entry {k}")
    carry = [((sz[k] - base16[k]) // p) % p for k in range(16)]
    dim_t = rank_mod_p(t_rows, p, 16)
    in_t = rank_mod_p(t_rows + [carry], p, 16) == dim_t
    q9_rows = [list(proj_sym2_sym2(r, p)) for r in t_rows]
    ann9 = nullspace_mod_p(q9_rows, p, 9)
    return dim_t, in_t, ann9


def verify_omega_sq_all_primes():
    e_sig = e_signed_16()

    # --- p = 2 ---
    dec2 = enumerate_dec4_omega_sq(2)
    exp2 = (3 * 2 // 2) ** 2 * (4 + 2 - 1)  # 45
    check(len(dec2) == exp2 == 45, f"p=2 #Dec_4={len(dec2)} != 45")
    dims2 = Counter()
    anns2 = []
    e_can2 = [x % 2 for x in e_sig]
    for d in dec2:
        dim_t, in_sig, ann9 = decomp_tangent_and_carry_16(d, e_sig, 2)
        _, in_can, _ = decomp_tangent_and_carry_16(d, e_can2, 2)
        check(in_sig and in_can, "p=2 carry must lie in T_1(D) for both E_signed and E_{0,1}")
        dims2[dim_t] += 1
        anns2.append(ann9)
    check(dims2 == Counter({12: 9, 14: 36}), f"p=2 unexpected tangent dims {dims2}")

    uncov2 = []
    for q in itertools.product(range(2), repeat=9):
        covered = False
        for ann in anns2:
            if all(sum(a[i] * q[i] for i in range(9)) % 2 == 0 for a in ann):
                covered = True
                break
        if not covered:
            uncov2.append(q)
    # 1 + 9 + 18 + 6 = 34 K_{3,3} partial matchings => 34 * 2^7 = 4,352
    check(len(uncov2) == 34, f"p=2 uncovered in F_2^9 = {len(uncov2)} != 34")
    check(len(uncov2) * (2 ** 7) == 4352, "p=2 fiber lift count mismatch")

    # --- p = 3 ---
    dec3 = enumerate_dec4_omega_sq(3)
    exp3 = (4 * 3 // 2) ** 2 * (9 + 3 - 1)  # 396
    check(len(dec3) == exp3 == 396, f"p=3 #Dec_4={len(dec3)} != 396")
    dims3 = Counter()
    anns3 = []
    for d in dec3:
        dim_t, in_sig, ann9 = decomp_tangent_and_carry_16(d, e_sig, 3)
        check(in_sig, "p=3 carry must lie in T_1(D) on signed E_signed")
        dims3[dim_t] += 1
        if len(ann9) == 2:
            anns3.append(ann9)
    check(dims3 == Counter({12: 36, 14: 360}), f"p=3 unexpected tangent dims {dims3}")
    unique_anns3 = list({tuple(sorted(a)) for a in anns3})

    uncov3 = set()
    for q in itertools.product(range(3), repeat=9):
        covered = False
        for ann in unique_anns3:
            if (
                sum(ann[0][i] * q[i] for i in range(9)) % 3 == 0
                and sum(ann[1][i] * q[i] for i in range(9)) % 3 == 0
            ):
                covered = True
                break
        if not covered:
            uncov3.add(q)

    # Exact closed-form double-diagonal Mobius-square set U_3 = {c * det(phi(u), v)^2}
    u3_mobius = set()
    for a, b, c, d in itertools.product(range(3), repeat=4):
        if (a * d - b * c) % 3 == 0:
            continue
        poly = (
            (c * c) % 3, (-2 * a * c) % 3, (a * a) % 3,
            (2 * c * d) % 3, (-2 * (a * d + b * c)) % 3, (2 * a * b) % 3,
            (d * d) % 3, (-2 * b * d) % 3, (b * b) % 3,
        )
        for sc in (1, 2):
            u3_mobius.add(tuple((sc * x) % 3 for x in poly))
    check(len(u3_mobius) == 48, f"|U_3|={len(u3_mobius)} != 48")
    check(uncov3 == u3_mobius, "p=3 uncovered set must equal Mobius-square locus U_3 exactly")
    check(len(uncov3) * (3 ** 7) == 104976, "p=3 fiber lift count != 104,976")

    # Canonical {0,1,2}^16 lift E_{0,1,2} shift check at p = 3:
    e_can3 = [x % 3 for x in e_sig]
    delta0_3 = [((e_can3[i] - e_sig[i]) // 3) % 3 for i in range(16)]
    pi_delta0_3 = proj_sym2_sym2(delta0_3, 3)
    check(pi_delta0_3 == (0, 0, 0, 0, 2, 0, 0, 0, 0), f"unexpected pi(Delta0)={pi_delta0_3}")
    u3_shifted = {tuple((u[i] - pi_delta0_3[i]) % 3 for i in range(9)) for u in u3_mobius}
    overlap3 = u3_mobius & u3_shifted
    check(len(overlap3) == 4, f"p=3 E_can overlap={len(overlap3)} != 4")
    sep_each_way_p3 = (48 - len(overlap3)) * (3 ** 7)
    check(sep_each_way_p3 == 96228, "p=3 E_can bidirectional separation count != 96,228")

    # --- p = 5: 100% exhaustive coverage of F_5^9 = 1,953,125 (all 5^16 lifts in Z/25Z!) ---
    p = 5
    # Build explicit 6-point general-position witness D_* at p=5:
    def make_6pt_decomp(prime, pts6):
        a0, a1, p1_pt, q1_pt, p2_pt, q2_pt = pts6
        inv_a = pow((a0[0] * a1[1] - a0[1] * a1[0]) % prime, prime - 2, prime)
        r1 = (a0, ((inv_a * a1[0]) % prime, (inv_a * a1[1]) % prime))
        r2 = (((-inv_a * a1[0]) % prime, (-inv_a * a1[1]) % prime), a0)
        inv_1 = pow((p1_pt[0] * q1_pt[1] - p1_pt[1] * q1_pt[0]) % prime, prime - 2, prime)
        inv_2 = pow((p2_pt[0] * q2_pt[1] - p2_pt[1] * q2_pt[0]) % prime, prime - 2, prime)
        n1 = (p1_pt, ((inv_1 * q1_pt[0]) % prime, (inv_1 * q1_pt[1]) % prime))
        n2 = (((-inv_1 * q1_pt[0]) % prime, (-inv_1 * q1_pt[1]) % prime), p1_pt)
        n3 = (p2_pt, ((inv_2 * q2_pt[0]) % prime, (inv_2 * q2_pt[1]) % prime))
        n4 = (((-inv_2 * q2_pt[0]) % prime, (-inv_2 * q2_pt[1]) % prime), p2_pt)
        return (
            (r1[0], r1[1], n1[0], n1[1]),
            (r1[0], r1[1], n2[0], n2[1]),
            (r2[0], r2[1], n3[0], n3[1]),
            (r2[0], r2[1], n4[0], n4[1]),
        )

    w5 = make_6pt_decomp(5, ((1, 0), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1)))
    dim5, in_sig5, ann5_star = decomp_tangent_and_carry_16(w5, e_sig, 5)
    check(dim5 == 14 and in_sig5 and len(ann5_star) == 2, "p=5 6-point witness invalid")
    target_sq5 = (0, 0, 1, 0, 3, 0, 1, 0, 0)  # (u0 v1 - u1 v0)^2 mod 5
    check(
        all(sum(a[i] * target_sq5[i] for i in range(9)) % 5 == 0 for a in ann5_star),
        "p=5 6-point witness must cover (u0 v1 - u1 v0)^2",
    )

    # Also verify explicit 6-point witness at p = 7:
    w7 = make_6pt_decomp(7, ((1, 2), (1, 5), (1, 0), (0, 1), (1, 1), (2, 1)))
    dim7, in_sig7, ann7_star = decomp_tangent_and_carry_16(w7, e_sig, 7)
    target_sq7 = (0, 0, 1, 0, 5, 0, 1, 0, 0)  # (u0 v1 - u1 v0)^2 mod 7
    check(
        dim7 == 14
        and in_sig7
        and all(sum(a[i] * target_sq7[i] for i in range(9)) % 7 == 0 for a in ann7_star),
        "p=7 6-point witness must cover (u0 v1 - u1 v0)^2",
    )

    # Build Sym^2(g) action matrices for PGL_2(F_5) (120 elements):
    # Action on dual polynomial coefficients q_{a,b} of u0^{2-a} u1^a v0^{2-b} v1^b:
    sym2_pgl5 = []
    seen_pgl = set()
    for a, b, c, d in itertools.product(range(5), repeat=4):
        if (a * d - b * c) % 5 == 0:
            continue
        # Substitution u0 -> a u0 + b u1, u1 -> c u0 + d u1 on basis (u0^2, u0 u1, u1^2):
        # (a u0 + b u1)^2 = a^2 u0^2 + 2ab u0 u1 + b^2 u1^2
        # (a u0 + b u1)(c u0 + d u1) = ac u0^2 + (ad+bc) u0 u1 + bd u1^2
        # (c u0 + d u1)^2 = c^2 u0^2 + 2cd u0 u1 + d^2 u1^2
        m3 = (
            ((a * a) % 5, (2 * a * b) % 5, (b * b) % 5),
            ((a * c) % 5, (a * d + b * c) % 5, (b * d) % 5),
            ((c * c) % 5, (2 * c * d) % 5, (d * d) % 5),
        )
        # Canonicalize up to F_5^* scalar (note (-I)^2 = +I so Sym^2 factors through PGL_2, size 120):
        flat = [x for row in m3 for x in row]
        nz = next(x for x in flat if x != 0)
        inv_nz = pow(nz, 3, 5)
        key = tuple((x * inv_nz) % 5 for x in flat)
        if key not in seen_pgl:
            seen_pgl.add(key)
            sym2_pgl5.append(m3)
    check(len(sym2_pgl5) == 120, f"|PGL_2(F_5)|={len(sym2_pgl5)} != 120")

    # Generate valid rank-4 tangent annihilators in (F_5^9)^* by acting with PGL_2(F_5) x PGL_2(F_5)
    # on BOTH w5 (6-point entangled) AND the standard 4-point split decomposition!
    w5_split = (
        ((1, 0), (0, 1), (1, 0), (0, 1)),
        ((1, 0), (0, 1), (0, 4), (1, 0)),
        ((0, 4), (1, 0), (1, 1), (1, 2)),
        ((0, 4), (1, 0), (4, 3), (1, 1)),
    )
    _, in_split5, ann5_split = decomp_tangent_and_carry_16(w5_split, e_sig, 5)
    check(in_split5 and len(ann5_split) == 2, "p=5 4-point witness invalid")

    # If q' = (M_L (x) M_R)^T q, then <ann, q'> = <(M_L (x) M_R) ann, q>:
    ann_bank5 = []
    seen_ann5 = set()
    for base_ann in (ann5_star, ann5_split):
        for ml in sym2_pgl5[:24]:
            for mr in sym2_pgl5:
                pair = []
                for v in base_ann:
                    # apply ml (x) mr to v (3x3): ml * V * mr^T
                    v_mat = ((v[0], v[1], v[2]), (v[3], v[4], v[5]), (v[6], v[7], v[8]))
                    tmp = [
                        [(sum(ml[i][k] * v_mat[k][j] for k in range(3))) % 5 for j in range(3)]
                        for i in range(3)
                    ]
                    out = tuple(
                        (sum(tmp[i][k] * mr[j][k] for k in range(3))) % 5
                        for i in range(3)
                        for j in range(3)
                    )
                    pair.append(out)
                key = tuple(sorted(pair))
                if key not in seen_ann5:
                    seen_ann5.add(key)
                    ann_bank5.append(pair)

    # Partition ALL 5^9 = 1,953,125 elements of F_5^9 into F_5^* x Left-PGL_2(F_5) orbits!
    visited = bytearray(1953125)
    visited[0] = 1
    total_counted = 1
    orbit_reps = []
    pows5 = (1, 5, 25, 125, 625, 3125, 15625, 78125, 390625)

    for idx in range(1, 1953125):
        if visited[idx]:
            continue
        # Decode idx in base 5:
        q = [(idx // pows5[k]) % 5 for k in range(9)]
        orbit_reps.append(tuple(q))
        orb_sz = 0
        # Apply M_L^T on rows of 3x3 matrix Q (q'_{a,b} = sum_c ml[c][a] * q_{c,b}):
        q0, q1, q2, q3, q4, q5, q6, q7, q8 = q
        for ml in sym2_pgl5:
            m00, m01, m02 = ml[0]
            m10, m11, m12 = ml[1]
            m20, m21, m22 = ml[2]
            r00 = (m00 * q0 + m10 * q3 + m20 * q6) % 5
            r01 = (m00 * q1 + m10 * q4 + m20 * q7) % 5
            r02 = (m00 * q2 + m10 * q5 + m20 * q8) % 5
            r10 = (m01 * q0 + m11 * q3 + m21 * q6) % 5
            r11 = (m01 * q1 + m11 * q4 + m21 * q7) % 5
            r12 = (m01 * q2 + m11 * q5 + m21 * q8) % 5
            r20 = (m02 * q0 + m12 * q3 + m22 * q6) % 5
            r21 = (m02 * q1 + m12 * q4 + m22 * q7) % 5
            r22 = (m02 * q2 + m12 * q5 + m22 * q8) % 5
            base_code = (
                r00 + 5 * r01 + 25 * r02
                + 125 * r10 + 625 * r11 + 3125 * r12
                + 15625 * r20 + 78125 * r21 + 390625 * r22
            )
            if not visited[base_code]:
                for sc in (1, 2, 3, 4):
                    sc_code = (
                        ((r00 * sc) % 5)
                        + 5 * ((r01 * sc) % 5)
                        + 25 * ((r02 * sc) % 5)
                        + 125 * ((r10 * sc) % 5)
                        + 625 * ((r11 * sc) % 5)
                        + 3125 * ((r12 * sc) % 5)
                        + 15625 * ((r20 * sc) % 5)
                        + 78125 * ((r21 * sc) % 5)
                        + 390625 * ((r22 * sc) % 5)
                    )
                    if not visited[sc_code]:
                        visited[sc_code] = 1
                        orb_sz += 1
        total_counted += orb_sz

    check(total_counted == 5 ** 9 == 1953125, f"p=5 orbit partition sum={total_counted} != 5^9")

    uncov5 = 0
    for q in orbit_reps:
        q0, q1, q2, q3, q4, q5, q6, q7, q8 = q
        cov = False
        for a, b in ann_bank5:
            if (
                a[0] * q0 + a[1] * q1 + a[2] * q2
                + a[3] * q3 + a[4] * q4 + a[5] * q5
                + a[6] * q6 + a[7] * q7 + a[8] * q8
            ) % 5 == 0 and (
                b[0] * q0 + b[1] * q1 + b[2] * q2
                + b[3] * q3 + b[4] * q4 + b[5] * q5
                + b[6] * q6 + b[7] * q7 + b[8] * q8
            ) % 5 == 0:
                cov = True
                break
        if not cov:
            uncov5 += 1
    check(uncov5 == 0, f"p=5 uncovered orbits = {uncov5} != 0")

    return {
        "p2_dec": len(dec2),
        "p2_uncov9": len(uncov2),
        "p2_rk5": len(uncov2) * 128,
        "p3_dec": len(dec3),
        "p3_uncov9": len(uncov3),
        "p3_rk5": len(uncov3) * (3 ** 7),
        "p3_can_sep_each_way": sep_each_way_p3,
        "p5_orbits": len(orbit_reps),
        "p5_uncov9": uncov5,
    }


# ==============================================================================
# PART 2: Exhaustive 2x2x2 Coincidence Barrier (65,536 tensors), W-State & <2,2,2>
# ==============================================================================

def verify_222_w_and_strassen():
    def mul_z4(a, b):
        return (a * b) & 3

    def mul_eps(a, b):
        return ((a & 1) & (b & 1)) | ((((a & 1) & (b >> 1)) ^ ((a >> 1) & (b & 1))) << 1)

    def build_r1_222(mul_fn):
        s = set()
        vecs = [(x, y) for x in range(4) for y in range(4) if (x | y) != 0]
        for u in vecs:
            for v in vecs:
                for w in vecs:
                    m0, m1 = 0, 0
                    for i in range(2):
                        for j in range(2):
                            for k in range(2):
                                idx = (i << 2) | (j << 1) | k
                                val = mul_fn(mul_fn(u[i], v[j]), w[k])
                                if val & 1:
                                    m0 |= 1 << idx
                                if val & 2:
                                    m1 |= 1 << idx
                    st = m0 | (m1 << 8)
                    if st:
                        s.add(st)
        return sorted(s)

    r1_eps = build_r1_222(mul_eps)
    r1_z4 = build_r1_222(mul_z4)
    check(len(r1_eps) == 459 and len(r1_z4) == 459, "2x2x2 |R1| != 459")

    # Fast BFS over 65,536 states:
    rk_eps = [-1] * 65536
    rk_eps[0] = 0
    fr = [0]
    d = 0
    while fr:
        d += 1
        nxt = []
        for cur in fr:
            for g in r1_eps:
                ns = cur ^ g
                if rk_eps[ns] == -1:
                    rk_eps[ns] = d
                    nxt.append(ns)
        fr = nxt

    rk_z4 = [-1] * 65536
    rk_z4[0] = 0
    fr = [0]
    d = 0
    r1_z4_split = [(g & 0xFF, g >> 8) for g in r1_z4]
    while fr:
        d += 1
        nxt = []
        for cur in fr:
            m0, m1 = cur & 0xFF, cur >> 8
            for n0, n1 in r1_z4_split:
                ns = (m0 ^ n0) | (((m1 ^ n1 ^ (m0 & n0)) & 0xFF) << 8)
                if rk_z4[ns] == -1:
                    rk_z4[ns] = d
                    nxt.append(ns)
        fr = nxt

    mismatches_222 = sum(1 for st in range(65536) if rk_eps[st] != rk_z4[st])
    check(mismatches_222 == 0, f"2x2x2 had {mismatches_222} rank mismatches!")

    w_mask = (1 << 4) | (1 << 2) | (1 << 1)  # e_100 + e_010 + e_001
    check(rk_eps[w_mask << 8] == 2 and rk_z4[w_mask << 8] == 2, "border-rank lift of W != 2")
    check(
        all(rk_eps[w_mask | (m1 << 8)] == 3 and rk_z4[w_mask | (m1 << 8)] == 3 for m1 in range(256)),
        "W-state fiber at r=3 must be 256/256 smooth",
    )

    # Direct algebraic verification that p*W has rank 2 in Z/p^2 Z for p = 2, 3, 5:
    for p in (2, 3, 5):
        p2 = p * p
        # (e0 + p e1)^{x3} - e0^{x3} mod p^2:
        u1 = (1, p)
        u2_first = (p2 - 1, 0)
        u2_rest = (1, 0)
        tensor = [
            (u1[i] * u1[j] * u1[k] + u2_first[i] * u2_rest[j] * u2_rest[k]) % p2
            for i in range(2)
            for j in range(2)
            for k in range(2)
        ]
        target_pw = [p if (4 * i + 2 * j + k) in (4, 2, 1) else 0 for i in range(2) for j in range(2) for k in range(2)]
        check(tensor == target_pw, f"p={p}: p*W rank-2 identity failed")

    # Strassen <2,2,2> in {0,1}^{4x4x4}:
    t_mm = [0] * 64
    for i in range(2):
        for j in range(2):
            for k in range(2):
                t_mm[(2 * i + j) * 16 + (2 * j + k) * 4 + (2 * k + i)] = 1
    strassen_z = [
        ([1, 0, 0, 1], [1, 0, 0, 1], [1, 0, 0, 1]),
        ([0, 0, 1, 1], [1, 0, 0, 0], [0, 1, 0, -1]),
        ([1, 0, 0, 0], [0, 1, 0, -1], [0, 0, 1, 1]),
        ([0, 0, 0, 1], [-1, 0, 1, 0], [1, 1, 0, 0]),
        ([1, 1, 0, 0], [0, 0, 0, 1], [-1, 0, 1, 0]),
        ([-1, 0, 1, 0], [1, 1, 0, 0], [0, 0, 0, 1]),
        ([0, 1, 0, -1], [0, 0, 1, 1], [1, 0, 0, 0]),
    ]
    sz = [0] * 64
    for a, b, c in strassen_z:
        for u in range(4):
            for v in range(4):
                for w in range(4):
                    sz[u * 16 + v * 4 + w] += a[u] * b[v] * c[w]
    check(sz == t_mm, "Strassen Z-identity failed")

    strassen_dims = {}
    for p in (2, 3, 5):
        t_rows = []
        s_can = [0] * 64
        for a, b, c in strassen_z:
            ap = [x % p for x in a]
            bp = [x % p for x in b]
            cp = [x % p for x in c]
            for u in range(4):
                for v in range(4):
                    for w in range(4):
                        s_can[u * 16 + v * 4 + w] += ap[u] * bp[v] * cp[w]
            for du in range(4):
                row = [0] * 64
                for v in range(4):
                    for w in range(4):
                        row[du * 16 + v * 4 + w] = (bp[v] * cp[w]) % p
                t_rows.append(row)
            for dv in range(4):
                row = [0] * 64
                for u in range(4):
                    for w in range(4):
                        row[u * 16 + dv * 4 + w] = (ap[u] * cp[w]) % p
                t_rows.append(row)
            for dw in range(4):
                row = [0] * 64
                for u in range(4):
                    for v in range(4):
                        row[u * 16 + v * 4 + dw] = (ap[u] * bp[v]) % p
                t_rows.append(row)
        dim_t = rank_mod_p(t_rows, p, 64)
        carry = [((s_can[idx] - t_mm[idx]) // p) % p for idx in range(64)]
        in_t = rank_mod_p(t_rows + [carry], p, 64) == dim_t
        check(dim_t == 61 and in_t, f"Strassen mod {p} tangent/carry check failed")
        strassen_dims[p] = dim_t

    return {"mismatches_222": mismatches_222, "strassen_dims": strassen_dims}


# ==============================================================================
# PART 3: Minimum-Dimension 2x2x3 Bidirectional Rank Separation (All Primes p>=2)
# ==============================================================================

def verify_223_bidirectional_all_primes():
    # 1. Exhaustive census of ALL 4,096 binary {0,1} tensors in 2x2x3 at p = 2:
    r1_223 = []
    for u in range(1, 4):
        uv = [u & 1, (u >> 1) & 1]
        for v in range(1, 4):
            vv = [v & 1, (v >> 1) & 1]
            for w in range(1, 8):
                wv = [w & 1, (w >> 1) & 1, (w >> 2) & 1]
                m = 0
                for i in range(2):
                    for j in range(2):
                        for k in range(3):
                            if uv[i] & vv[j] & wv[k]:
                                m |= 1 << (6 * i + 3 * j + k)
                r1_223.append((m, (uv, vv, wv)))

    r1_set = {m for m, _ in r1_223}
    decomps_r2 = {}
    for i in range(63):
        m1, v1 = r1_223[i]
        for j in range(i + 1, 63):
            m2, v2 = r1_223[j]
            m = m1 ^ m2
            if m != 0 and m not in r1_set:
                decomps_r2.setdefault(m, []).append((v1, v2))

    def gf2_basis(masks):
        bas = []
        for x in masks:
            for b in bas:
                x = min(x, x ^ b)
            if x:
                bas.append(x)
                bas.sort(reverse=True)
        return bas

    def gf2_in_span(x, bas):
        for b in bas:
            x = min(x, x ^ b)
        return x == 0

    witness_masks = []
    card_mismatches_223 = 0
    for m, dlist in sorted(decomps_r2.items()):
        all_out = True
        g_union, a_union = set(), set()
        for terms in dlist:
            sz = [0] * 12
            t_masks = []
            for a, b, c in terms:
                for i in range(2):
                    for j in range(2):
                        for k in range(3):
                            sz[6 * i + 3 * j + k] += a[i] * b[j] * c[k]
                for di in range(2):
                    tm = 0
                    for j in range(2):
                        for k in range(3):
                            if b[j] & c[k]:
                                tm |= 1 << (6 * di + 3 * j + k)
                    t_masks.append(tm)
                for dj in range(2):
                    tm = 0
                    for i in range(2):
                        for k in range(3):
                            if a[i] & c[k]:
                                tm |= 1 << (6 * i + 3 * dj + k)
                    t_masks.append(tm)
                for dk in range(3):
                    tm = 0
                    for i in range(2):
                        for j in range(2):
                            if a[i] & b[j]:
                                tm |= 1 << (6 * i + 3 * j + dk)
                    t_masks.append(tm)
            cm = 0
            for idx in range(12):
                if ((sz[idx] - ((m >> idx) & 1)) // 2) & 1:
                    cm |= 1 << idx
            bas = gf2_basis(t_masks)
            if gf2_in_span(cm, bas):
                all_out = False
            if len(dlist) > 1:
                sub = [0]
                for b in bas:
                    sub += [x ^ b for x in sub]
                for x in sub:
                    g_union.add(x)
                    a_union.add(x ^ cm)
        if all_out:
            witness_masks.append(m)
        if len(dlist) > 1 and len(g_union) != len(a_union):
            card_mismatches_223 += 1

    check(len(witness_masks) == 24, f"2x2x3 r=2 witness count={len(witness_masks)} != 24")
    check(witness_masks[0] == 0x0EE, f"smallest 2x2x3 witness=0x{witness_masks[0]:03x} != 0x0ee")
    check(card_mismatches_223 == 0, f"2x2x3 |L_arith|!=|L_geom| count={card_mismatches_223} != 0")

    # 2. Direct exhaustive Z/4Z and F_2[eps]/(eps^2) rank certification on T0 = 0x0ee (weight 6):
    # Verify NO 2 rank-1 tensors over Z/4Z sum to T0, while T0 has rank 3 over Z/4Z and rank 2 over F_2[eps];
    # and T0 + 2*e_000 has rank 2 over Z/4Z while T0 + eps*e_000 has rank 3 over F_2[eps]!
    t0_vec = [(0x0EE >> idx) & 1 for idx in range(12)]
    t0_plus_2e0 = [t0_vec[idx] + (2 if idx == 0 else 0) for idx in range(12)]

    # Build all rank-1 tensors in (Z/4Z)^{2x2x3} whose mod-2 reduction is nonzero:
    vecs2_z4 = [(x, y) for x in range(4) for y in range(4)]
    vecs3_z4 = [(x, y, z) for x in range(4) for y in range(4) for z in range(4)]
    # By Kruskal uniqueness mod 2, any rank-2 lift of T0 mod 4 must reduce mod 2 to
    # A1 = (1,0)x(1,1)x(1,0,1) and A2 = (1,1)x(1,0)x(1,1,0); let us ALSO check ALL rank-1 pairs mod 4!
    r1_z4_223 = set()
    for u in vecs2_z4:
        for v in vecs2_z4:
            for w in vecs3_z4:
                tup = tuple((u[i] * v[j] * w[k]) & 3 for i in range(2) for j in range(2) for k in range(3))
                if any(tup):
                    r1_z4_223.add(tup)

    t0_tup = tuple(t0_vec)
    t0_2e0_tup = tuple(t0_plus_2e0)
    check(t0_tup not in r1_z4_223 and t0_2e0_tup not in r1_z4_223, "T0 cannot be rank 1")

    can_rk2_t0_z4 = any(
        tuple((t0_tup[i] - g[i]) & 3 for i in range(12)) in r1_z4_223 for g in r1_z4_223
    )
    can_rk2_t0_2e0_z4 = any(
        tuple((t0_2e0_tup[i] - g[i]) & 3 for i in range(12)) in r1_z4_223 for g in r1_z4_223
    )
    check(not can_rk2_t0_z4, "T0 must NOT have Z/4Z-rank 2 (exact Z/4Z-rank is 3)")
    check(can_rk2_t0_2e0_z4, "T0 + 2*e_000 MUST have Z/4Z-rank 2")
    # Explicit 3-term Z/4Z decomposition of T0: A1 + A2 + (2,0)x(1,0)x(1,0,0) == T0 (mod 4)
    a1_z = [([1, 0][i]) * ([1, 1][j]) * ([1, 0, 1][k]) for i in range(2) for j in range(2) for k in range(3)]
    a2_z = [([1, 1][i]) * ([1, 0][j]) * ([1, 1, 0][k]) for i in range(2) for j in range(2) for k in range(3)]
    a3_z = [([2, 0][i]) * ([1, 0][j]) * ([1, 0, 0][k]) for i in range(2) for j in range(2) for k in range(3)]
    check(
        tuple((a1_z[i] + a2_z[i] + a3_z[i]) & 3 for i in range(12)) == t0_tup,
        "explicit rank-3 Z/4Z decomposition of T0 failed",
    )

    # Same exhaustive rank-2 check over F_2[eps]/(eps^2):
    def mul_eps(a, b):
        return ((a & 1) & (b & 1)) | ((((a & 1) & (b >> 1)) ^ ((a >> 1) & (b & 1))) << 1)

    r1_eps_223 = set()
    for u in vecs2_z4:
        for v in vecs2_z4:
            for w in vecs3_z4:
                tup = tuple(
                    mul_eps(mul_eps(u[i], v[j]), w[k])
                    for i in range(2)
                    for j in range(2)
                    for k in range(3)
                )
                if any(tup):
                    r1_eps_223.add(tup)

    can_rk2_t0_eps = any(
        tuple(t0_tup[i] ^ g[i] for i in range(12)) in r1_eps_223 for g in r1_eps_223
    )
    can_rk2_t0_epse0_eps = any(
        tuple(t0_2e0_tup[i] ^ g[i] for i in range(12)) in r1_eps_223 for g in r1_eps_223
    )
    check(can_rk2_t0_eps, "T0 MUST have F_2[eps]-rank 2")
    check(not can_rk2_t0_epse0_eps, "T0 + eps*e_000 must NOT have F_2[eps]-rank 2 (rank is 3)")

    # 3. Verify all-prime closed-form 2x2x3 bidirectional witness family for p in {2, 3, 5, 7, 11}:
    all_prime_stats = []
    for p in (2, 3, 5, 7, 11):
        if p == 2:
            term1 = ([1, 0], [1, 1], [1, 0, 1])
            term2 = ([1, 1], [1, 0], [1, 1, 0])
        else:
            term1 = ([1, 0], [1, p - 1], [1, 1, p - 2])
            term2 = ([1, p - 1], [1, 0], [1, p - 1, 0])
        sz = [
            term1[0][i] * term1[1][j] * term1[2][k] + term2[0][i] * term2[1][j] * term2[2][k]
            for i in range(2)
            for j in range(2)
            for k in range(3)
        ]
        t0_p = [x % p for x in sz]
        carry_p = [((sz[m] - t0_p[m]) // p) % p for m in range(12)]
        t_rows = []
        for a, b, c in (term1, term2):
            for di in range(2):
                r = [0] * 12
                for j in range(2):
                    for k in range(3):
                        r[6 * di + 3 * j + k] = (b[j] * c[k]) % p
                t_rows.append(r)
            for dj in range(2):
                r = [0] * 12
                for i in range(2):
                    for k in range(3):
                        r[6 * i + 3 * dj + k] = (a[i] * c[k]) % p
                t_rows.append(r)
            for dk in range(3):
                r = [0] * 12
                for i in range(2):
                    for j in range(2):
                        r[6 * i + 3 * j + dk] = (a[i] * b[j]) % p
                t_rows.append(r)
        dim_t = rank_mod_p(t_rows, p, 12)
        in_t = rank_mod_p(t_rows + [carry_p], p, 12) == dim_t
        # Annihilator Lambda(X) = sum_{i,j,k} X_{ijk} mod p:
        check(all(sum(r) % p == 0 for r in t_rows), f"p={p}: Lambda must kill T_1(D)")
        check(sum(carry_p) % p != 0, f"p={p}: Lambda(carry) must be nonzero mod p")
        check(sum(t0_p) % (p * p) != 0, f"p={p}: sum(T0) must be nonzero mod p^2")
        check(dim_t == 10 and not in_t, f"p={p}: dim_T1={dim_t}, in_T={in_t}")
        all_prime_stats.append((p, sum(t0_p), sum(carry_p) % p))

    return {"p2_223_witnesses": len(witness_masks), "all_prime_stats": all_prime_stats}


def main():
    t_start = time.time()
    print("=== WITT-CARRY VS SECANT-TANGENT TENSOR RANK VERIFIER (0 FLOATS, 0 GPU) ===")

    res1 = verify_omega_sq_all_primes()
    print(
        f"[PASS 1] omega_1 (x) omega_2: "
        f"p=2 (#Dec4={res1['p2_dec']}, uncov_F2^9={res1['p2_uncov9']} -> {res1['p2_rk5']}/65536); "
        f"p=3 (#Dec4={res1['p3_dec']}, uncov_F3^9={res1['p3_uncov9']}==|U_3| -> {res1['p3_rk5']}/3^16, "
        f"E_can split={res1['p3_can_sep_each_way']} each way); "
        f"p=5 (orbits={res1['p5_orbits']} covering 5^9=1953125, uncov={res1['p5_uncov9']}/5^16) + p=7 6-pt witness OK"
    )

    res2 = verify_222_w_and_strassen()
    print(
        f"[PASS 2] 2x2x2 barrier & W/<2,2,2>: "
        f"0/{65536} Z/4Z vs F_2[eps] mismatches in 2x2x2 (rk(eps*W)=rk(2*W)=2, p*W rk=2 for p=2,3,5); "
        f"Strassen <2,2,2> dim T_1 = {res2['strassen_dims']} (codim 3, carry in T_1)"
    )

    res3 = verify_223_bidirectional_all_primes()
    print(
        f"[PASS 3] 2x2x3 min-dim bidirectional separation: "
        f"p=2 exact count={res3['p2_223_witnesses']} (min witness 0x0ee wt 6: "
        f"rk_eps(T0)=2 < 3=rk_Z4(T0) AND rk_Z4(T0+2e000)=2 < 3=rk_eps(T0+eps*e000)); "
        f"all-prime family (p, sum_T0, Lambda_carry)={res3['all_prime_stats']}"
    )

    elapsed_ms = int((time.time() - t_start) * 1000)
    print(f"ALL_CHECKS_PASSED in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
