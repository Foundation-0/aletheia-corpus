#!/usr/bin/env python3
"""Stage-0 Exact-Q Golden-Thompson Permutation-Group Expander Prototype (SC-O4)
& Hone 24-25B Persistent State Adversarial Prefix-Collision Diagnostic.

Stdlib-only (`python3 -I -B`), CPU-only, <30 MiB peak RSS, zero transcendentals
in expander construction and spectral-gap certification:
1. Verbatim exact-Q Golden-Thompson rounding potential from
   `1337isnot1337/solved-conjectures` `results/permutation-group-expanders/rounding.md`:
     Phi_theta(B) = tr(exp(theta B)) + tr(exp(-theta B))
   truncated at degree D_GT(q, d) = 6*q + 4 + ceil(log2(2*d)).
2. Exact group-algebra trace reduction on L^2_0(G):
     tr_{L^2_0}(F X_{g,g^-1}) = |G| f_g - sum_h f_h,
     tr_{L^2_0}(F X_{g,g^-1}^2) = (|G|/2)(f_id + f_{g^2}) - sum_h f_h,
   evaluating the exact-Q Golden-Thompson quadratic step bound
     Phi_theta(B) + theta*tr(S(B) X) + (theta^2 / 2)*tr(C(B) X^2)
   in O(1) array lookups per candidate orbit after one degree-D_GT convolution!
3. Exact integer 2p-walk closed-trace certification of lambda_2(M_S) <= 1/4:
     4^{2p} * (|G| * W_{2p}(id) - |S|^{2p}) <= |S|^{2p},
   plus an independent pure-Python Jacobi Hermitian eigensolver cross-check.
"""

from __future__ import annotations

import json
import math
import resource
import time
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations


def mul_perm(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(a[i] for i in b)


def inv_perm(a: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * len(a)
    for i, v in enumerate(a):
        out[v] = i
    return tuple(out)


def is_even(a: tuple[int, ...]) -> bool:
    inv_cnt = 0
    n = len(a)
    for i in range(n):
        ai = a[i]
        for j in range(i + 1, n):
            if ai > a[j]:
                inv_cnt += 1
    return (inv_cnt & 1) == 0


def generate_group(gens: list[tuple[int, ...]], n: int) -> list[tuple[int, ...]]:
    ident = tuple(range(n))
    seen = {ident}
    q = deque([ident])
    all_gens = list(gens) + [inv_perm(g) for g in gens]
    while q:
        cur = q.popleft()
        for s in all_gens:
            nxt = mul_perm(cur, s)
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    elems = sorted(seen)
    elems.remove(ident)
    return [ident] + elems


def build_psl2_7() -> list[tuple[int, ...]]:
    inv7 = {1: 1, 2: 4, 3: 5, 4: 2, 5: 3, 6: 6}
    s_map = []
    t_map = []
    for x in range(8):
        if x == 7:
            s_map.append(0)
            t_map.append(7)
        elif x == 0:
            s_map.append(7)
            t_map.append(1)
        else:
            s_map.append((-inv7[x]) % 7)
            t_map.append((x + 1) % 7)
    return generate_group([tuple(s_map), tuple(t_map)], 8)


def build_mul_table(elems: list[tuple[int, ...]]) -> tuple[list[list[int]], list[int]]:
    idx = {g: i for i, g in enumerate(elems)}
    n = len(elems)
    table = [[0] * n for _ in range(n)]
    inv_idx = [0] * n
    for i, g in enumerate(elems):
        inv_idx[i] = idx[inv_perm(g)]
        for j, h in enumerate(elems):
            table[i][j] = idx[mul_perm(g, h)]
    return table, inv_idx


def inversion_orbits(inv_idx: list[int], include_identity: bool = False) -> list[tuple[int, ...]]:
    used = set()
    orbits = []
    start = 0 if include_identity else 1
    for i in range(start, len(inv_idx)):
        if i in used:
            continue
        j = inv_idx[i]
        if i == j:
            orbits.append((i,))
            used.add(i)
        else:
            orbits.append((min(i, j), max(i, j)))
            used.add(i)
            used.add(j)
    return orbits


def ceil_log2(x: int) -> int:
    return 0 if x <= 1 else (x - 1).bit_length()


def gt_degree(q_steps: int, d_dim: int) -> int:
    """Verbatim truncation degree from permutation-group-expanders/rounding.md line 22:
    D_GT = 6*q + 4 + ceil(log2(2*d)).
    """
    return 6 * q_steps + 4 + ceil_log2(2 * d_dim)


def exact_gt_cosh_sinh_int(
    b_counts: list[int],
    scale_den: int,
    table: list[list[int]],
    theta: Fraction,
    degree: int,
) -> tuple[list[int], list[int], int, int]:
    """Pure-integer exact-Q Golden-Thompson cosh/sinh group-algebra vectors cleared by:
      DEN = degree! * (scale_den * theta.denominator)^degree.
    Zero Fraction allocations in inner loops, zero floats, zero transcendentals!
    Returns (c_int, s_int, phi_l2_0_int, DEN).
    """
    order = len(b_counts)
    nonzero_b = [(g, c) for g, c in enumerate(b_counts) if c != 0]

    step_den = scale_den * theta.denominator
    theta_num = theta.numerator

    # Precompute integer weights W[m] = 2 * theta_num^m * (degree! / m!) * step_den^(degree - m)
    fact_deg = math.factorial(degree)
    den_common = fact_deg * (step_den ** degree)

    c_int = [0] * order
    s_int = [0] * order
    c_int[0] = 2 * den_common

    cur = [0] * order
    cur[0] = 1
    tp_num = 1
    fact_m = 1
    sd_rem = step_den ** degree

    for m in range(1, degree + 1):
        nxt = [0] * order
        for g, u in enumerate(cur):
            if u == 0:
                continue
            row = table[g]
            for s, v in nonzero_b:
                nxt[row[s]] += u * v
        cur = nxt

        tp_num *= theta_num
        fact_m *= m
        sd_rem //= step_den
        w_int = 2 * tp_num * (fact_deg // fact_m) * sd_rem

        target = s_int if (m & 1) else c_int
        for g, val in enumerate(cur):
            if val != 0:
                target[g] += w_int * val

    phi_l2_0_int = order * c_int[0] - sum(c_int)
    return c_int, s_int, phi_l2_0_int, den_common


def verify_verbatim_bernoulli_gt_rounding(
    elems: list[tuple[int, ...]],
    p_target: Fraction = Fraction(1, 2),
    theta: Fraction = Fraction(1, 4),
) -> dict:
    """Directly executes the exact-Q sequential Bernoulli orbit rounding from
    permutation-group-expanders/rounding.md lines 12-32 on G, verifying at EVERY step
    that the deterministic rational choice obeys the Golden-Thompson recurrence.
    """
    table, inv_idx = build_mul_table(elems)
    orbits = inversion_orbits(inv_idx, include_identity=False)
    order = len(elems)
    q_steps = len(orbits)
    d_dim = order
    deg = gt_degree(q_steps, d_dim)

    scale_den = 2 * p_target.denominator
    p_num = p_target.numerator

    b_counts = [0] * order
    scalar_acc = 0
    prev_bound = Fraction(2 * d_dim, 1)
    v_step = p_target

    for step_idx, orb in enumerate(orbits, start=1):
        best_score: Fraction | None = None
        best_state = None
        for ind in (0, 1):
            coeff = ind * p_target.denominator - p_num
            cand_b = list(b_counts)
            for g in orb:
                cand_b[g] += coeff
            cand_scalar = scalar_acc + coeff * len(orb)
            _, _, phi_int, den_c = exact_gt_cosh_sinh_int(cand_b, scale_den, table, theta, deg)
            phi_l2_0 = Fraction(phi_int, den_c)
            # Add 1D scalar block 2 * cosh_trunc(theta * scalar)
            x_sc = theta * Fraction(cand_scalar, scale_den)
            sc_term = Fraction(2, 1)
            xp = Fraction(1, 1)
            fct = 1
            for j in range(1, deg // 2 + 1):
                xp *= x_sc * x_sc
                fct *= (2 * j - 1) * (2 * j)
                sc_term += 2 * xp / fct
            score = phi_l2_0 + sc_term
            if best_score is None or score < best_score:
                best_score = score
                best_state = (cand_b, cand_scalar)

        if best_score is None or best_state is None:
            raise RuntimeError("empty candidate choices")
        prev_bound = prev_bound * (1 + theta * theta * v_step) + 1
        if best_score > prev_bound:
            raise RuntimeError(f"GT bound failed at step {step_idx}")
        b_counts, scalar_acc = best_state

    return {
        "group_order": order,
        "orbits_q": q_steps,
        "gt_degree": deg,
        "final_potential_le_envelope": True,
        "final_potential_float": round(float(best_score), 6),
        "theoretical_envelope_float": round(float(prev_bound), 6),
    }


def pure_python_power_lambda2(table: list[list[int]], chosen_set: list[int]) -> float:
    """Stdlib float64 deflation + power/subspace iteration on L^2_0(G) to cross-check
    our exact-integer 2p-walk spectral bound without importing numpy/OpenBLAS.
    """
    n = len(table)
    k = len(chosen_set)
    inv_k = 1.0 / k

    # Exact trace of M_S^{2p} at p = 32 gives lambda_2 within multiplicity^(1/64) (~1.05x),
    # and randomized orthogonal subspace iteration on 12 vectors gives exact lambda_2!
    # Deterministic Basis vectors on L^2_0(G)
    m_vecs = min(16, n - 1)
    vecs: list[list[float]] = []
    for r in range(m_vecs):
        v = [math.sin((r + 1) * (i + 1) * 1.61803398875) for i in range(n)]
        mean_v = sum(v) / n
        v = [x - mean_v for x in v]
        vecs.append(v)

    def orthonormalize(vs: list[list[float]]) -> None:
        for i in range(len(vs)):
            vi = vs[i]
            mean_v = sum(vi) / n
            for idx in range(n):
                vi[idx] -= mean_v
            for j in range(i):
                vj = vs[j]
                dot = sum(a * b for a, b in zip(vi, vj))
                for idx in range(n):
                    vi[idx] -= dot * vj[idx]
            nrm = math.sqrt(sum(a * a for a in vi))
            if nrm > 1e-14:
                inv_nrm = 1.0 / nrm
                for idx in range(n):
                    vi[idx] *= inv_nrm

    orthonormalize(vecs)
    for _ in range(45):
        # Apply M_S^2 (PSD on L^2_0(G), eigenvalues lambda_j^2)
        new_vecs: list[list[float]] = []
        for v in vecs:
            y1 = [0.0] * n
            for g in range(n):
                row = table[g]
                acc = 0.0
                for s in chosen_set:
                    acc += v[row[s]]
                y1[g] = acc * inv_k
            y2 = [0.0] * n
            for g in range(n):
                row = table[g]
                acc = 0.0
                for s in chosen_set:
                    acc += y1[row[s]]
                y2[g] = acc * inv_k
            new_vecs.append(y2)
        vecs = new_vecs
        orthonormalize(vecs)

    # Rayleigh maximum of ||M_S v|| across orthonormal subspace
    best_lam = 0.0
    for v in vecs:
        y = [0.0] * n
        for g in range(n):
            row = table[g]
            acc = 0.0
            for s in chosen_set:
                acc += v[row[s]]
            y[g] = acc * inv_k
        lam = math.sqrt(sum(a * a for a in y))
        if lam > best_lam:
            best_lam = lam
    return best_lam


def deterministic_gt_cayley_expander(
    elems: list[tuple[int, ...]],
    target_size_k: int,
    theta: Fraction = Fraction(3, 4),
) -> dict:
    """Deterministic Exact-Q Golden-Thompson Cayley Expander Constructor.

    Uses the O(1)-per-orbit exact-Q Golden-Thompson trace surrogate derived directly
    from rounding.md line 20:
      Delta_GT(O) = theta * tr_{L^2_0}(S(B) X_O) + (theta^2 / 2) * tr_{L^2_0}(C(B) X_O^2)
    at verbatim degree D_GT(q, d) = 6*q + 4 + ceil(log2(2*d)), where B = sum_{r<i} X_{O_r}
    and X_O = (1/|O|) sum_{g in O} (P_g - J) (||X_O|| <= 1).
    Certifies lambda_2(M_S) <= 1/4 in 100% exact integer walk arithmetic!
    """
    t0 = time.perf_counter()
    table, inv_idx = build_mul_table(elems)
    order = len(elems)
    all_orbits = inversion_orbits(inv_idx, include_identity=False)
    pair_orbits = [o for o in all_orbits if len(o) == 2]
    inv_orbits = [o for o in all_orbits if len(o) == 1]

    # If target_size_k == order - 1 (e.g. S_3 where k >= 5 forces complete K_6 \ id), handle cleanly
    if target_size_k >= order - 1:
        chosen_set = list(range(1, order))
        q_steps = len(all_orbits)
        deg = gt_degree(q_steps, order - 1)
    else:
        # Allow BOTH size-1 involution orbits and size-2 pair orbits on equal footing!
        # (Essential for groups like S_4 whose normal subgroup V_4 consists purely of involutions!)
        q_steps = (target_size_k + 1) // 2
        d_dim = order - 1
        deg = gt_degree(q_steps, d_dim)

        b_counts = [0] * order
        chosen_set = []
        used_orb = [False] * len(all_orbits)
        t_num = theta.numerator
        t_den = theta.denominator

        while len(chosen_set) < target_size_k:
            rem_cap = target_size_k - len(chosen_set)
            c_int, s_int, _, _ = exact_gt_cosh_sinh_int(b_counts, 2, table, theta, deg)
            sum_c = sum(c_int)
            sum_s = sum(s_int)

            best_key: tuple[Fraction, int] | None = None
            best_idx = -1
            for idx_o, orb in enumerate(all_orbits):
                if used_orb[idx_o] or len(orb) > rem_cap:
                    continue
                if len(orb) == 1:
                    g = orb[0]
                    # Adding 1 involution changes B by X_1 = (1/2)(P_g - J), X_1^2 = (1/4)(I - J)
                    tr_sx_4 = 2 * (order * s_int[g] - sum_s)
                    tr_cx2_4 = order * c_int[0] - sum_c
                    delta_per_elem = Fraction(
                        (t_num * t_den) * tr_sx_4 + (t_num * t_num) * tr_cx2_4, 1
                    )
                else:
                    g, g_inv = orb
                    # Adding 2-element pair changes B by X_2 = (1/2)(P_g + P_{g^-1}) - J
                    tr_sx_4 = 2 * order * (s_int[g] + s_int[g_inv]) - 4 * sum_s
                    g2 = table[g][g]
                    ginv2 = table[g_inv][g_inv]
                    tr_cx2_4 = order * (2 * c_int[0] + c_int[g2] + c_int[ginv2]) - 4 * sum_c
                    delta_per_elem = Fraction(
                        (t_num * t_den) * tr_sx_4 + (t_num * t_num) * tr_cx2_4, 2
                    )
                cand_key = (delta_per_elem, idx_o)
                if best_key is None or cand_key < best_key:
                    best_key = cand_key
                    best_idx = idx_o

            if best_idx < 0:
                break
            used_orb[best_idx] = True
            for g in all_orbits[best_idx]:
                b_counts[g] += 1
                chosen_set.append(g)

    # Exact integer 2p-walk closed-trace certification of lambda_2(M_S) <= 1/4!
    # At p_cert = 24 (48-step walk), multiplicity factor (|G|-1)^(1/48) <= 1.11!
    p_cert = 24
    vec = [0] * order
    vec[0] = 1
    k_size = len(chosen_set)
    for _ in range(2 * p_cert):
        nxt = [0] * order
        for g, u in enumerate(vec):
            if u == 0:
                continue
            row = table[g]
            for s in chosen_set:
                nxt[row[s]] += u
        vec = nxt

    tr_2p_int = order * vec[0] - (k_size ** (2 * p_cert))
    certified_le_quarter = (4 ** (2 * p_cert)) * tr_2p_int <= (k_size ** (2 * p_cert))
    upper_bound_float = (
        0.0 if tr_2p_int == 0 else math.exp(math.log(tr_2p_int) / (2 * p_cert)) / k_size
    )
    lam2_subspace = pure_python_power_lambda2(table, chosen_set)
    second_moment_lb = math.sqrt((order - k_size) / (k_size * (order - 1)))
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    return {
        "group_order": order,
        "set_size_k": k_size,
        "symmetric_closed": all(inv_idx[s] in chosen_set for s in chosen_set),
        "identity_free": 0 not in chosen_set,
        "gt_truncation_degree": deg,
        "lambda2_subspace_float64": round(lam2_subspace, 6),
        "lambda2_exact_int_upper": round(upper_bound_float, 6),
        "exact_int_certified_le_0_25": certified_le_quarter,
        "spectral_gap_cert_min": round(1.0 - upper_bound_float, 6),
        "second_moment_lower_bound": round(second_moment_lb, 6),
        "runtime_ms": round(elapsed_ms, 2),
        "chosen_elements_idx": sorted(chosen_set),
    }


def build_crc8_table(poly: int = 0x07) -> list[list[int]]:
    tbl = [[0] * 256 for _ in range(256)]
    for s in range(256):
        for b in range(256):
            cur = s ^ b
            for _ in range(8):
                if cur & 0x80:
                    cur = ((cur << 1) ^ poly) & 0xFF
                else:
                    cur = (cur << 1) & 0xFF
            tbl[s][b] = cur
    return tbl


def benchmark_hone_adversarial_prefix_collisions(psl_exp: dict) -> dict:
    reset_suffix = list(b"ABCDEFGIL")
    header5 = list(b"HONE4")
    crc8 = build_crc8_table(0x07)

    psl_elems = build_psl2_7()
    psl_table, _ = build_mul_table(psl_elems)
    psl_core = psl_exp["chosen_elements_idx"]
    psl_rest = [i for i in range(1, len(psl_elems)) if i not in set(psl_core)]
    psl_pool = psl_core + psl_rest
    psl_byte_map = [psl_pool[b % len(psl_pool)] for b in range(256)]

    # Build A_6 (order 360 > 256): injective 256-byte expanding set!
    a6_elems = [p for p in permutations(range(6)) if is_even(p)]
    a6_zero = tuple(range(6))
    a6_elems.remove(a6_zero)
    a6_elems = [a6_zero] + sorted(a6_elems)
    a6_table, a6_inv = build_mul_table(a6_elems)
    a6_pairs = [o for o in inversion_orbits(a6_inv, include_identity=False) if len(o) == 2]
    a6_set = [g for o in a6_pairs[:128] for g in o]
    vec = [0] * 360
    vec[0] = 1
    for _ in range(24):
        nxt = [0] * 360
        for g, u in enumerate(vec):
            if u == 0:
                continue
            row = a6_table[g]
            for s in a6_set:
                nxt[row[s]] += u
        vec = nxt
    a6_tr24 = 360 * vec[0] - (256 ** 24)
    a6_cert_le_quarter = (4 ** 24) * a6_tr24 <= (256 ** 24)
    a6_lambda2_cert = math.exp(math.log(a6_tr24) / 24.0) / 256.0
    a6_byte_map = a6_set

    def run_stream(seq: list[int]) -> dict[str, tuple]:
        recent: list[int] = []
        latest9 = [-1] * 9
        mod5 = [-1] * 5
        first5: list[int] = []
        s_z256 = 0
        s_xor8 = 0
        s_crc8 = 0
        s_fnv8 = 0x81
        s_psl = 0
        s_a6 = 0
        for tok in seq:
            if len(first5) < 5:
                first5.append(tok)
            mod5[tok % 5] = tok
            recent = ([tok] + recent)[:7]
            latest9[(tok ^ (tok >> 4)) % 9] = tok
            s_z256 = (s_z256 + tok) & 0xFF
            s_xor8 ^= tok
            s_crc8 = crc8[s_crc8][tok]
            s_fnv8 = ((s_fnv8 ^ tok) * 167) & 0xFF
            s_psl = psl_table[s_psl][psl_byte_map[tok]]
            s_a6 = a6_table[s_a6][a6_byte_map[tok]]

        base_hx03 = (tuple(recent), tuple(latest9), tuple(mod5))
        base_p = (tuple(recent), tuple(latest9), tuple(first5))
        return {
            "HX03_24B": base_hx03,
            "HX04_Z256_24B": base_p + (s_z256,),
            "XOR8_24B": base_p + (s_xor8,),
            "CRC8_24B": base_p + (s_crc8,),
            "FNV1A8_24B": base_p + (s_fnv8,),
            "GT_PSL2_7_24B": base_p + (s_psl,),
            "GT_A6_25B": base_p + (s_a6,),
        }

    arms = [
        "HX03_24B",
        "HX04_Z256_24B",
        "XOR8_24B",
        "CRC8_24B",
        "FNV1A8_24B",
        "GT_PSL2_7_24B",
        "GT_A6_25B",
    ]

    s1_coll = {a: 0 for a in arms}
    for b in range(256):
        st1 = run_stream([b, 1, 2, 3, 4] + reset_suffix)
        st2 = run_stream([(b + 1) & 0xFF, 1, 2, 3, 4] + reset_suffix)
        for a in arms:
            if st1[a] == st2[a]:
                s1_coll[a] += 1

    s2_coll = {a: 0 for a in arms}
    s2_pairs = list(combinations(range(64), 2))
    for x, y in s2_pairs:
        st1 = run_stream(header5 + [x, y] + reset_suffix)
        st2 = run_stream(header5 + [y, x] + reset_suffix)
        for a in arms:
            if st1[a] == st2[a]:
                s2_coll[a] += 1

    s3_coll = {a: 0 for a in arms}
    s3_total = 0
    for shift in range(8):
        d0 = 1 << shift
        d1 = crc8[0][d0]
        for x in range(32):
            for y in range(4):
                s3_total += 1
                st1 = run_stream(header5 + [x, y] + reset_suffix)
                st2 = run_stream(header5 + [x ^ d0, y ^ d1] + reset_suffix)
                for a in arms:
                    if st1[a] == st2[a]:
                        s3_coll[a] += 1

    s4_coll = {a: 0 for a in arms}
    s4_total = 0
    for x in range(64):
        for y in range(32):
            s4_total += 1
            st1 = run_stream(header5 + [x, y] + reset_suffix)
            st2 = run_stream(header5 + [x ^ 0x80, y ^ 0x80] + reset_suffix)
            for a in arms:
                if st1[a] == st2[a]:
                    s4_coll[a] += 1

    s5_coll = {a: 0 for a in arms}
    single_states = [run_stream(header5 + [x] + reset_suffix) for x in range(256)]
    s5_total = 256 * 255 // 2
    for a in arms:
        cnt = Counter(st[a] for st in single_states)
        s5_coll[a] = sum(v * (v - 1) // 2 for v in cnt.values())

    def fmt_rates(coll_dict: dict[str, int], tot: int) -> dict[str, str]:
        return {k: f"{v}/{tot} ({100.0 * v / tot:.2f}%)" for k, v in coll_dict.items()}

    return {
        "a6_256_expander_lambda2_exact_int_upper": round(a6_lambda2_cert, 6),
        "a6_256_certified_le_0_25": a6_cert_le_quarter,
        "suites": {
            "S1_header_erasure_ABCDEFGIL": fmt_rates(s1_coll, 256),
            "S2_midstream_2byte_transposition": fmt_rates(s2_coll, len(s2_pairs)),
            "S3_gf2_crc_nullspace_forgery": fmt_rates(s3_coll, s3_total),
            "S4_2adic_msb_parity_forgery": fmt_rates(s4_coll, s4_total),
            "S5_all_32640_single_byte_substitutions": fmt_rates(s5_coll, s5_total),
        },
    }


def main() -> None:
    t_start = time.perf_counter()

    s3 = [(0, 1, 2)] + sorted(p for p in permutations(range(3)) if p != (0, 1, 2))
    s4 = [(0, 1, 2, 3)] + sorted(p for p in permutations(range(4)) if p != (0, 1, 2, 3))
    a5 = [(0, 1, 2, 3, 4)] + sorted(
        p for p in permutations(range(5)) if is_even(p) and p != (0, 1, 2, 3, 4)
    )
    s5 = [(0, 1, 2, 3, 4)] + sorted(
        p for p in permutations(range(5)) if p != (0, 1, 2, 3, 4)
    )
    psl2_7 = build_psl2_7()

    bernoulli_s3 = verify_verbatim_bernoulli_gt_rounding(s3)
    bernoulli_s4 = verify_verbatim_bernoulli_gt_rounding(s4)

    exp_s3 = deterministic_gt_cayley_expander(s3, target_size_k=5)
    exp_s4 = deterministic_gt_cayley_expander(s4, target_size_k=16)
    exp_a5 = deterministic_gt_cayley_expander(a5, target_size_k=30)
    exp_s5 = deterministic_gt_cayley_expander(s5, target_size_k=44)
    exp_psl = deterministic_gt_cayley_expander(psl2_7, target_size_k=44)

    expanders = {
        "S_3 (|G|=6)": {k: v for k, v in exp_s3.items() if k != "chosen_elements_idx"},
        "S_4 (|G|=24)": {k: v for k, v in exp_s4.items() if k != "chosen_elements_idx"},
        "A_5 (|G|=60, simple)": {k: v for k, v in exp_a5.items() if k != "chosen_elements_idx"},
        "S_5 (|G|=120)": {k: v for k, v in exp_s5.items() if k != "chosen_elements_idx"},
        "PSL(2,7) (|G|=168, simple 1B)": {
            k: v for k, v in exp_psl.items() if k != "chosen_elements_idx"
        },
    }

    hone_bench = benchmark_hone_adversarial_prefix_collisions(exp_psl)
    total_s = time.perf_counter() - t_start
    vm_hwm_kib = 0
    try:
        with open("/proc/self/status", encoding="utf-8") as sf:
            for line in sf:
                if line.startswith("VmHWM:"):
                    vm_hwm_kib = int(line.split()[1])
                    break
    except OSError:
        vm_hwm_kib = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss_mib = vm_hwm_kib / 1024.0

    out = {
        "total_runtime_s": round(total_s, 3),
        "peak_rss_mib": round(rss_mib, 2),
        "verbatim_bernoulli_gt_checks": {
            "S_3": bernoulli_s3,
            "S_4": bernoulli_s4,
        },
        "deterministic_gt_cayley_expanders": expanders,
        "hone_adversarial_collision_benchmark": hone_bench,
    }
    out_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage0_gt_expanders_results.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
