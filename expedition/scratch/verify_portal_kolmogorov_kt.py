#!/usr/bin/env python3
"""Zero-Shared-Code Exact-Q / Pure-Integer Verifier for Dec-05 Kolmogorov / KT / Physics Portals.

Independently verifies concrete inequalities, coding bounds, finite-group compression laws,
and R5 negative-control obstructions extracted from:
  - P1: arXiv:0704.1147v1 (Ruffini 2007 Manifesto)
  - P2: giulioruffini.com/kt/ + Depth-1 KTAIT (Apache-2.0) & WP0007 (Apache-2.0 code)
  - P3: ericelmoznino.github.io/blog/2026/11/27/laws-of-physics-and-kolmogorov-complexity/
        + Depth-1 defining-compositionality (2025)

Constraints:
  - Pure Python stdlib only; 0 bare asserts; 0 floats; 0 ast.Div operators.
  - Exact integer / fractions.Fraction arithmetic only; 3x -I bit-exact deterministic JSON output.
"""
from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


def _require(cond: bool, label: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {label}")


def _ceil_div(num: int, den: int) -> int:
    _require(den > 0, "ceil_div positive denominator")
    return (num + den - 1) // den


def _ceil_frac(q: Fraction) -> int:
    return _ceil_div(q.numerator, q.denominator)


def _ast_purity_audit(source_path: Path) -> dict[str, int]:
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    n_assert = 0
    n_div = 0
    n_float = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            n_assert += 1
        elif isinstance(node, ast.Div):
            n_div += 1
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_float += 1
    _require(n_assert == 0, f"ast_asserts={n_assert}")
    _require(n_div == 0, f"ast_divs={n_div}")
    _require(n_float == 0, f"ast_floats={n_float}")
    return {"asserts": n_assert, "divs": n_div, "floats": n_float}


def check_1_two_part_amortization() -> dict[str, Any]:
    """WP0007 acquisition-vs-amortization + SiliQuant K=1 LoRA exact-Q break-even & R5 kills."""
    # (a) WP0007 Glider exact integer accounting (acquisition=18951, r=21, b=86, margin=128)
    acq_glider = 18951
    r_glider = 21
    b_glider = 86
    margin = 128
    delta_run = b_glider - r_glider
    _require(delta_run == 65, "glider per-run saving == 65")

    n_repay = _ceil_div(acq_glider, delta_run)
    surplus_at_repay = n_repay * delta_run - acq_glider
    n_margin = _ceil_div(acq_glider + margin, delta_run)
    complete_294 = acq_glider + n_margin * r_glider
    baseline_294 = n_margin * b_glider
    saving_294 = baseline_294 - complete_294
    test_2_complete = 2 * r_glider
    test_2_baseline = 2 * b_glider
    test_2_saving = test_2_baseline - test_2_complete

    _require(n_repay == 292 and surplus_at_repay == 29, "glider repay at 292 (+29b)")
    _require(n_margin == 294 and complete_294 == 25125 and baseline_294 == 25284, "glider margin at 294")
    _require(saving_294 == 159 and saving_294 >= margin, "glider construction margin >= 128")
    _require(test_2_complete == 42 and test_2_baseline == 172 and test_2_saving == 130, "glider 2-run test")

    # (b) WP0007 ECA Rule 128 (good coarse-graining) vs R5 ECA Rule 182 (wrong coarse-graining)
    eca_and_complete = 30 + 121 + 0
    eca_and_saving = 361 - eca_and_complete
    eca_or_complete = 30 + 121 + 26307
    eca_or_saving = 361 - eca_or_complete
    _require(eca_and_saving == 210, "ECA Rule 128 AND saving == +210")
    _require(eca_or_complete == 26458 and eca_or_saving == -26097, "R5 ECA Rule 182 OR loss == -26097")

    # (c) SiliQuant / SiliGoedel-V3 K=1 LoRA static two-part amortization vs fixed-VRAM slope
    # Exact byte size of 97.07 MiB = 101_785_272 bytes = 814_282_176 bits
    lora_bits = 101785272 * 8
    # Lean-4 NLL gain = 1.3523 - 1.0595 = 0.2928 nats/tok.
    # Since 693147/1000000 < ln(2) < 693148/1000000, exact rational bracket for bits/tok gain:
    nll_gain = Fraction(2928, 10000)
    ln2_lo = Fraction(693147, 1000000)
    ln2_hi = Fraction(693148, 1000000)
    dh_lo = nll_gain * Fraction(ln2_hi.denominator, ln2_hi.numerator)
    dh_hi = nll_gain * Fraction(ln2_lo.denominator, ln2_lo.numerator)
    _require(Fraction(4224, 10000) < dh_lo < dh_hi < Fraction(4225, 10000), "dh bracket in (0.4224, 0.4225)")

    n_star_lo = _ceil_frac(Fraction(lora_bits, 1) * Fraction(dh_hi.denominator, dh_hi.numerator))
    n_star_hi = _ceil_frac(Fraction(lora_bits, 1) * Fraction(dh_lo.denominator, dh_lo.numerator))
    eval_tokens = 16384
    eval_saving_upper = eval_tokens * dh_hi
    _require(eval_saving_upper < lora_bits, "16K-tok eval alone cannot amortize 97 MiB static LoRA")
    _require(1927600000 < n_star_lo <= n_star_hi < 1927700000, "exact break-even ~1.9276B tokens")

    # Fixed-VRAM marginal rate-distortion efficiency eta = dH / dMiB
    lora_mib = Fraction(9707, 100)
    eta_lora_lo = dh_lo * Fraction(lora_mib.denominator, lora_mib.numerator)
    # Compare against raising uniform base precision by +0.5 bpw across 25B params (~1490 MiB)
    uniform_mib = Fraction(1490, 1)
    eta_uniform_matched_gain = dh_hi * Fraction(uniform_mib.denominator, uniform_mib.numerator)
    efficiency_ratio_lo = eta_lora_lo * Fraction(eta_uniform_matched_gain.denominator, eta_uniform_matched_gain.numerator)
    _require(efficiency_ratio_lo > Fraction(15, 1), "LoRA VRAM efficiency > 15x uniform +0.5 bpw at matched gain")

    # (d) R5 Negative Control: error overhead e >= dH must fail closed (None = never amortizes)
    def breakeven_horizon(acq: int, dh: Fraction, err: Fraction, req_margin: int) -> int | None:
        net = dh - err
        if net <= 0:
            return None
        return _ceil_frac(Fraction(acq + req_margin, 1) * Fraction(net.denominator, net.numerator))

    r5_unamortizable = breakeven_horizon(1000, Fraction(1, 2), Fraction(1, 2), 64)
    r5_negative_net = breakeven_horizon(1000, Fraction(1, 4), Fraction(1, 2), 64)
    _require(r5_unamortizable is None and r5_negative_net is None, "R5 non-positive net rate returns None")

    return {
        "glider_repay_runs": n_repay,
        "glider_margin_runs": n_margin,
        "glider_saving_294": saving_294,
        "eca_and_saving": eca_and_saving,
        "r5_eca_or_loss": eca_or_saving,
        "siligoedel_lora_breakeven_bracket": [n_star_lo, n_star_hi],
        "siligoedel_16k_eval_amortized": False,
        "lora_vs_uniform_vram_efficiency_floor_q": f"{efficiency_ratio_lo.numerator}/{efficiency_ratio_lo.denominator}",
        "r5_unamortizable_fail_closed": True,
    }


def check_2_gerrymandered_utm_kraft() -> dict[str, Any]:
    """Portal 3 Elmoznino finite-string gerrymandered-UTM obstruction & Kraft prefix sum R5 check."""
    n = 16
    num_strings = 1 << n  # 65,536 strings of length 16
    # Baseline prefix-free code U: every n-bit string gets length n -> Kraft sum = 1
    kraft_u = Fraction(num_strings, 1 << n)
    _require(kraft_u == Fraction(1, 1), "baseline U Kraft sum == 1")

    # Gerrymandered code V_{x*}: target x* gets codeword '0' (len 1); all other 2^n - 1 strings get '1'||c_U(y) (len n+1)
    kraft_v = Fraction(1, 2) + Fraction(num_strings - 1, 1 << (n + 1))
    _require(kraft_v < Fraction(1, 1), "gerrymandered V_{x*} satisfies strict Kraft inequality < 1")
    _require(kraft_v == Fraction((1 << (n + 1)) - 1, 1 << (n + 1)), "exact Kraft slack == 2^{-(n+1)}")

    # Invariance constant c_{U,V} = max_y |L_U(y) - L_V(y)| = n - 1
    c_uv = max(abs(n - 1), abs(n - (n + 1)))
    _require(c_uv == n - 1, "additive constant c_UV == n - 1")

    # Rank flip proof: compare random x* (L_U = n = 16) vs simple z (L_U = 4)
    l_u_rand = n
    l_u_simple = 4
    l_v_rand = 1
    l_v_simple = l_u_simple + 1  # 5
    _require(l_u_simple < l_u_rand and l_v_rand < l_v_simple, "rank inverted on fixed finite strings")

    # R5 Negative Control: gerrymandering TWO strings to length 1 plus retaining shifted U breaks Kraft > 1
    kraft_r5_invalid = Fraction(1, 2) + Fraction(1, 2) + Fraction(num_strings - 2, 1 << (n + 1))
    _require(kraft_r5_invalid > Fraction(1, 1), "R5 double 1-bit opcode violates Kraft inequality (> 1)")

    return {
        "n_bits": n,
        "kraft_u": f"{kraft_u.numerator}/{kraft_u.denominator}",
        "kraft_v_gerrymandered": f"{kraft_v.numerator}/{kraft_v.denominator}",
        "invariance_constant_c_uv": c_uv,
        "finite_rank_inversion_verified": True,
        "r5_invalid_kraft_rejected": kraft_r5_invalid > 1,
    }


def check_3_clamp_multiplicity_and_4ledger() -> dict[str, Any]:
    """KTAIT/ModelOrPay.lean multiplicity cancellation & RegulationBalance 4-ledger conservation."""
    # (a) Exact-Q proof of perpair_does_not_lift / multiplicity_cancels_penalty
    multiplicity_checks = {}
    for k in (1, 4, 8, 16):
        m_count = 1 << k
        per_pair_weight = Fraction(1, m_count)
        total_mass = m_count * per_pair_weight
        _require(per_pair_weight == Fraction(1, 1 << k), f"pointwise weight == 2^-{k}")
        _require(total_mass == Fraction(1, 1), f"aggregate mass == 1 for k={k}")
        multiplicity_checks[f"k={k}"] = {
            "family_size": m_count,
            "pointwise_weight": f"1/{m_count}",
            "total_mass": "1/1",
        }

    # (b) 4-Ledger Conservation Balance:
    # Delta = K(y) - K(x) <= I_K(W:R) + I_K(y:Q | x,R) + K(y | Q,x,R) + slack
    def check_4ledger(delta: int, ik_wr: int, ik_yq_xr: int, k_y_qxr: int, slack: int) -> bool:
        return delta <= ik_wr + ik_yq_xr + k_y_qxr + slack

    # Genuine internal-model regulator: Delta=100 paid entirely by I_K(W:R)=100
    genuine_ok = check_4ledger(delta=100, ik_wr=100, ik_yq_xr=0, k_y_qxr=0, slack=4)
    # Clamp / stealth regulator (HALO EVAL_AWARENESS_STEALTH analog): Delta=100, I_K(W:R)=0, paid by hidden world residual=100
    clamp_stealth_ok = check_4ledger(delta=100, ik_wr=0, ik_yq_xr=0, k_y_qxr=100, slack=4)
    # Action-transcript regulator: Delta=100, I_K(W:R)=0, paid by transcript/memory=100
    transcript_ok = check_4ledger(delta=100, ik_wr=0, ik_yq_xr=100, k_y_qxr=0, slack=4)
    # R5 Negative Control: unbacked deficit Delta=100 with total ledger+slack = 94 < 100
    r5_deficit_rejected = not check_4ledger(delta=100, ik_wr=30, ik_yq_xr=30, k_y_qxr=30, slack=4)

    _require(genuine_ok and clamp_stealth_ok and transcript_ok, "valid 4-ledger balances pass")
    _require(r5_deficit_rejected, "R5 4-ledger conservation violation rejected")

    return {
        "multiplicity_cancellation": multiplicity_checks,
        "genuine_model_ledger_ok": genuine_ok,
        "clamp_stealth_zero_mai_ok": clamp_stealth_ok,
        "transcript_ledger_ok": transcript_ok,
        "r5_conservation_violation_rejected": r5_deficit_rejected,
    }


def check_4_localization_and_ystar_guard() -> dict[str, Any]:
    """KTAIT/Localization.lean exact-Z sum identity & BadStatements.lean FrameYStar guard."""
    # (a) Exact-Z bipartition identity: L_A + I_K + L_W == K_AW with 0 slack
    cases = [
        (50, 70, 90),   # positive mutual info I_K = 30
        (40, 40, 80),   # independent I_K = 0
        (60, 60, 60),   # identical copies L_A=0, L_W=0, I_K=60
        (30, 80, 90),   # reversible redistribution target with same K_AW = 90
    ]
    for ka, kw, kaw in cases:
        la = kaw - kw
        ik = ka + kw - kaw
        lw = kaw - ka
        _require(la + ik + lw == kaw, f"localization exact sum for {(ka, kw, kaw)}")

    # Reversible conservation: K_AW0 == K_AW1 == 90 => delta(L_A) + delta(I_K) + delta(L_W) == 0
    ka0, kw0, kaw0 = 50, 70, 90
    ka1, kw1, kaw1 = 30, 80, 90
    dla = (kaw1 - kw1) - (kaw0 - kw0)
    dik = (ka1 + kw1 - kaw1) - (ka0 + kw0 - kaw0)
    dlw = (kaw1 - ka1) - (kaw0 - ka0)
    _require(dla == -10 and dik == -10 and dlw == 20 and (dla + dik + dlw == 0), "reversible flow sums to 0")

    # (b) KTAIT/BadStatements.lean FrameYStar guard: raw K(10|3) violates symmetry, starred K(10|3*) holds
    def frame_k(x: int) -> int:
        return x

    def frame_pair(x: int, y: int) -> int:
        return 5 if (x == 10 and y == 3) else x + y

    def frame_cond(x: int, y: int) -> int:
        return x - 8 if y >= 100 else x

    def frame_star(_y: int) -> int:
        return 100

    slack = 1
    ik_10_3 = frame_k(10) + frame_k(3) - frame_pair(10, 3)  # 10 + 3 - 5 = 8
    rhs_starred = frame_k(10) - frame_cond(10, frame_star(3))  # 10 - 2 = 8
    rhs_raw = frame_k(10) - frame_cond(10, 3)  # 10 - 10 = 0
    starred_holds = abs(ik_10_3 - rhs_starred) <= slack
    r5_raw_fails = abs(ik_10_3 - rhs_raw) > slack
    _require(starred_holds and r5_raw_fails, "FrameYStar separates y* from raw y")

    return {
        "localization_cases_verified": len(cases),
        "reversible_delta_triple": [dla, dik, dlw],
        "reversible_delta_sum": dla + dik + dlw,
        "frame_ystar_ik": ik_10_3,
        "frame_ystar_starred_holds": starred_holds,
        "r5_frame_ystar_raw_rejected": r5_raw_fails,
    }


def check_5_finite_orbit_symmetry_and_zmod4() -> dict[str, Any]:
    """KTAIT/SymmetryCompression.lean exact orbit-table count & OperationalGalois ZMod 4 counterexample."""
    # Group G = Z/4Z acting freely on X = {0..7} via two 4-cycles: {0,1,2,3} and {4,5,6,7}
    # Representatives Q = {0, 1} with rep(0)=0, rep(1)=4
    def act(g: int, x: int) -> int:
        orbit_base = (x // 4) * 4
        return orbit_base + ((x - orbit_base + g) % 4)

    def proj(x: int) -> int:
        return x // 4

    reps = (0, 4)
    # Enumerate ALL equivariant maps f : X -> X via orbit tables Q -> X (8^2 = 64 maps)
    equiv_maps = []
    for img0 in range(8):
        for img1 in range(8):
            table = (img0, img1)

            def decode_f(x: int, t: tuple[int, int] = table) -> int:
                q = proj(x)
                g = x - reps[q]
                return act(g, t[q])

            f_tuple = tuple(decode_f(x) for x in range(8))
            # Verify equivariance directly: f(g . x) == g . f(x) for all g in Z/4Z, x in X
            for g in range(4):
                for x in range(8):
                    _require(f_tuple[act(g, x)] == act(g, f_tuple[x]), "decoded map is G-equivariant")
            # Verify orbit-table round-trip recovery
            recovered = (f_tuple[reps[0]], f_tuple[reps[1]])
            _require(recovered == table, "orbit_table_recovery exact")
            # Verify quotient update iteration closure for t = 1..5
            qf = (proj(table[0]), proj(table[1]))
            for x in range(8):
                cur_x = x
                cur_q = proj(x)
                for _step in range(5):
                    cur_x = f_tuple[cur_x]
                    cur_q = qf[cur_q]
                    _require(proj(cur_x) == cur_q, "quotient_update_iterates exact")
            equiv_maps.append(f_tuple)

    unique_equiv = len(set(equiv_maps))
    total_all_maps = 8 ** 8
    _require(unique_equiv == 64, "exact equivariant count == n^k == 8^2 == 64")
    _require(total_all_maps == 16777216, "total unconstrained maps == 8^8 == 16,777,216")
    # Also check D4* Weyl group order |W(D4)| = 2^3 * 4! = 192 (free-orbit factor)
    weyl_d4_order = (1 << 3) * (1 * 2 * 3 * 4)
    _require(weyl_d4_order == 192, "|W(D4)| == 192")

    # R5 Negative Control 1: non-equivariant map fails orbit-table reconstruction
    bad_f = (0, 2, 2, 3, 4, 5, 6, 7)  # breaks g=1 at x=0: bad_f(1)=2 != act(1, bad_f(0))=1
    bad_table = (bad_f[reps[0]], bad_f[reps[1]])
    bad_reconstructed = tuple(act(x - reps[proj(x)], bad_table[proj(x)]) for x in range(8))
    r5_non_equiv_caught = bad_reconstructed != bad_f
    _require(r5_non_equiv_caught, "R5 non-equivariant map caught by orbit-table check")

    # R5 Negative Control 2: KTAIT/OperationalGalois.lean ZMod 4 non-congruence counterexample
    # Inversion sigma(a) = (-a) mod 4 pairs orbit {1, 3}; context C(a) = (a + 1) mod 4 maps {1, 3} -> {2, 0}
    orbits_z4 = {}
    for a in range(4):
        orb = tuple(sorted({a, (-a) % 4}))
        orbits_z4[a] = orb
    same_orbit_1_3 = orbits_z4[1] == orbits_z4[3]
    ctx_1 = (1 + 1) % 4  # 2
    ctx_3 = (3 + 1) % 4  # 0
    same_orbit_ctx = orbits_z4[ctx_1] == orbits_z4[ctx_3]
    _require(same_orbit_1_3 and not same_orbit_ctx, "R5 ZMod 4 orbit equivalence is NOT a contextual congruence")

    return {
        "n_states": 8,
        "k_orbits": 2,
        "group_order": 4,
        "equivariant_map_count": unique_equiv,
        "unconstrained_map_count": total_all_maps,
        "card_reduction_factor": total_all_maps // unique_equiv,
        "weyl_d4_order": weyl_d4_order,
        "r5_non_equivariant_caught": r5_non_equiv_caught,
        "r5_zmod4_non_congruence_verified": same_orbit_1_3 and (not same_orbit_ctx),
    }


def check_6_compositional_novelty_separation() -> dict[str, Any]:
    """Elmoznino Depth-1 fixed-library MDL separation: K(m_x | m_{x_a}, m_{x_b}) > 0 vs redundancy."""
    # Fixed computable 2-part library codec over 8-bit motif blocks:
    # - Literal block costs 9 bits (1-bit tag + 8-bit payload)
    # - Defining a library motif m costs 10 bits (2-bit header + 8-bit payload)
    # - Referencing an existing library motif costs 3 bits (1-bit tag + 2-bit pointer)
    # Optimal library M*(x) includes motif u iff count(u in x) * 6 > 10, i.e., count(u) >= 2!
    def optimal_two_part(blocks: tuple[int, ...]) -> tuple[frozenset[int], int]:
        counts: dict[int, int] = {}
        for b in blocks:
            counts[b] = counts.get(b, 0) + 1
        lib = frozenset(u for u, c in counts.items() if c * 6 > 10)
        lib_cost = len(lib) * 10
        data_cost = sum(3 if b in lib else 9 for b in blocks)
        return lib, lib_cost + data_cost

    def conditional_model_cost(lib_whole: frozenset[int], lib_a: frozenset[int], lib_b: frozenset[int]) -> int:
        # Novel motifs required in m_x that are in NEITHER m_{x_a} NOR m_{x_b}
        novel = lib_whole - (lib_a | lib_b)
        return len(novel) * 10

    # Case A: Redundant repetition (NOT compositional): u=7 appears twice in x_a and once in x_b
    xa_red = (7, 7, 1)
    xb_red = (7, 2)
    lib_a_r, len_a_r = optimal_two_part(xa_red)
    lib_b_r, len_b_r = optimal_two_part(xb_red)
    lib_x_r, len_x_r = optimal_two_part(xa_red + xb_red)
    subadd_red = (len_a_r + len_b_r) - len_x_r  # > 0 (saves 6 bits by reusing motif 7!)
    novel_red = conditional_model_cost(lib_x_r, lib_a_r, lib_b_r)  # == 0 (no new motif invented!)
    _require(subadd_red == 6 and novel_red == 0, "Case A: redundant reuse gives subadd>0 but novel==0")

    # Case B: Genuine compositional refactoring: u=7 appears ONCE in x_a and ONCE in x_b
    xa_comp = (7, 1)
    xb_comp = (7, 2)
    lib_a_c, len_a_c = optimal_two_part(xa_comp)
    lib_b_c, len_b_c = optimal_two_part(xb_comp)
    lib_x_c, len_x_c = optimal_two_part(xa_comp + xb_comp)
    subadd_comp = (len_a_c + len_b_c) - len_x_c  # 18 + 18 - (10 + 3 + 3 + 9 + 9) = 36 - 34 = +2 bits
    novel_comp = conditional_model_cost(lib_x_c, lib_a_c, lib_b_c)  # 10 bits (motif 7 newly refactored!)
    _require(subadd_comp == 2 and novel_comp == 10, "Case B: compositional join gives subadd>0 AND novel>0")

    # Case C (R5 Negative Control): Disjoint incompressible blocks -> subadd == 0 AND novel == 0
    xa_noise = (1, 2)
    xb_noise = (3, 4)
    lib_a_n, len_a_n = optimal_two_part(xa_noise)
    lib_b_n, len_b_n = optimal_two_part(xb_noise)
    lib_x_n, len_x_n = optimal_two_part(xa_noise + xb_noise)
    subadd_noise = (len_a_n + len_b_n) - len_x_n
    novel_noise = conditional_model_cost(lib_x_n, lib_a_n, lib_b_n)
    _require(subadd_noise == 0 and novel_noise == 0, "Case C R5: disjoint noise has 0 subadd and 0 novelty")

    return {
        "case_a_redundant": {"subadd_saving": subadd_red, "novel_model_bits": novel_red},
        "case_b_compositional": {"subadd_saving": subadd_comp, "novel_model_bits": novel_comp},
        "r5_case_c_noise": {"subadd_saving": subadd_noise, "novel_model_bits": novel_noise},
        "strict_separation_verified": (subadd_red > 0 and novel_red == 0 and subadd_comp > 0 and novel_comp > 0),
    }


def main() -> int:
    purity = _ast_purity_audit(Path(__file__).resolve())
    payload = {
        "schema": "aletheia.verify_portal_kolmogorov_kt.v1",
        "ast_purity": purity,
        "check_1_two_part_amortization": check_1_two_part_amortization(),
        "check_2_gerrymandered_utm_kraft": check_2_gerrymandered_utm_kraft(),
        "check_3_clamp_multiplicity_and_4ledger": check_3_clamp_multiplicity_and_4ledger(),
        "check_4_localization_and_ystar_guard": check_4_localization_and_ystar_guard(),
        "check_5_finite_orbit_symmetry_and_zmod4": check_5_finite_orbit_symmetry_and_zmod4(),
        "check_6_compositional_novelty_separation": check_6_compositional_novelty_separation(),
        "status": "PASS",
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload_sha = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    out = {
        "deterministic_payload_sha256": payload_sha,
        "payload": payload,
    }
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
