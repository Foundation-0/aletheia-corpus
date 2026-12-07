"""Independent adversarial verification for Wave 2 Symbiosis Arm 5 (gravity-probe #151):
  - AUDIT-023: probe_s1_repair_signal_two_channel.py (weft-loom PR #38)
  - AUDIT-024: probe_s2_nullmodem_tokenpage_channel.py (tokenpage PR #5/#9 + nullmodem NM-1..3)
  - AUDIT-025: probe_s3_weft_nullspace_schur_law.py (weft-loom null_law / heedle SP-09 / TF / CBC)

Zero shared code with gravity-probe. Pure independent math + SymPy + live upstream replay.
Zero bare asserts; R4-clean under -B, -O -B, -B -W error.
"""
from __future__ import annotations

import hashlib
import importlib
import json
import math
import random
import statistics
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
ARM5 = ROOT / "symbiosis" / "dynamics-cross"
WEFT = ROOT / "symbiosis" / "repos" / "weft-loom"
HEEDLE = ROOT / "symbiosis" / "repos" / "heedle"


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def exact_binom_ge(k: int, n: int) -> Fraction:
    if n == 0:
        return Fraction(1)
    return Fraction(sum(math.comb(n, i) for i in range(k, n + 1)), 1 << n)


def independent_descartes_inertia(M_sym: sp.Matrix) -> tuple[int, int, int]:
    """Independent eigenvalue sign count via SymPy exact charpoly + real_roots (zero LDL)."""
    lam = sp.Symbol("lam")
    poly = sp.Poly(M_sym.charpoly(lam).as_expr(), lam)
    roots = poly.real_roots()
    n_pos = n_zero = n_neg = 0
    for r in roots:
        if r == 0:
            n_zero += 1
        elif r.evalf(50) > 0:
            n_pos += 1
        else:
            n_neg += 1
    check(n_pos + n_zero + n_neg == M_sym.rows, "real_roots count mismatch for symmetric matrix")
    return (n_pos, n_zero, n_neg)


# ============================================================================
# AUDIT-023: Probe S1 (weft-loom PR #38)
# ============================================================================
def audit_023_probe_s1() -> dict:
    res = json.loads((ARM5 / "probe_s1_repair_signal_results.json").read_text())
    report = {}

    expected_shas = {
        "S": "97fec80ff043e02637306d21c21ec640adc1b47e3cc4b564bb04340fd3624741",
        "M": "ca1fff80e50e300a5e0d07eedb1d8368158cb461b70acd8624067c395dee307e",
    }

    pooled_D_esc = 0
    pooled_C_esc = 0

    for tier in ("S", "M"):
        path = ARM5 / "data" / "weft_loom_pr38" / f"Qwen3.8-27B-AD-Q4_K_M-{tier}.jsonl"
        h = sha256_file(path)
        check(h == expected_shas[tier], f"Tier {tier} SHA mismatch: {h}")
        check(h == res[f"tier_{tier}"]["input_sha256"], f"Tier {tier} reported SHA mismatch")

        all_rows = [json.loads(line) for line in path.read_text().splitlines() if line.strip()]
        rows = [r for r in all_rows if r.get("type") == "round"]
        unit_rows = [r for r in all_rows if r.get("type") != "round"]
        check(len(rows) == res[f"tier_{tier}"]["n_rounds"], f"Tier {tier} n_rounds mismatch: {len(rows)}")
        check(len(unit_rows) == 400, f"Tier {tier} expected 400 unit summary rows, got {len(unit_rows)}")

        by_arm_inst: dict[str, dict[int, list[dict]]] = defaultdict(lambda: defaultdict(list))
        for r in rows:
            by_arm_inst[r["arm"]][int(r["instance"])].append(r)

        insts = sorted(by_arm_inst["A"].keys())
        check(len(insts) == 100, f"Tier {tier} expected 100 instances")
        for arm in ("A", "B", "C", "D"):
            check(sorted(by_arm_inst[arm].keys()) == insts, f"Tier {tier} arm {arm} inst mismatch")
            for i in insts:
                by_arm_inst[arm][i].sort(key=lambda x: int(x["round"]))

        r1_same = sum(
            1 for i in insts
            if len({by_arm_inst[a][i][0]["reply_sha256"] for a in ("A", "B", "C", "D")}) == 1
        )
        check(r1_same == 100, f"Tier {tier} R1 identical != 100 ({r1_same})")

        arm_metrics = {}
        per_inst_flags = {a: {} for a in ("A", "B", "C", "D")}
        thresh_list = [5, 10, 15, 20, 30, 45, 60, 90, 120, 180, 300]

        for arm in ("A", "B", "C", "D"):
            solved_unb = 0
            direct_no_esc = 0
            esc_ever = 0
            esc_and_pass = 0
            r2_esc = 0
            r2_direct_solve = 0
            total_s = 0.0
            surv = {T: 0 for T in thresh_list}
            l1_imp = l1_same = l1_wors = 0
            n_r1_fail_r2_read = 0
            c_right = c_wrong = c_zero = c_sat = c_tot = 0

            for i in insts:
                seq = by_arm_inst[arm][i]
                cum_s = 0.0
                passed = False
                had_esc = False
                pass_time = None
                for r in seq:
                    dt = float(r["seconds"])
                    total_s += dt
                    cum_s += dt
                    if r["parse_error"] is not None:
                        had_esc = True
                    if r["verdict"] == "pass" and not passed:
                        passed = True
                        pass_time = cum_s
                if passed:
                    solved_unb += 1
                    for T in thresh_list:
                        if pass_time <= T:
                            surv[T] += 1
                if passed and not had_esc:
                    direct_no_esc += 1
                if had_esc:
                    esc_ever += 1
                    if passed:
                        esc_and_pass += 1

                r1_pass = seq[0]["verdict"] == "pass"
                r2_is_esc = len(seq) >= 2 and seq[1]["parse_error"] is not None
                r2_is_direct = len(seq) >= 2 and (not r1_pass) and (seq[1]["verdict"] == "pass")
                if r2_is_esc:
                    r2_esc += 1
                if r2_is_direct:
                    r2_direct_solve += 1

                r2_l1_delta = None
                r2_readable_after_fail = False
                if (not r1_pass) and len(seq) >= 2 and seq[0]["parse_error"] is None and seq[1]["parse_error"] is None:
                    r2_readable_after_fail = True
                    n_r1_fail_r2_read += 1
                    v1 = {str(v["cid"]): Fraction(str(v["excess"])) for v in seq[0]["violations"]}
                    v2 = {str(v["cid"]): Fraction(str(v["excess"])) for v in seq[1]["violations"]}
                    l1_1 = sum(v1.values(), Fraction(0))
                    l1_2 = sum(v2.values(), Fraction(0))
                    r2_l1_delta = l1_2 - l1_1
                    if l1_2 < l1_1:
                        l1_imp += 1
                    elif l1_2 == l1_1:
                        l1_same += 1
                    else:
                        l1_wors += 1
                    for c_key, ex1 in v1.items():
                        c_tot += 1
                        ex2 = v2.get(c_key, Fraction(0))
                        if ex2 == 0:
                            c_sat += 1
                            c_right += 1
                        elif ex2 < ex1:
                            c_right += 1
                        elif ex2 > ex1:
                            c_wrong += 1
                        else:
                            c_zero += 1

                per_inst_flags[arm][i] = {
                    "unb": passed,
                    "direct": passed and not had_esc,
                    "r2_esc": r2_is_esc,
                    "r2_direct": r2_is_direct,
                    "surv": {T: (passed and pass_time <= T) for T in thresh_list},
                    "r2_read": r2_readable_after_fail,
                    "r2_l1_delta": r2_l1_delta,
                }

            rep_arm = res[f"tier_{tier}"]["arms"][arm]
            check(solved_unb == rep_arm["solved_unbounded_of_100"], f"{tier}/{arm} solved_unb mismatch")
            check(r2_esc == rep_arm["r2_cot_escapes"], f"{tier}/{arm} r2_esc mismatch")
            check(r2_direct_solve == rep_arm["r2_direct_solves"], f"{tier}/{arm} r2_direct mismatch")
            for T in thresh_list:
                check(surv[T] == rep_arm["fixed_compute_survival_counts"][str(T)], f"{tier}/{arm} surv[{T}]")
            decomp = rep_arm["two_channel_exact_decomposition"]
            check(Fraction(direct_no_esc, 100) == Fraction(decomp["P_direct_no_escape"]), f"{tier}/{arm} P_direct")
            check(Fraction(esc_ever, 100) == Fraction(decomp["P_escape_ever"]), f"{tier}/{arm} P_esc")
            check(Fraction(esc_and_pass, esc_ever) == Fraction(decomp["P_pass_given_escape"]), f"{tier}/{arm} P_pass|esc")
            check(Fraction(direct_no_esc, 100) + Fraction(esc_ever, 100) * Fraction(esc_and_pass, esc_ever) == Fraction(solved_unb, 100), "LTP residual")
            check(l1_imp == rep_arm["r1_to_r2_readable_exact_L1_contraction"]["improved"], f"{tier}/{arm} l1_imp")
            check(l1_same == rep_arm["r1_to_r2_readable_exact_L1_contraction"]["same"], f"{tier}/{arm} l1_same")
            check(l1_wors == rep_arm["r1_to_r2_readable_exact_L1_contraction"]["worsened"], f"{tier}/{arm} l1_wors")
            check(c_right == rep_arm["r1_to_r2_readable_per_constraint_direction"]["moved_right_decreased"], f"{tier}/{arm} c_right")
            check(c_wrong == rep_arm["r1_to_r2_readable_per_constraint_direction"]["moved_wrong_increased"], f"{tier}/{arm} c_wrong")
            check(c_tot == rep_arm["r1_to_r2_readable_per_constraint_direction"]["total_checked"], f"{tier}/{arm} c_tot")

            arm_metrics[arm] = {
                "solved": solved_unb,
                "direct": direct_no_esc,
                "r2_esc": r2_esc,
                "total_s": round(total_s, 3),
                "n_r1fail_r2read": n_r1_fail_r2_read,
                "l1_imp_raw": l1_imp,
                "l1_imp_rate_cond_readable": round(l1_imp / n_r1_fail_r2_read, 4),
                "c_right_rate_cond_readable": round(c_right / c_tot, 4),
            }

        # CRITICAL ADVERSARIAL CHECK #1: Denominator-normalized & BOTH-readable paired L1 comparison (C vs D)!
        both_read_CD = [i for i in insts if per_inst_flags["C"][i]["r2_read"] and per_inst_flags["D"][i]["r2_read"]]
        c_better_l1 = sum(1 for i in both_read_CD if per_inst_flags["C"][i]["r2_l1_delta"] < per_inst_flags["D"][i]["r2_l1_delta"])
        d_better_l1 = sum(1 for i in both_read_CD if per_inst_flags["D"][i]["r2_l1_delta"] < per_inst_flags["C"][i]["r2_l1_delta"])
        tie_l1 = len(both_read_CD) - c_better_l1 - d_better_l1
        c_imp_on_both = sum(1 for i in both_read_CD if per_inst_flags["C"][i]["r2_l1_delta"] < 0)
        d_imp_on_both = sum(1 for i in both_read_CD if per_inst_flags["D"][i]["r2_l1_delta"] < 0)
        p_c_gt_d_l1_paired = exact_binom_ge(c_better_l1, c_better_l1 + d_better_l1)

        # CRITICAL ADVERSARIAL CHECK #2: Full compute-threshold sensitivity sweep C vs D!
        threshold_sweep_CD = {}
        for T in (10, 15, 20, 30, 45, 60, 90, 120, 180, 300):
            c_only = sum(1 for i in insts if per_inst_flags["C"][i]["surv"][T] and not per_inst_flags["D"][i]["surv"][T])
            d_only = sum(1 for i in insts if per_inst_flags["D"][i]["surv"][T] and not per_inst_flags["C"][i]["surv"][T])
            threshold_sweep_CD[T] = {
                "C_only": c_only,
                "D_only": d_only,
                "p_C_gt_D": round(float(exact_binom_ge(c_only, c_only + d_only)), 6),
                "p_D_gt_C": round(float(exact_binom_ge(d_only, c_only + d_only)), 6),
            }

        def pair_counts(a1: str, a2: str, key: str) -> tuple[int, int]:
            x = sum(1 for i in insts if per_inst_flags[a1][i][key] and not per_inst_flags[a2][i][key])
            y = sum(1 for i in insts if per_inst_flags[a2][i][key] and not per_inst_flags[a1][i][key])
            return x, y

        d_esc_only, c_esc_only = pair_counts("D", "C", "r2_esc")
        pooled_D_esc += d_esc_only
        pooled_C_esc += c_esc_only
        rep_tests = res[f"tier_{tier}"]["exact_paired_sign_tests"]
        check((d_esc_only, c_esc_only) == (rep_tests["r2_cot_escape_D_vs_C"]["x_only"], rep_tests["r2_cot_escape_D_vs_C"]["y_only"]), f"{tier} esc pair")
        check(exact_binom_ge(d_esc_only, d_esc_only + c_esc_only) == Fraction(rep_tests["r2_cot_escape_D_vs_C"]["p_x_gt_y_exact_frac"]), f"{tier} esc p")

        c_dir_only, d_dir_only = pair_counts("C", "D", "direct")
        check((c_dir_only, d_dir_only) == (rep_tests["pure_readable_C_vs_D"]["x_only"], rep_tests["pure_readable_C_vs_D"]["y_only"]), f"{tier} direct pair")
        check(exact_binom_ge(c_dir_only, c_dir_only + d_dir_only) == Fraction(rep_tests["pure_readable_C_vs_D"]["p_x_gt_y_exact_frac"]), f"{tier} direct p")

        d_unb_only, c_unb_only = pair_counts("D", "C", "unb")
        check((d_unb_only, c_unb_only) == (rep_tests["unbounded_4round_D_vs_C"]["x_only"], rep_tests["unbounded_4round_D_vs_C"]["y_only"]), f"{tier} unb pair")

        # Fresh unseen-seed permutation check (seed=99991)
        rng = random.Random(99991 + (0 if tier == "S" else 1))
        diffs_T30 = [int(per_inst_flags["C"][i]["surv"][30]) - int(per_inst_flags["D"][i]["surv"][30]) for i in insts]
        obs_T30 = sum(diffs_T30)
        n_perm = 10000
        ge = sum(1 for _ in range(n_perm) if sum(d if rng.getrandbits(1) else -d for d in diffs_T30) >= obs_T30)
        p_perm_fresh = (ge + 1) / (n_perm + 1)

        report[f"tier_{tier}"] = {
            "arms_cond_rates": arm_metrics,
            "paired_both_readable_CD": {
                "n_both_readable": len(both_read_CD),
                "C_improved": c_imp_on_both,
                "D_improved": d_imp_on_both,
                "C_strictly_better_L1": c_better_l1,
                "D_strictly_better_L1": d_better_l1,
                "tied_L1": tie_l1,
                "p_C_gt_D_strict_L1": round(float(p_c_gt_d_l1_paired), 6),
            },
            "threshold_sweep_CD": threshold_sweep_CD,
            "fresh_seed_perm_T30_p": round(p_perm_fresh, 5),
        }

    p_pooled = exact_binom_ge(pooled_D_esc, pooled_D_esc + pooled_C_esc)
    check(pooled_D_esc == 37 and pooled_C_esc == 1, f"Pooled escape mismatch: {pooled_D_esc} vs {pooled_C_esc}")
    check(p_pooled == Fraction(res["pooled_S_plus_M_R2_CoT_escape_D_vs_C"]["p_D_gt_C_exact_frac"]), "Pooled escape p mismatch")
    report["pooled_D_vs_C_esc"] = {"D_only": pooled_D_esc, "C_only": pooled_C_esc, "p": float(p_pooled)}
    return report


# ============================================================================
# AUDIT-024: Probe S2 (tokenpage PR #5/#9 + nullmodem NM-1..3)
# ============================================================================
def audit_024_probe_s2() -> dict:
    res = json.loads((ARM5 / "probe_s2_nullmodem_tokenpage_results.json").read_text())
    qa_path = ARM5 / "data" / "tokenpage_pr5" / "raw_qa_qwen1.5b.jsonl"
    check(sha256_file(qa_path) == "8cc8f1ce33be37a2d2ece4b5dab0722db5772460478551bb2007d319b0508334", "raw_qa SHA mismatch")

    FIELD_K = {"title": 12, "priority": 4, "scope": 6, "criteria": 5, "dependency": 2}
    rows = [json.loads(line) for line in qa_path.read_text().splitlines() if line.strip()]
    extra = [r for r in rows if int(r["msg"]) >= 24]
    check(len(extra) == 112, f"Expected 112 extra rows, got {len(extra)}")
    check({r["fmt"] for r in extra} == {"english"}, "Extra rows not solely english")
    msg46_fields = [r["field"] for r in extra if int(r["msg"]) == 46]
    check(msg46_fields == ["title", "priority"], f"msg46 fields mismatch: {msg46_fields}")

    paired = [r for r in rows if int(r["msg"]) < 24]
    by_cell = defaultdict(list)
    for r in paired:
        key = f"{r['fmt']}_legend_{bool(r['legend'])}"
        by_cell[key].append(r)

    check(len(by_cell) == 7, f"Expected 7 cells, got {len(by_cell)}")
    min_p_gold_by_cell = {}
    clip_sensitivity = {}
    for cell_key, cell_rows in sorted(by_cell.items()):
        check(len(cell_rows) == 120, f"{cell_key} expected 120 rows, got {len(cell_rows)}")
        by_f = defaultdict(list)
        for r in cell_rows:
            by_f[r["field"]].append(r)
        p_golds = [float(r["p_gold"]) for r in cell_rows]
        min_p_gold_by_cell[cell_key] = {
            "min_p_gold": min(p_golds),
            "count_lt_1e-6": sum(1 for p in p_golds if p < 1e-6),
            "count_lt_1e-4": sum(1 for p in p_golds if p < 1e-4),
            "count_zero": sum(1 for p in p_golds if p == 0.0),
        }

        for clip_label, clip_val in [("raw_unclipped", 0.0), ("1e-12", 1e-12), ("1e-6", 1e-6), ("1e-4", 1e-4), ("1e-3", 1e-3)]:
            total_proper_emp = 0.0
            total_floored = 0.0
            total_mi = 0.0
            for f_name, f_rows in sorted(by_f.items()):
                n = len(f_rows)
                K = FIELD_K[f_name]
                gold_counts = Counter(int(r["gold"]) for r in f_rows)
                H_emp = -sum((c / n) * math.log2(c / n) for c in gold_counts.values())
                ce_vals = []
                for r in f_rows:
                    pg = float(r["p_gold"])
                    pg_c = max(pg, clip_val) if clip_val > 0 else pg
                    ce_vals.append(-math.log2(pg_c) if pg_c > 0 else float("inf"))
                ce = sum(ce_vals) / n
                total_proper_emp += (H_emp - ce)
                total_floored += max(0.0, math.log2(K) - ce)
                joint = Counter((int(r["gold"]), int(r["pred"])) for r in f_rows)
                pred_counts = Counter(int(r["pred"]) for r in f_rows)
                mi = sum(
                    (c / n) * math.log2((c / n) / ((gold_counts[g] / n) * (pred_counts[p] / n)))
                    for (g, p), c in joint.items()
                )
                total_mi += mi
            clip_sensitivity.setdefault(cell_key, {})[clip_label] = round(total_proper_emp, 4)
            if clip_label == "1e-12":
                rep_cell = res["part1_live_tokenpage_pr5_audit"]["paired_24msg_cells"][cell_key]
                check(abs(total_proper_emp - rep_cell["proper_unfloored_emp_bits"]) < 1e-3, f"{cell_key} proper KL mismatch")
                check(abs(total_floored - rep_cell["floored_unif_bits_pr5"]) < 1e-3, f"{cell_key} floored mismatch")
                check(abs(total_mi - rep_cell["discrete_MI_bits_order_invariant"]) < 1e-3, f"{cell_key} MI mismatch")

    g1_delta_by_clip = {
        cl: round(clip_sensitivity["glyph_g1_legend_True"][cl] - clip_sensitivity["glyph_g1_legend_False"][cl], 4)
        for cl in ("raw_unclipped", "1e-12", "1e-6", "1e-4", "1e-3")
    }
    g1_leg_titles = [r for r in by_cell["glyph_g1_legend_True"] if r["field"] == "title"]
    pred01 = sum(1 for r in g1_leg_titles if int(r["pred"]) in (0, 1))
    gold01 = sum(1 for r in g1_leg_titles if int(r["gold"]) in (0, 1))
    check((pred01, gold01) == (19, 1), f"pos01 mismatch: {(pred01, gold01)}")

    # Independent SymPy verification of NM-1, NM-2 (exact ZZ dissipator!), NM-3
    u = sp.Matrix([1, -2, 3, -1])
    H4 = sp.eye(4) - sp.Rational(2) * (u * u.T) / (u.T * u)[0]
    check(H4.T * H4 == sp.eye(4), "NM-1 fresh Householder not orthogonal")
    Z_fresh = sp.Matrix([[1, 2, -1, 3], [0, -1, 4, 2], [5, 1, 1, -2]])
    check((Z_fresh * H4.T) * (Z_fresh * H4.T).T == Z_fresh * Z_fresh.T, "NM-1 Gram invariance failed")
    a, b, c, d, z1, z2, z3, z4 = sp.symbols("a b c d z1 z2 z3 z4")
    mob = lambda z: (a * z + b) / (c * z + d)
    cr = lambda x1, x2, x3, x4: ((x1 - x3) * (x2 - x4)) / ((x1 - x4) * (x2 - x3))
    check(sp.simplify(cr(mob(z1), mob(z2), mob(z3), mob(z4)) - cr(z1, z2, z3, z4)) == 0, "NM-1 symbolic PGL(2) CR failed")

    # NM-2: Exact symbolic 16x16 GKSL Lindblad with H = g (X⊗Z), L_ctx = Z⊗I, L_tid = Z⊗Z!
    I2 = sp.eye(2)
    sx = sp.Matrix([[0, 1], [1, 0]])
    sy = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    sz = sp.Matrix([[1, 0], [0, -1]])
    kron = sp.kronecker_product
    g_sym, g_ctx, g_tid = sp.symbols("g gamma_ctx gamma_tid", positive=True)
    H_sym = g_sym * kron(sx, sz)
    paulis = [I2, sx, sy, sz]
    labels = [a_ + b_ for a_ in "IXYZ" for b_ in "IXYZ"]
    basis = [kron(A, B) for A in paulis for B in paulis]

    def diss(L, rho):
        return L * rho * L.H - sp.Rational(1, 2) * (L.H * L * rho + rho * L.H * L)

    def liouv(rho, L_ctx=kron(sz, I2), L_tid=kron(sz, sz)):
        return -sp.I * (H_sym * rho - rho * H_sym) + g_ctx * diss(L_ctx, rho) + g_tid * diss(L_tid, rho)

    M_liouv = sp.zeros(16, 16)
    for j, Bj in enumerate(basis):
        out = liouv(Bj)
        for i, Bi in enumerate(basis):
            M_liouv[i, j] = sp.simplify(sp.trace(Bi * out) / 4)

    idx = {lb: k for k, lb in enumerate(labels)}
    check(M_liouv[:, idx["IZ"]] == sp.zeros(16, 1), "NM-2 IZ not exact dark state!")
    sub_ix = [idx["IX"], idx["XY"]]
    B_ix = M_liouv.extract(sub_ix, sub_ix)
    other = [k for k in range(16) if k not in sub_ix]
    check(M_liouv.extract(other, sub_ix) == sp.zeros(14, 2), "NM-2 {IX,XY} block not decoupled!")
    schur_rate_sym = sp.simplify(-(B_ix[0, 0] - B_ix[0, 1] * B_ix[1, 1]**(-1) * B_ix[1, 0]))
    check(sp.simplify(schur_rate_sym - (2 * g_tid + 2 * g_sym**2 / g_ctx)) == 0, f"NM-2 symbolic rate mismatch: {schur_rate_sym}")
    val_exact = schur_rate_sym.subs({g_ctx: 25, g_sym: sp.Rational(3, 2), g_tid: sp.Rational(1, 50)})
    check(val_exact == sp.Rational(11, 50), f"NM-2 numerical rate != 11/50: {val_exact}")

    # NM-3: Fresh cubic Bregman Pythagoras over Q
    q_star = sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(1)])
    q_ad = sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2), sp.Rational(3)])
    p_vec = sp.Matrix([sp.Rational(2), sp.Rational(1, 3), sp.Rational(1)])
    breg_cubic = lambda x, y: sum(x[i]**3 - y[i]**3 - 3 * y[i]**2 * (x[i] - y[i]) for i in range(3))
    check(sp.simplify(breg_cubic(p_vec, q_ad) - breg_cubic(p_vec, q_star) - breg_cubic(q_star, q_ad)) == 0, "NM-3 cubic Bregman failed")

    return {
        "min_p_gold_by_cell": min_p_gold_by_cell,
        "g1_legend_delta_by_clip": g1_delta_by_clip,
        "nm2_symbolic_schur_rate": str(schur_rate_sym),
        "nm2_evaluated": str(val_exact),
    }


# ============================================================================
# AUDIT-025: Probe S3 (weft-loom null_law / heedle SP-09 / TF / CBC)
# ============================================================================
def audit_025_probe_s3() -> dict:
    res = json.loads((ARM5 / "probe_s3_weft_nullspace_results.json").read_text())

    # 1. Live weft-loom null_law.json independent replay (zero shared code!)
    nl_path = WEFT / "experiments" / "gate-metric-calibration-2026-11-15" / "null_law.json"
    check(sha256_file(nl_path) == res["part1_live_null_law_exact_farkas"]["input_sha256"], "null_law SHA mismatch")
    nl = json.loads(nl_path.read_text())
    scales = [16, 32, 64, 128, 256, 512]
    per_scale = defaultdict(list)
    per_host = []
    for h_obj in nl["hosts"]:
        m = {int(r["n_keep"]): float(r["leak_over_rand"]) for r in h_obj["rows"]}
        per_host.append(m)
        for s in scales:
            per_scale[s].append(m[s])
    check(len(per_host) == 12, f"Expected 12 hosts, got {len(per_host)}")

    # Verify means, SEs, exact zero-log BigInt global power-law infeasibility at ±2 SE!
    intervals_2se = []
    for idx_s, s in enumerate(scales):
        vals = per_scale[s]
        mu = statistics.mean(vals)
        se = statistics.stdev(vals) / math.sqrt(len(vals))
        rep_d = res["part1_live_null_law_exact_farkas"]["dyadic_means_and_exact_2se_intervals"][idx_s]
        check(abs(mu - rep_d["mean"]) < 1e-5, f"scale {s} mean mismatch")
        check(abs(se - rep_d["se"]) < 1e-5, f"scale {s} se mismatch")
        # Independent BigInt intervals rounded conservatively OUTWARD by 1e-6
        lo = Fraction(math.floor((mu - 2.0 * se) * 10**6), 10**6)
        hi = Fraction(math.ceil((mu + 2.0 * se) * 10**6), 10**6)
        intervals_2se.append((lo, hi))

    # Zero-log BigInt global power-law feasibility check:
    # A dyadic power law y_k = c * r^k exists iff max_{j>i} (lo_j/hi_i)^{1/(j-i)} <= min_{q>p} (hi_q/lo_p)^{1/(q-p)}
    # Equivalently: for ALL pairs (i<j) and (p<q), (lo_j/hi_i)^{q-p} <= (hi_q/lo_p)^{j-i} (pure exact BigInt!)
    max_violation = Fraction(0)
    viol_pair = None
    for i in range(6):
        for j in range(i + 1, 6):
            for p in range(6):
                for q in range(p + 1, 6):
                    lhs = (intervals_2se[j][0] / intervals_2se[i][1]) ** (q - p)
                    rhs = (intervals_2se[q][1] / intervals_2se[p][0]) ** (j - i)
                    if lhs > rhs:
                        ratio = lhs / rhs
                        if ratio > max_violation:
                            max_violation = ratio
                            viol_pair = ((i, j), (p, q))
    check(max_violation > 1, "Zero-log BigInt power-law refutation at ±2 SE failed!")

    # Paired within-host cross-ratios R_k = y_{k-1} y_{k+1} / y_k^2
    paired_concave = {}
    for k in range(1, 5):
        s_prev, s_mid, s_next = scales[k - 1], scales[k], scales[k + 1]
        Rs = [h[s_prev] * h[s_next] / (h[s_mid] ** 2) for h in per_host]
        lt1 = sum(1 for r in Rs if r < 1.0)
        paired_concave[s_mid] = {"lt1": lt1, "max_R": round(max(Rs), 6), "p_exact": str(exact_binom_ge(lt1, 12))}
        rep_p = res["part1_live_null_law_exact_farkas"]["paired_within_host_cross_ratios"][k - 1]
        check(lt1 == rep_p["hosts_strictly_concave_lt_1"], f"paired scale {s_mid} count mismatch")
        check(abs(max(Rs) - rep_p["max_R"]) < 1e-5, f"paired scale {s_mid} max_R mismatch")
    check(paired_concave[128]["lt1"] == 12 and paired_concave[256]["lt1"] == 12, "Expected 12/12 at 128 & 256")

    # 2. Independent SymPy proof + 50 random rectangular matrices for SP-09 S_shed
    rng = random.Random(20261199)
    for trial in range(50):
        p_dim = rng.randint(5, 8)
        r1 = rng.randint(1, 3)
        r2 = rng.randint(2, 4)
        while True:
            Jk = sp.Matrix(r1, p_dim, lambda i, j: sp.Rational(rng.randint(-3, 3), rng.choice([1, 2])))
            if Jk.rank() == r1:
                break
        Jo = sp.Matrix(r2, p_dim, lambda i, j: sp.Rational(rng.randint(-3, 3), rng.choice([1, 2])))
        K_kk = Jk * Jk.T
        K_ko = Jk * Jo.T
        K_oo = Jo * Jo.T
        S_shed = K_oo - K_ko.T * K_kk.inv() * K_ko
        Pi_shed = sp.eye(p_dim) - Jk.T * K_kk.inv() * Jk
        check(S_shed == Jo * Pi_shed * Jo.T, f"Trial {trial}: S_shed != Jo Pi_shed Jo^T")
        W_shed = Pi_shed * Jo.T * Jo * Pi_shed
        for m in (1, 2, 3):
            check((W_shed**m).trace() == (S_shed**m).trace(), f"Trial {trial} m={m}: trace duality failed")

    # 3. LIVE heedle/core.py numerical bridge check! (ZERO Substitution Shadow!)
    sys.path.insert(0, str(HEEDLE))
    import heedle.core as hc
    sh = hc.Shape(F=6, H=4, M=2, centre=False)
    draw = hc.mulberry32(42)
    w = np.array([0.4 * (2.0 * draw() - 1.0) for _ in range(sh.P)], dtype=np.float64)
    enc_k = hc.Enc(idx=np.array([[0, 1], [2, 3], [4, 5]]), val=np.ones((3, 2)))
    enc_o = hc.Enc(idx=np.array([[0, 2], [1, 4], [3, 5], [0, 5]]), val=np.ones((4, 2)))
    Jk_np = hc.jacobian(sh, w, enc_k)
    Jo_np = hc.jacobian(sh, w, enc_o)
    d_hidden = hc.hidden_move(sh, w, enc_k, enc_o, radius=1.0, iterations=120)
    hidden_sq_norm = float(np.sum((Jo_np @ d_hidden) ** 2))
    S_shed_np = Jo_np @ Jo_np.T - (Jo_np @ Jk_np.T) @ np.linalg.solve(Jk_np @ Jk_np.T, Jk_np @ Jo_np.T)
    lam_max_S = float(np.linalg.eigvalsh(S_shed_np)[-1])
    heedle_rel_err = abs(hidden_sq_norm - lam_max_S) / lam_max_S
    check(heedle_rel_err < 1e-10, f"Live heedle hidden_move vs S_shed mismatch: rel_err={heedle_rel_err}")
    pin_leak = float(np.linalg.norm(Jk_np @ d_hidden))
    check(pin_leak < 1e-12, f"heedle hidden_move leaked onto pins: {pin_leak}")

    # 4. Stress-test probe_s3.exact_symmetric_inertia on hard zero-diag/indefinite + 30 random matrices vs SymPy real_roots!
    sys.path.insert(0, str(ARM5))
    s3_mod = importlib.import_module("probe_s3_weft_nullspace_schur_law")
    hard_cases = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, 0, 1], [0, 0, 2], [1, 2, 0]]),
        sp.Matrix([[0, 1, 2, 3], [1, 0, 4, 5], [2, 4, 0, 6], [3, 5, 6, 0]]),
        sp.Matrix([[0, 0, 0], [0, 0, 0], [0, 0, 0]]),
        sp.Matrix([[1, 2, 3], [2, 4, 6], [3, 6, 9]]),
        sp.Matrix([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -2], [0, 0, -2, 0]]),
    ]
    for idx_c, M_sp in enumerate(hard_cases):
        M_fr = [[Fraction(int(M_sp[i, j].p), int(M_sp[i, j].q)) for j in range(M_sp.cols)] for i in range(M_sp.rows)]
        check(s3_mod.exact_symmetric_inertia(M_fr) == independent_descartes_inertia(M_sp), f"hard case {idx_c}")
    for trial in range(30):
        n = rng.randint(2, 5)
        M_sp = sp.zeros(n, n)
        for i in range(n):
            for j in range(i, n):
                v = 0 if (i == j and rng.random() < 0.6) else rng.randint(-3, 3)
                M_sp[i, j] = v
                M_sp[j, i] = v
        M_fr = [[Fraction(int(M_sp[i, j])) for j in range(n)] for i in range(n)]
        check(s3_mod.exact_symmetric_inertia(M_fr) == independent_descartes_inertia(M_sp), f"rand trial {trial}")

    # 5. Live TF probe_count_tf.json + results_tf.summary.json + CBC budget-curve.json independent verification
    tf_path = WEFT / "experiments" / "gate-metric-calibration-2026-11-15" / "probe_count_tf.json"
    tf_sum_path = WEFT / "experiments" / "gate-metric-calibration-2026-11-15" / "results_tf.summary.json"
    cbc_path = WEFT / "experiments" / "committed-behaviour-change-2026-11-15" / "budget-curve.json"
    check(sha256_file(tf_path) == res["part3_live_tf_leverage_and_cbc_curve"]["probe_count_tf_sha256"], "tf SHA mismatch")
    check(sha256_file(cbc_path) == res["part3_live_tf_leverage_and_cbc_curve"]["cbc_budget_curve_sha256"], "cbc SHA mismatch")

    tf_data = json.loads(tf_path.read_text())
    tf_sum = json.loads(tf_sum_path.read_text())
    fail_seeds = set(tf_sum["H4_failing_seeds"])
    check(fail_seeds == {4, 5, 7}, f"H4 failing seeds mismatch: {fail_seeds}")
    fail_top5 = [h["top5_percent_share_of_squared_change"] for h in tf_data["hosts"] if h["seed"] in fail_seeds]
    pass_top5 = [h["top5_percent_share_of_squared_change"] for h in tf_data["hosts"] if h["seed"] not in fail_seeds]
    check(len(fail_top5) == 3 and len(pass_top5) == 3 and min(fail_top5) > max(pass_top5), "TF separation failed")

    cbc_data = json.loads(cbc_path.read_text())
    crossed = [p for p in cbc_data["pairs"] if p["crossed_tau"]]
    check(len(cbc_data["pairs"]) == 12 and len(crossed) == 1, "CBC crossing count mismatch")
    check(crossed[0]["pair"] == 1015 and crossed[0]["crossing_row"] == 40719, "CBC crossing pair/row mismatch")
    non_cross = [p for p in cbc_data["pairs"] if not p["crossed_tau"]]
    gains_100k_600k = []
    for p in non_cross:
        cp = {c["rows"]: c["best_change"] for c in p["checkpoints"]}
        gains_100k_600k.append(cp[600000] - cp[100000])
    max_gain_100k = max(gains_100k_600k)
    check(abs(max_gain_100k - res["part3_live_tf_leverage_and_cbc_curve"]["cbc_saturation_audit"]["max_gain_100k_to_600k_across_all_12"]) < 1e-6, "CBC gain mismatch")

    return {
        "null_law_bigint_2se_refuted": True,
        "null_law_max_violation_gt_1": round(float(max_violation), 6),
        "null_law_paired_concave": paired_concave,
        "sp09_50_random_exact_ok": 50,
        "live_heedle_hidden_move_rel_err": heedle_rel_err,
        "live_heedle_pin_leak": pin_leak,
        "exact_symmetric_inertia_hard_and_30_rand_ok": True,
        "tf_3v3_exact_perm_p": str(Fraction(1, math.comb(6, 3))),
        "cbc_verified_crossing_row": crossed[0]["crossing_row"],
        "cbc_max_gain_100k_600k": round(max_gain_100k, 8),
    }


def main() -> None:
    out = {
        "audit_023_probe_s1": audit_023_probe_s1(),
        "audit_024_probe_s2": audit_024_probe_s2(),
        "audit_025_probe_s3": audit_025_probe_s3(),
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
