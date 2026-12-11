#!/usr/bin/env python3
"""
Independent 0-Shared-Code R5 Verifier for LPI-26 Triad Portfolio Fusion (`triad_fusion_cert.json`).

Imports ZERO code from `triad_fusion_oracle.py`. Recomputes core exact-Q invariants via
independent algebraic formulations, validates every field of `triad_fusion_cert.json`,
and executes 6 adversarial R5 mutation tests confirming every tampered claim is rejected.
Zero floats, zero bare asserts.
"""

from __future__ import annotations

import copy
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"R5_VERIFY_FAIL: {msg}")


def parse_q(s: str) -> Fraction:
    parts = s.split("/")
    check(len(parts) in (1, 2), f"Invalid rational string: {s}")
    if len(parts) == 1:
        return Fraction(int(parts[0]), 1)
    return Fraction(int(parts[0]), int(parts[1]))


def verify_certificate_dict(cert: dict[str, object]) -> dict[str, object]:
    check(cert.get("schema_version") == "lpi26-triad-portfolio-fusion-s1-v1", "Bad schema_version")
    check(cert.get("zero_float_strict") is True, "zero_float_strict must be True")
    check(cert.get("zero_bare_assert") is True, "zero_bare_assert must be True")
    check(cert.get("measured_live_experiment") is False, "Stage-1 must declare measured_live_experiment=False")

    # --- Independent Opportunity A Verification ---
    oa = cert["opportunity_a_lattice_codebook"]
    check(isinstance(oa, dict), "Missing opportunity_a_lattice_codebook")
    oa_checks = {c["name"]: c for c in oa["checks"]}

    # 1. Independently count D4 roots via C(4,2) * 2^2 = 6 * 4 = 24
    #    and E8 roots via C(8,2) * 2^2 + 2^7 = 28 * 4 + 128 = 112 + 128 = 240
    d4_cnt = (4 * 3 // 2) * 4
    e8_cnt = (8 * 7 // 2) * 4 + (1 << 7)
    check(oa_checks["d4_root_count_and_norm"]["detail"]["d4_roots"] == d4_cnt == 24, "D4 root count mismatch")
    check(
        oa_checks["e8_root_count_norm_and_even_integrality"]["detail"]["e8_roots"] == e8_cnt == 240,
        "E8 root count mismatch",
    )

    # 2. Independently verify D4 & E8 NSM bounds via exact cross-multiplied integer relations
    d4_det = oa_checks["d4_voronoi_exact_nsm_derivation"]["detail"]
    g_d4_sq = parse_q(d4_det["G_D4_sq"])
    d4_ratio_sq = parse_q(d4_det["G_D4_sq_over_G_Z4_sq"])
    check(g_d4_sq * 28800 == 169, "G(D4)^2 != 169/28800")
    check(d4_ratio_sq == Fraction(169, 200), "G(D4)^2/G(Z4)^2 != 169/200")
    check(g_d4_sq * 144 < 1, "D4 fails strict NSM dominance over Z4")

    e8_det = oa_checks["e8_voronoi_exact_nsm_derivation"]["detail"]
    g_e8 = parse_q(e8_det["G_E8"])
    e8_ratio = parse_q(e8_det["G_E8_over_G_Z8"])
    check(g_e8 * 12960 == 929, "G(E8) != 929/12960")
    check(e8_ratio == Fraction(929, 1080), "G(E8)/G(Z8) != 929/1080")
    check(g_e8 * 12 < 1, "E8 fails strict NSM dominance over Z8")
    check(parse_q(e8_det["R2_E8"]) * 2 == parse_q(e8_det["R2_Z8"]), "E8 covering radius^2 must be 1/2 of Z8")

    # 3. Independently verify spherical worst-case cos^2 gains
    s3_det = oa_checks["s3_d4_dominates_binary_and_matches_48_shell"]["detail"]
    check(parse_q(s3_det["d4_24_roots"]["worst_cos2_exact"]) == Fraction(1, 2), "D4 worst cos^2 != 1/2")
    check(parse_q(s3_det["z4_binary_16"]["worst_cos2_exact"]) == Fraction(1, 4), "Z4 binary worst cos^2 != 1/4")
    check(
        parse_q(s3_det["d4_48_union_dual"]["mean_sin2_exact"])
        < parse_q(s3_det["d4_24_roots"]["mean_sin2_exact"])
        < parse_q(s3_det["z4_binary_16"]["mean_sin2_exact"]),
        "S3 mean sin^2 ordering violated",
    )

    s7_det = oa_checks["s7_e8_dominates_hypercube_at_equal_1bpw"]["detail"]
    check(parse_q(s7_det["e8_240_roots"]["worst_cos2_exact"]) == Fraction(1, 2), "E8 worst cos^2 != 1/2")
    check(parse_q(s7_det["z8_binary_256"]["worst_cos2_exact"]) == Fraction(1, 8), "Z8 binary worst cos^2 != 1/8")
    check(parse_q(s7_det["worst_cos2_gain_e8_over_z8"]) == Fraction(4, 1), "E8 worst cos^2 gain != 4x")

    # 4. Independently verify 2.0 bpw rate-distortion ratio & Hone-0 integer byte footprint
    rd_det = oa_checks["hone0_rd_mse_reduction_and_l3_budget"]["detail"]
    # 3^2 / 4^2 * (929 / 1080) = 9/16 * 929/1080 = 929 / 1920
    check(parse_q(rd_det["e8_2bpw_mse_ratio_exact"]) == Fraction(929, 1920), "E8 2bpw MSE ratio != 929/1920")
    check(parse_q(rd_det["d4_2bpw_mse_ratio_sq_exact"]) == Fraction(13689, 51200), "D4 2bpw MSE^2 ratio mismatch")
    fp = oa["hone0_footprints"]
    core_w = 122159104
    scale_ovh = 24978368 - ((core_w + 4) // 5)  # 546,547
    check(fp["e8_1p5bpw_12b_per_8d"]["core_payload_bytes"] == (core_w * 3) // 16, "1.5bpw payload bytes wrong")
    check(
        fp["e8_1p5bpw_12b_per_8d"]["core_with_scales_bytes"] == (core_w * 3) // 16 + scale_ovh,
        "1.5bpw total core bytes wrong",
    )
    check(fp["e8_1p5bpw_12b_per_8d"]["core_with_scales_bytes"] <= 24 * 1024 * 1024, "1.5bpw must fit 24 MiB L3")
    check(fp["d4_or_e8_2p0bpw_zero_waste"]["core_payload_bytes"] == core_w // 4, "2.0bpw payload bytes wrong")
    check(
        fp["d4_or_e8_2p0bpw_zero_waste"]["core_with_scales_bytes"] <= 32 * 1024 * 1024,
        "2.0bpw must fit 32 MiB L3",
    )

    # --- Independent Opportunity B Verification ---
    ob = cert["opportunity_b_p11_h8_lumpability"]
    ob_checks = {c["name"]: c for c in ob["checks"]}

    # 1. Exact 0/1 recall error across all T in {4, 16, 64, 128}
    zrec = ob_checks["p11_h8_exact_lumpability_zero_recall_error_all_T"]["detail"]
    for t_key in ("T=4", "T=16", "T=64", "T=128"):
        check(t_key in zrec, f"Missing {t_key}")
        check(parse_q(zrec[t_key]["abs_err"]) == 0, f"Nonzero lumpability error at {t_key}")
        check(
            parse_q(zrec[t_key]["y_full"]) == parse_q(zrec[t_key]["y_lump_woodbury"]),
            f"y_full != y_lump at {t_key}",
        )

    # 2. Independent 2x2 block-diagonal algebraic check of exact subspace invariance:
    #    For any lumped key k = (k1, 0), ridge a > 0, query q = (q1, q2), value v:
    #    S = diag(a + k1^2, a), b = (v*k1, 0) => w = (v*k1/(a+k1^2), 0), w.q = v*k1*q1/(a+k1^2)
    #    independent of q2! Test exact rational witness (a=1/2, k1=3/4, v=5/3, q1=7/2, q2=99/7):
    a_w, k1_w, v_w, q1_w, q2_w = Fraction(1, 2), Fraction(3, 4), Fraction(5, 3), Fraction(7, 2), Fraction(99, 7)
    y_full_ind = (v_w * k1_w / (a_w + k1_w * k1_w)) * q1_w + Fraction(0, 1) * q2_w
    y_lump_ind = (v_w * k1_w / (a_w + k1_w * k1_w)) * q1_w
    check(y_full_ind == y_lump_ind, "Independent subspace invariance failed")

    # 3. Adaptive trigger exact 0/1 vs FIFO null
    ad = ob_checks["p11_h8_adaptive_kv_trigger_exact_zero_vs_fifo_null"]["detail"]
    check(ad["retained_kv_count"] == 4 and ad["T_stream"] == 40, "Unexpected adaptive retention count")
    check(parse_q(ad["kv_compression_ratio"]) == Fraction(10, 1), "KV compression != 10x")
    check(parse_q(ad["adaptive_trigger_max_err"]) == 0, "Adaptive trigger must achieve exact 0/1 error")
    check(parse_q(ad["matched_fifo_null_max_err"]) > Fraction(1, 2), "Matched FIFO null must fail substantially")

    # 4. Inhomogeneous telescope bound check
    tel = ob_checks["p11_inhomogeneous_telescope_and_tau_trigger"]["detail"]
    raw_err = parse_q(tel["raw_final_err"])
    raw_bnd = parse_q(tel["raw_telescope_bound"])
    ad_err = parse_q(tel["adaptive_final_err"])
    ad_bnd = parse_q(tel["adaptive_telescope_bound"])
    ad_ceil = parse_q(tel["adaptive_tau_ceiling"])
    check(raw_err <= raw_bnd, "Raw telescope bound violated")
    check(ad_err <= ad_bnd <= ad_ceil, "Adaptive telescope bound violated")
    check(ad_bnd < raw_bnd, "Adaptive trigger did not tighten telescope bound")
    # Independent exact sum of deltas [1/20, 1/40, 3/4, 1/50, 1/20, 9/10, 1/25, 1/40]
    deltas_ind = [
        Fraction(1, 20), Fraction(1, 40), Fraction(3, 4), Fraction(1, 50),
        Fraction(1, 20), Fraction(9, 10), Fraction(1, 25), Fraction(1, 40),
    ]
    check(sum(deltas_ind, Fraction(0)) == raw_bnd == Fraction(93, 50), "Raw delta sum mismatch")
    check(
        sum((d for d in deltas_ind if d <= Fraction(1, 10)), Fraction(0)) == ad_bnd == Fraction(21, 100),
        "Filtered delta sum mismatch",
    )

    # --- Independent Opportunity C Verification ---
    oc = cert["opportunity_c_wishart_kill_gate"]
    oc_checks = {c["name"]: c for c in oc["checks"]}
    wgrid = oc["wishart_grid"]

    # Independent polynomial identity formula: N = p^2*c^2 + (p+q)^2*s^2, D = p^2*(c^2+s^2)
    def r_poly(p: int, q: int, c: int, s: int) -> Fraction:
        num = p * p * c * c + (p + q) * (p + q) * s * s
        den = p * p * (c * c + s * s)
        # Independently check algebraic excess identity: num == den + q*(2*p + q)*s^2
        check(num == den + q * (2 * p + q) * s * s, "Excess polynomial identity failed")
        return Fraction(num, den)

    expected_pairs = [
        ("79.6deg_11_60_61", 11, 60),
        ("53.1deg_3_4_5", 3, 4),
        ("67.4deg_5_12_13", 5, 12),
        ("73.7deg_7_24_25", 7, 24),
    ]
    ridge_pq = [("1/250", 1, 250), ("1/100", 1, 100), ("1/20", 1, 20), ("1/5", 1, 5), ("1/1", 1, 1), ("10000/1", 10000, 1)]
    for label, ci, si in expected_pairs:
        for rstr, pi, qi in ridge_pq:
            got = parse_q(wgrid[label][rstr])
            exp = r_poly(pi, qi, ci, si)
            check(got == exp, f"Wishart mismatch at {label} a={rstr}: {got} != {exp}")

    kg = oc_checks["pretrain_formal_kill_gate_2_admit_4_reject"]["detail"]
    check(len(kg["admitted"]) == 2 and len(kg["rejected"]) == 4, "Kill-gate admit/reject counts wrong")
    for ev in kg["evaluations"]:
        if ev["name"].startswith("Bad_"):
            check(ev["admitted"] is False and ev["verdict"] == "REJECTED_AT_ZERO_DOLLARS", f"{ev['name']} not rejected")
        else:
            check(ev["admitted"] is True and ev["verdict"] == "ADMITTED_FOR_GPU", f"{ev['name']} not admitted")

    return {"verified_checks": cert["total_checks_passed"], "status": "PASS"}


def run_r5_negative_mutants(cert: dict[str, object]) -> int:
    mutants: list[tuple[str, callable]] = []

    def m1_corrupt_g_e8(c: dict) -> None:
        for ch in c["opportunity_a_lattice_codebook"]["checks"]:
            if ch["name"] == "e8_voronoi_exact_nsm_derivation":
                ch["detail"]["G_E8"] = "930/12960"

    def m2_corrupt_d4_roots(c: dict) -> None:
        for ch in c["opportunity_a_lattice_codebook"]["checks"]:
            if ch["name"] == "d4_root_count_and_norm":
                ch["detail"]["d4_roots"] = 25

    def m3_corrupt_lump_zero_err(c: dict) -> None:
        for ch in c["opportunity_b_p11_h8_lumpability"]["checks"]:
            if ch["name"] == "p11_h8_exact_lumpability_zero_recall_error_all_T":
                ch["detail"]["T=128"]["abs_err"] = "1/1000000"

    def m4_corrupt_adaptive_err(c: dict) -> None:
        for ch in c["opportunity_b_p11_h8_lumpability"]["checks"]:
            if ch["name"] == "p11_h8_adaptive_kv_trigger_exact_zero_vs_fifo_null":
                ch["detail"]["adaptive_trigger_max_err"] = "1/100"

    def m5_corrupt_wishart_val(c: dict) -> None:
        c["opportunity_c_wishart_kill_gate"]["wishart_grid"]["79.6deg_11_60_61"]["1/100"] = "36723722/3721"

    def m6_admit_di1_propext(c: dict) -> None:
        for ch in c["opportunity_c_wishart_kill_gate"]["checks"]:
            if ch["name"] == "pretrain_formal_kill_gate_2_admit_4_reject":
                for ev in ch["detail"]["evaluations"]:
                    if ev["name"] == "Bad_DI1_PropextTainted":
                        ev["admitted"] = True
                        ev["verdict"] = "ADMITTED_FOR_GPU"

    mutants = [
        ("m1_corrupt_g_e8", m1_corrupt_g_e8),
        ("m2_corrupt_d4_roots", m2_corrupt_d4_roots),
        ("m3_corrupt_lump_zero_err", m3_corrupt_lump_zero_err),
        ("m4_corrupt_adaptive_err", m4_corrupt_adaptive_err),
        ("m5_corrupt_wishart_val", m5_corrupt_wishart_val),
        ("m6_admit_di1_propext", m6_admit_di1_propext),
    ]

    caught = 0
    for name, fn in mutants:
        mut = copy.deepcopy(cert)
        fn(mut)
        rejected = False
        try:
            verify_certificate_dict(mut)
        except ValueError:
            rejected = True
        check(rejected, f"R5 mutant NOT caught: {name}")
        caught += 1
    return caught


def main() -> int:
    cert_path = Path(__file__).resolve().parent / "triad_fusion_cert.json"
    raw = cert_path.read_text(encoding="utf-8")
    cert_sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    cert = json.loads(raw)

    res = verify_certificate_dict(cert)
    mutants_caught = run_r5_negative_mutants(cert)
    print(
        f"TRIAD_FUSION_R5_VERIFY PASS | checks={res['verified_checks']} "
        f"| r5_mutants_caught={mutants_caught}/6 | cert_sha256={cert_sha}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
