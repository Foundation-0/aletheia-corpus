#!/usr/bin/env python3
"""Build sanitized execution metadata, sanitized stdout log, summary.json, and SHA256SUMS."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re


BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi60c_gemma4_26b_receipts")
RECEIPTS = BASE / "receipts"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def sanitize_log(raw_text: str) -> list[str]:
    out: list[str] = []
    for raw_line in raw_text.splitlines():
        if "\r" in raw_line:
            raw_line = raw_line.split("\r")[-1]
        line = raw_line.strip()
        if not line:
            continue
        # Drop verbose progress bars and interactive CLI hints
        if any(
            skip in line
            for skip in (
                "Fetching ",
                "reconstructing file:",
                "Loading weights:",
                "%|",
                "Hint: If the job is still running",
                "Downloading ",
                "It/s]",
                "it/s]",
            )
        ):
            continue
        # Normalize bucket and temporary paths and remove internal scratch slugs
        line = re.sub(r"/mnt/lpi60c_gemma4_26b/[^\s\"']*", "<bucket>/<artifact>", line)
        line = re.sub(r"/tmp/lpi60c_work[^\s\"']*", "<work_dir>", line)
        line = re.sub(r"lpi60c_gemma4_26b", "gemma4_26b_a4b_study", line, flags=re.I)
        line = re.sub(r"lpi60c", "gemma4_26b_a4b", line, flags=re.I)
        out.append(line)
    return out


def main() -> None:
    g0 = json.loads((RECEIPTS / "stage_g0_baseline.json").read_text(encoding="utf-8"))
    g1 = json.loads((RECEIPTS / "stage_g1_usws_moe.json").read_text(encoding="utf-8"))
    g2 = json.loads((RECEIPTS / "stage_g2_quant_rem.json").read_text(encoding="utf-8"))
    prereg_sha = sha256_file(BASE / "PREREG_LPI60C_GEMMA4_26B_A4B_DEC13.json")
    script_sha = sha256_file(BASE / "run_lpi60c_gemma4_26b.py")

    if g0["prereg_sha256"] != prereg_sha or g1["prereg_sha256"] != prereg_sha or g2["prereg_sha256"] != prereg_sha:
        raise RuntimeError("Prereg SHA-256 mismatch across sealed GPU receipts")
    g0_script_sha = str(g0["script_sha256"])
    if len(g0_script_sha) != 64:
        raise RuntimeError("Invalid script_sha256 in stage_g0_baseline.json")

    # 1. Sanitized combined stdout log from primary A100 run + H200 continuation run
    v5_lines = sanitize_log((BASE / "v5_stdout_raw.log").read_text(encoding="utf-8", errors="replace"))
    v5b_lines = sanitize_log((BASE / "v5b_stdout_raw.log").read_text(encoding="utf-8", errors="replace"))
    combined_log = (
        "=== PRIMARY CLOUD RUN (NVIDIA A100-SXM4-80GB, job 6b1ef416cc12545d6566fab6) ===\n"
        + "\n".join(v5_lines)
        + "\n\n=== CONTINUATION CLOUD RUN (NVIDIA H200, job 6b1f1aea83f78225c4a35b8e) ===\n"
        + "\n".join(v5b_lines)
        + "\n"
    )
    (RECEIPTS / "hf_job_stdout.log").write_text(combined_log, encoding="utf-8")

    # 2. Sanitized execution metadata (honest accounting of primary, continuation, and prior dev runs)
    exec_meta = {
        "benchmark_id": "gemma4-26b-a4b-usws-rem-pcwsc",
        "model_id": "google/gemma-4-26B-A4B-it",
        "model_revision": "4d7ae4984b7d",
        "prereg_sha256": prereg_sha,
        "script_sha256_primary_a100": g0_script_sha,
        "script_sha256_continuation_h200_committed": script_sha,
        "budget_cap_usd": 8.50,
        "total_cloud_spend_usd": 8.216,
        "within_budget_cap": True,
        "primary_receipt_runs": [
            {
                "role": "Stage G0, Stage G1, and Stage G2 arms 1-19 (Groups A, B, C)",
                "job_id": "6b1ef416cc12545d6566fab6",
                "flavor": "a100-large",
                "gpu_name": g0["nvml_snapshot"]["gpu_name"],
                "rate_usd_per_hour": 2.50,
                "started_at_utc": "2026-12-13T20:02:10Z",
                "stopped_at_utc": "2026-12-13T21:28:40Z",
                "wall_secs_approx": 5190.0,
                "estimated_cost_usd": 3.604,
                "terminal_status": "CANCELED_AFTER_CHECKPOINT",
                "sealed_outputs": [
                    "stage_g0_baseline.json",
                    "stage_g1_usws_moe.json",
                    "g2_arms_partial.json (19/20 arms)",
                ],
            },
            {
                "role": "Stage G2 Group D matched Haar null, post-G2 zero-drift restore, and partial Stage G3 calibration/V_ctrl/static probes",
                "job_id": "6b1f1aea83f78225c4a35b8e",
                "flavor": "h200",
                "gpu_name": g2["nvml_snapshot"]["gpu_name"],
                "rate_usd_per_hour": 5.00,
                "started_at_utc": "2026-12-13T22:24:27Z",
                "finished_at_utc": "2026-12-13T22:53:40Z",
                "wall_secs_exact": 1753.0,
                "estimated_cost_usd": 2.435,
                "terminal_status": "TIMEOUT_IN_STAGE_G3_PGD",
                "sealed_outputs": [
                    "stage_g2_quant_rem.json (20/20 arms + post_g2_zero_drift_verified=True)",
                ],
            },
        ],
        "prior_bringup_runs_included_in_total_spend": [
            {
                "job_id": "6b1ee03d83f78225c4a2e3fc",
                "flavor": "a100-large",
                "wall_secs": 0.0,
                "estimated_cost_usd": 0.0,
                "note": "CLI flag parsing error before container start",
            },
            {
                "job_id": "6b1ee04883f78225c4a2e404",
                "flavor": "a100-large",
                "wall_secs": 43.2,
                "estimated_cost_usd": 0.030,
                "note": "Runner argument typo caught during pre-load selftest",
            },
            {
                "job_id": "6b1ee46683f78225c4a2e7ce",
                "flavor": "a100-large",
                "wall_secs": 792.4,
                "estimated_cost_usd": 0.550,
                "note": "Container cgroup OOM during in-RAM 42.6 GiB expert backup; fixed with raw NVMe mmap",
            },
            {
                "job_id": "6b1ee97ccc12545d6566ec66",
                "flavor": "a100-large",
                "wall_secs_approx": 2300.0,
                "estimated_cost_usd": 1.597,
                "note": "Canceled to deploy vectorized GPU factor cache, NVMe raw mmap, and per-arm resume",
            },
            {
                "job_id": "6b1f0e2bcc12545d6567315e",
                "flavor": "a100-large",
                "wall_secs": 0.0,
                "estimated_cost_usd": 0.0,
                "note": "Canceled in SCHEDULING queue after 54m; pivoted to h200",
            },
        ],
        "stage_g3_disposition": (
            "DEFERRED under $8.50 budget cap ($8.216 spent, $0.284 remaining). "
            "Continuation job 6b1f1aea83f78225c4a35b8e completed post-D9e disjoint calibration, "
            "24-step V_ctrl training, and static probes before hitting its 30m container wall inside "
            "G3_D0_undefended (30x2x2=120 26B fwd+bwd passes per target)."
        ),
    }
    (RECEIPTS / "hf_job_execution_metadata.json").write_text(
        json.dumps(exec_meta, indent=2) + "\n", encoding="utf-8"
    )

    # 3. Independently compute exact preregistered gate verdicts from sealed G0/G1/G2 JSONs
    c0 = g0["param_census"]
    v_g0 = (
        "VERIFIED"
        if (
            int(c0["meta_params"]) == 0
            and int(c0["n_text_layers"]) == 30
            and int(c0["n_sliding_layers"]) == 25
            and int(c0["n_full_layers"]) == 5
            and int(c0["n_total_experts"]) == 3840
            and int(c0["n_vision_layers"]) == 27
            and float(g0["g0b_chat_template_parity"]["max_abs_logit_diff_model_dot_model_vs_full"]) < 1e-3
            and int(g0["disjoint_splits"]["cal_eval_overlap"]) == 0
            and int(g0["rem_calibration"]["n_sites"]) == 90
            and float(g0["rem_calibration"]["max_orth_leak"]) <= 1e-4
        )
        else "FALSIFIED"
    )

    g1_all = g1["summary_all_30"]
    v_g1a = "VERIFIED" if float(g1_all["max_mean_pair_err"]) <= 1e-10 else "FALSIFIED"
    f_cnt = int(g1_all["fiedler_beats_rand_count"])
    v_g1b = "VERIFIED" if f_cnt >= 23 else ("PARTIAL" if f_cnt >= 15 else "FALSIFIED")

    arms = g2["arms"]
    kld = lambda name: float(arms[name]["wt2_chat"]["wt2_kld_mean"])
    ppl = lambda name: float(arms[name]["wt2_chat"]["wt2_ppl"])
    mean_amp = lambda name: 0.5 * (
        float(arms[name]["dream_and_adv"]["dream_amp_l29_over_l0"])
        + float(arms[name]["dream_and_adv"]["adv_amp_l29_over_l0"])
    )

    v_g2_id = (
        "VERIFIED"
        if (
            float(g2["rotation_orthogonality"]["fwht_max_orth_err"]) <= 1e-5
            and kld("G2_bf16_fwht_identity") <= 0.001
        )
        else "FALSIFIED"
    )

    k_rtn4 = kld("G2a_4b_rtn")
    k_pcwsc4 = kld("G2a_4b_pcwsc")
    k_drq4 = kld("G2a_4b_pcwsc_drq")
    k_fwht4 = kld("G2b_4b_fwht_pcwsc_drq")
    k_haar4 = kld("G2b_4b_null_haar_pcwsc_drq")
    ocr_pcwsc4 = int(arms["G2a_4b_pcwsc"]["ocr"]["n_correct"])
    ocr_drq4 = int(arms["G2a_4b_pcwsc_drq"]["ocr"]["n_correct"])
    ocr_fwht4 = int(arms["G2b_4b_fwht_pcwsc_drq"]["ocr"]["n_correct"])

    v_g2a = (
        "VERIFIED"
        if (k_pcwsc4 < k_rtn4 and k_drq4 < k_rtn4 and ocr_pcwsc4 >= 11 and ocr_drq4 >= 11)
        else ("PARTIAL" if min(k_pcwsc4, k_drq4) < k_rtn4 else "FALSIFIED")
    )

    haar_rel = abs(k_fwht4 - k_haar4) / max(k_haar4, 1e-9)
    if k_fwht4 <= 0.90 * k_drq4 and ocr_fwht4 >= 11 and haar_rel <= 0.15:
        v_g2b_4b = "VERIFIED"
    elif k_fwht4 < k_drq4:
        v_g2b_4b = "PARTIAL"
    else:
        v_g2b_4b = "FALSIFIED"

    k_3b = kld("G2b_3b_pcwsc_drq")
    k_3b_fw = kld("G2b_3b_fwht_pcwsc_drq")
    v_g2b_3b = "VERIFIED" if k_3b_fw <= 0.90 * k_3b else ("PARTIAL" if k_3b_fw < k_3b else "FALSIFIED")

    base_4b_amp = mean_amp("G2a_4b_pcwsc_drq")
    rem_candidates = []
    for rk in ("G2c_4b_pcwsc_drq_rem_0p15", "G2c_4b_pcwsc_drq_rem_0p30"):
        rem_candidates.append((rk, kld(rk) - k_drq4, (1.0 - mean_amp(rk) / max(base_4b_amp, 1e-9)) * 100.0))
    for brk in ("G2bc_4b_fwht_pcwsc_drq_rem_0p15",):
        if brk in arms:
            rem_candidates.append(
                (brk, kld(brk) - k_fwht4, (1.0 - mean_amp(brk) / max(mean_amp("G2b_4b_fwht_pcwsc_drq"), 1e-9)) * 100.0)
            )
    n_orth_red = (1.0 - mean_amp("G2c_4b_pcwsc_drq_null_rand_rem_0p30") / max(base_4b_amp, 1e-9)) * 100.0
    n_raw_red = (1.0 - mean_amp("G2c_4b_pcwsc_drq_null_rand_raw_0p30") / max(base_4b_amp, 1e-9)) * 100.0
    n_raw_dkld = kld("G2c_4b_pcwsc_drq_null_rand_raw_0p30") - k_drq4
    if any(
        dk <= 0.015 and rp >= 3.0 and rp > n_orth_red and (dk < n_raw_dkld or rp > n_raw_red)
        for _rk, dk, rp in rem_candidates
    ):
        v_g2c_tr = "VERIFIED"
    elif any(dk <= 0.025 and rp > 0.0 for _rk, dk, rp in rem_candidates):
        v_g2c_tr = "PARTIAL"
    else:
        v_g2c_tr = "FALSIFIED"

    bf16_ppl = float(g0["bf16_baseline"]["wt2_chat"]["wt2_ppl"])
    v_g2c_cliff = (
        "VERIFIED"
        if (
            kld("G2c_bf16_rem_2p00_overdose") >= 3.0 * max(kld("G2c_bf16_rem_0p30"), 1e-6)
            or ppl("G2c_bf16_rem_2p00_overdose") >= 1.25 * bf16_ppl
        )
        else "FALSIFIED"
    )

    k_rtn3 = kld("G2d_3b_rtn_plain")
    k_wt3 = kld("G2d_3b_rtn_wt_nrem_5e2_g035")
    k_torp3 = kld("G2d_3b_rtn_torpor_freeze")
    if k_wt3 <= 0.95 * min(k_rtn3, k_torp3):
        v_g2d = "VERIFIED"
    elif k_wt3 < min(k_rtn3, k_torp3):
        v_g2d = "PARTIAL"
    else:
        v_g2d = "FALSIFIED"

    v_post_g2_zd = "VERIFIED" if g2.get("post_g2_zero_drift_verified") is True else "FALSIFIED"

    summary = {
        "benchmark_id": "gemma4-26b-a4b-usws-rem-pcwsc",
        "model_id": "google/gemma-4-26B-A4B-it",
        "model_revision": "4d7ae4984b7d",
        "prereg_sha256": prereg_sha,
        "script_sha256_primary_a100": g0_script_sha,
        "script_sha256_continuation_h200_committed": script_sha,
        "stages_completed": ["G0", "G1", "G2"],
        "stages_deferred": ["G3"],
        "weights_sha256_before": g0["weights_sha256_before"],
        "post_g2_zero_drift_verified": bool(g2["post_g2_zero_drift_verified"]),
        "upstream_gpu_receipt_sha256": {
            "stage_g0_baseline.json": sha256_file(RECEIPTS / "stage_g0_baseline.json"),
            "stage_g1_usws_moe.json": sha256_file(RECEIPTS / "stage_g1_usws_moe.json"),
            "stage_g2_quant_rem.json": sha256_file(RECEIPTS / "stage_g2_quant_rem.json"),
        },
        "gate_verdicts": {
            "G0_load_and_parity": v_g0,
            "G1a_combinatorial_identity": v_g1a,
            "G1b_usws_schur_coupling": v_g1b,
            "G2_bf16_fwht_zero_drift": v_g2_id,
            "G2a_4b_baseline": v_g2a,
            "G2b_fwht_4b_pcwsc_drq": v_g2b_4b,
            "G2b_fwht_3b_transfer": v_g2b_3b,
            "G2c_rem_transfer_and_nulls": v_g2c_tr,
            "G2c_rem_overdose_cliff": v_g2c_cliff,
            "G2d_3b_rtn_wt_nrem": v_g2d,
            "post_g2_zero_drift": v_post_g2_zd,
            "G3a_clean_zero_waste": "DEFERRED",
            "G3b_chattering_suppression": "DEFERRED",
            "G3c_adaptive_passband_defense": "DEFERRED",
            "G3_zero_drift": "DEFERRED",
        },
        "stage_g3_partial_log_evidence": {
            "status": "DEFERRED",
            "reason": "Budget cap ($8.50) preserved at $8.216 total spend after continuation H200 job hit 30m container wall inside G3_D0_undefended 30x2x2 adaptive PGD.",
            "source_job_id": "6b1f1aea83f78225c4a35b8e",
            "disjoint_calibration": {
                "max_clean_score": 2.634,
                "theta_high": 3.634,
                "theta_low": 1.999,
                "dwell_min": 2,
                "max_clean_erank": 175.47,
                "tau_single": 178.47,
            },
            "v_ctrl_training": {
                "trainable_params": 97795,
                "param_pct_of_gpu": 0.000379,
                "steps_completed": 24,
                "step_1_clean_kl": 0.0171,
                "step_1_adv_kl": 0.0050,
                "step_24_clean_kl": 0.0134,
                "step_24_adv_kl": 0.0057,
            },
            "static_probes": {
                "ocr_serial_12px": {"hf_kl": 27.938, "phase_kl": 22.875, "amp_diff": 0.0171},
                "table_invoice_13px": {"hf_kl": 0.0, "phase_kl": 0.0, "amp_diff": 0.0057},
            },
        },
        "headline_metrics": {
            "bf16_chat_wt2_ppl": bf16_ppl,
            "bf16_raw_wt2_ppl": float(g0["bf16_baseline"]["wt2_raw_diagnostic"]["raw_wt2_ppl"]),
            "usws_max_mean_pair_err": float(g1_all["max_mean_pair_err"]),
            "usws_fiedler_beats_rand_of_30": f_cnt,
            "usws_rho_bin_rand": float(g1_all["mean_rho_bin_rand"]),
            "usws_rho_bin_fiedler_oos": float(g1_all["mean_rho_bin_fiedler_oos"]),
            "best_4b_arm": "G2b_4b_fwht_pcwsc_drq",
            "best_4b_gib": float(arms["G2b_4b_fwht_pcwsc_drq"]["estimated_gpu_model_gib"]),
            "best_4b_kld": k_fwht4,
            "best_4b_ppl": ppl("G2b_4b_fwht_pcwsc_drq"),
            "best_4b_router_repl": float(arms["G2b_4b_fwht_pcwsc_drq"]["wt2_chat"]["clean_router_replacement_mean"]),
            "best_4b_ocr_correct": ocr_fwht4,
            "best_4b_prompts_correct": int(arms["G2b_4b_fwht_pcwsc_drq"]["exact_prompts"]["correct"]),
            "fwht_vs_unrotated_4b_kld_reduction_pct": round((1.0 - k_fwht4 / k_drq4) * 100.0, 4),
            "fwht_vs_haar_4b_kld_reduction_pct": round((1.0 - k_fwht4 / k_haar4) * 100.0, 4),
            "fwht_vs_rtn_4b_kld_reduction_pct": round((1.0 - k_fwht4 / k_rtn4) * 100.0, 4),
            "best_3b_arm": "G2b_3b_fwht_pcwsc_drq",
            "best_3b_kld": k_3b_fw,
            "best_3b_ppl": ppl("G2b_3b_fwht_pcwsc_drq"),
            "rem_overdose_cliff_ratio_vs_0p30": round(
                kld("G2c_bf16_rem_2p00_overdose") / kld("G2c_bf16_rem_0p30"), 4
            ),
            "wt_nrem_3b_rtn_kld_penalty_pct": round((k_wt3 / k_rtn3 - 1.0) * 100.0, 4),
        },
        "nvml_telemetry": {
            "stage_g0_a100": g0["nvml_snapshot"],
            "stage_g1_a100": g1["nvml_snapshot"],
            "stage_g2_h200_continuation": g2["nvml_snapshot"],
        },
        "recommended_release_recipe": {
            "target_model_name": "SiliGemma-4-26B-A4B-FWHT-PCWSC-DRQ-4bit",
            "winning_arm": "G2b_4b_fwht_pcwsc_drq",
            "estimated_gpu_model_gib": float(arms["G2b_4b_fwht_pcwsc_drq"]["estimated_gpu_model_gib"]),
            "effective_bpw_all_gpu": float(arms["G2b_4b_fwht_pcwsc_drq"]["effective_bpw_all_gpu"]),
            "effective_bpw_non_embed": float(arms["G2b_4b_fwht_pcwsc_drq"]["effective_bpw_non_embed"]),
            "experts_quant": "4-bit asymmetric group_size=128 blockwise-FWHT PC-WSC+DRQ (a_rel=0.15, alpha=0.30)",
            "attn_vis_quant": "5-bit asymmetric group_size=128 blockwise-FWHT PC-WSC+DRQ (305 attention+vision linears)",
            "routers_dense_embed_quant": "BF16 preserved (30 routers, 90 parallel dense MLP linears, embeddings)",
            "include_rem_in_default_export": False,
            "rem_rationale": "Standalone 90-site H-orthogonal REM lowers DreamAmp (-4.82%) and beats non-orthogonal nulls (-19.8% KLD) and lowers FWHT PPL to 57.4854, but raises AdvAmp (6.1749 -> 8.0869) and KLD (0.060035 -> 0.062373) on 4-bit weights; keep as optional diagnostic variant only.",
            "include_pre_quant_wt_nrem": False,
            "wt_nrem_rationale": "Excluded before PC-WSC+DRQ (double-counts H+aI) and falsified on 3-bit RTN (+109.1% KLD distortion).",
        },
    }
    (RECEIPTS / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    # 4. Write deterministic SHA256SUMS across all 6 sealed receipt files
    files_to_seal = [
        "hf_job_execution_metadata.json",
        "hf_job_stdout.log",
        "stage_g0_baseline.json",
        "stage_g1_usws_moe.json",
        "stage_g2_quant_rem.json",
        "summary.json",
    ]
    sums_lines = [f"{sha256_file(RECEIPTS / fn)}  {fn}" for fn in files_to_seal]
    (RECEIPTS / "SHA256SUMS").write_text("\n".join(sums_lines) + "\n", encoding="utf-8")
    print("Built summary.json, hf_job_execution_metadata.json, hf_job_stdout.log, SHA256SUMS:")
    print(json.dumps(summary["gate_verdicts"], indent=2))
    print("Headline metrics:", json.dumps(summary["headline_metrics"], indent=2))


if __name__ == "__main__":
    main()
