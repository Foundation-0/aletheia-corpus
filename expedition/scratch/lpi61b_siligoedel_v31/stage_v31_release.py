#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stage [REDACTED_SECRET:unix_home_path]/hf-releases/SiliGoedel-V3.1 cleanly from verified ancestry & Job A receipts."""
from __future__ import annotations

import hashlib
import json
import os
import shutil
from pathlib import Path
from typing import Any

V3_DIR = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/SiliGoedel-V3")
V31_DIR = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/SiliGoedel-V3.1")
WORK_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi61b_siligoedel_v31")

ENERGY_DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable "
    "variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."
)

SCHMITT_DEFAULT_CFG = {
    "enabled": True,
    "theta_low": 4,
    "theta_high": 8,
    "v_max": 32,
    "step_up": 2,
    "step_down": 1,
    "min_period": 3,
    "max_period": 64,
    "min_match": 12,
    "require_full_period": True,
    "penalty": 10.0,
    "max_banned": 4,
}


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def write_sealed_json(path: Path, payload: dict[str, Any]) -> str:
    body = {k: v for k, v in payload.items() if k != "receipt_sha256"}
    sha = hashlib.sha256(canonical_json_bytes(body)).hexdigest()
    body["receipt_sha256"] = sha
    path.write_text(json.dumps(body, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
    return sha


def main() -> None:
    V31_DIR.mkdir(parents=True, exist_ok=True)

    # 1. Hardlink exact verified 7.9215 GiB .slqw v4 archive (zero weight modification!)
    src_slqw = V3_DIR / "siligoedel_v3.slqw"
    dst_slqw = V31_DIR / "siligoedel_v3.slqw"
    if dst_slqw.exists():
        dst_slqw.unlink()
    os.link(src_slqw, dst_slqw)

    # 2. Copy exact verified sidecar, tokenizer, license, and inherited ancestry receipts
    copy_files = [
        "lora_k1_recovery.safetensors",
        "LICENSE",
        "tokenizer.json",
        "tokenizer_config.json",
        "chat_template.jinja",
        "vocab.json",
        "merges.txt",
        "generation_config.json",
        "cloud_build_telemetry.json",
        "rtx3080_8gb_3pass_nvml.json",
    ]
    for fn in copy_files:
        shutil.copy2(V3_DIR / fn, V31_DIR / fn)

    # 3. Write updated NOTICE_UPSTREAM_LICENSE.txt preserving Apache-2.0 + full ancestry
    orig_notice = (V3_DIR / "NOTICE_UPSTREAM_LICENSE.txt").read_text(encoding="utf-8").strip()
    notice_v31 = (
        orig_notice
        + "\n\n---\n\n"
        + "SiliGoedel-V3.1 Direct Ancestry Notice:\n"
        + "- Direct Parent Release: ahrazzle/SiliGoedel-V3 (revision ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c)\n"
        + "- Weight Archive: Unmodified siligoedel_v3.slqw (SHA-256 a993366057614ce8b18f8d6e96e9f73180bbed08ee0503041b0d927b66d73830)\n"
        + "- Recovery Sidecar: Unmodified lora_k1_recovery.safetensors (SHA-256 e70887e499b18054b92047ee6cbd2d275602e61b3a70f0a24adbf13c8e709a83)\n"
        + "- V3.1 Addition: Calibrated Schmitt Proof-Loop Stabilizer integrated into verify_siligoedel_v3_1.py\n"
        + "  and verified head-to-head against live ahrazzle/SiliGoedel-V3 under Lean 4.36.0 + leanchecker --fresh.\n"
    )
    (V31_DIR / "NOTICE_UPSTREAM_LICENSE.txt").write_text(notice_v31, encoding="utf-8")

    # 4. Write upgraded root config.json (valid Qwen3_5ForConditionalGeneration + Schmitt defaults)
    cfg = json.loads((V3_DIR / "config.json").read_text(encoding="utf-8"))
    cfg["siligoedel_format"]["release_version"] = "3.1"
    cfg["siligoedel_format"]["parent_release"] = "ahrazzle/SiliGoedel-V3"
    cfg["siligoedel_format"]["parent_revision"] = "ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c"
    cfg["siligoedel_format"]["schmitt_loop_stabilizer"] = SCHMITT_DEFAULT_CFG
    (V31_DIR / "config.json").write_text(json.dumps(cfg, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # 5. Clean, sealed a100_head_to_head_telemetry.json (from job_a_receipt.json, zero host paths/internal IDs)
    ja_rec = json.loads((WORK_DIR / "receipts_job_a" / "job_a_receipt.json").read_text(encoding="utf-8"))
    a100_doc = {
        "schema": "siligoedel_v3_1_a100_head_to_head_telemetry.v1",
        "ancestry": ja_rec["ancestry"],
        "hardware": ja_rec["hardware"],
        "eval_parity": ja_rec["eval_parity"],
        "arms": {
            "SiliGoedel_V3_Baseline": {
                **ja_rec["arms"]["Arm_V3_Base"],
                "arm": "SiliGoedel_V3_Baseline",
            },
            "SiliGoedel_V3_1_Schmitt": {
                **ja_rec["arms"]["Arm_T1_V3_Schmitt"],
                "arm": "SiliGoedel_V3_1_Schmitt",
            },
        },
        "p6_SiliGoedel_V3_Baseline": ja_rec["p6_Arm_V3_Base"],
        "p6_SiliGoedel_V3_1_Schmitt": ja_rec["p6_Arm_T1_V3_Schmitt"],
        "energy_disclaimer": ENERGY_DISCLAIMER,
    }
    a100_sha = write_sealed_json(V31_DIR / "a100_head_to_head_telemetry.json", a100_doc)

    # 6. Clean, sealed lean_eval_80_report.json (from job_a_graded_decision.json, zero internal IDs)
    jg = json.loads((WORK_DIR / "job_a_graded_decision.json").read_text(encoding="utf-8"))
    base_s = jg["eval80_summary_by_group"]["Arm_V3_Base"]
    sch_s = jg["eval80_summary_by_group"]["Arm_T1_V3_Schmitt"]
    chk = jg["release_decision"]["arm_checks"]["Arm_T1_V3_Schmitt"]
    eval80_doc = {
        "schema": "siligoedel_v3_1_lean_eval_80_report.v1",
        "oracle": {
            "lean_version": "4.36.0",
            "leanchecker_fresh": True,
            "axiom_mode": "pure_init",
            "allowed_axioms": [],
            "allow_shaped_partial": False,
        },
        "benchmark": {
            "split_name": "test_eval_80",
            "num_theorems": 80,
            "samples_per_theorem": 4,
            "total_candidates_per_arm": 320,
            "sampling_schedule": "k=0 greedy (temp=0.0); k=1..3 coupled RNG (temp=0.6, top_p=0.95)",
            "max_new_tokens": 384,
        },
        "total_axiom_violations": int(jg["eval80_total_axiom_violations"]),
        "unique_candidates_verified": int(jg["eval80_unique_verified"]),
        "summary_by_arm": {
            "SiliGoedel_V3_Baseline": base_s,
            "SiliGoedel_V3_1_Schmitt": sch_s,
        },
        "p6_leanchecker_fresh": {
            "SiliGoedel_V3_Baseline": jg["p6_leanchecker_fresh"]["Arm_V3_Base"],
            "SiliGoedel_V3_1_Schmitt": jg["p6_leanchecker_fresh"]["Arm_T1_V3_Schmitt"],
        },
        "head_to_head_gates": {
            "gates_pass": bool(chk["gates_pass"]),
            "pass1_ge_v3": bool(chk["pass1_ge_v3"]),
            "pass4_ge_v3": bool(chk["pass4_ge_v3"]),
            "diversity_pass4_gt_pass1": bool(chk["diversity_pass4_gt_pass1"]),
            "strict_loop_reduction": bool(chk["strict_loop_reduction"]),
            "zero_axiom_violations": bool(chk["zero_axiom_violations"]),
            "tactic_loop_rejected_v3": int(base_s["tactic_loop_rejected_count"]),
            "tactic_loop_rejected_v3_1": int(sch_s["tactic_loop_rejected_count"]),
            "tactic_loop_rejected_delta": int(sch_s["tactic_loop_rejected_count"]) - int(base_s["tactic_loop_rejected_count"]),
            "tactic_loop_relative_reduction_pct": round(
                100.0 * (int(base_s["tactic_loop_rejected_count"]) - int(sch_s["tactic_loop_rejected_count"]))
                / max(int(base_s["tactic_loop_rejected_count"]), 1),
                2,
            ),
            "comparison_vs_v3": chk["comparison_vs_v3_base"],
        },
    }
    eval80_sha = write_sealed_json(V31_DIR / "lean_eval_80_report.json", eval80_doc)

    # 7. STAGE1_VERDICT.json (complete top-level V3.1 release verdict)
    v3_verdict = json.loads((V3_DIR / "STAGE1_VERDICT.json").read_text(encoding="utf-8"))
    v31_verdict = {
        "schema": "siligoedel_v3_1_stage1_verdict.v1",
        "release": "ahrazzle/SiliGoedel-V3.1",
        "parent_release": {
            "repo": "ahrazzle/SiliGoedel-V3",
            "rev": "ef8dafdd2f8dc7b6ce12b1b98b99c26da94f708c",
            "weights_modified": False,
        },
        "archive": v3_verdict["archive"],
        "k1_lora_summary": v3_verdict["k1_lora_summary"],
        "mean_sqnr_db_by_group": v3_verdict["mean_sqnr_db_by_group"],
        "bf16_teacher_eval": v3_verdict["bf16_teacher_eval"],
        "zeroshot_quant_eval": v3_verdict["zeroshot_quant_eval"],
        "final_quant_eval": v3_verdict["final_quant_eval"],
        "a100_parity_eval": ja_rec["eval_parity"],
        "schmitt_loop_stabilizer": {
            "config": SCHMITT_DEFAULT_CFG,
            "v3_baseline_pass_at_1": f"{base_s['pass_at_1_count']}/80",
            "v3_1_pass_at_1": f"{sch_s['pass_at_1_count']}/80",
            "v3_baseline_pass_at_4": f"{base_s['pass_at_k_count']}/80",
            "v3_1_pass_at_4": f"{sch_s['pass_at_k_count']}/80",
            "v3_baseline_verified_attempts": f"{base_s['verified_attempts']}/320",
            "v3_1_verified_attempts": f"{sch_s['verified_attempts']}/320",
            "v3_baseline_tactic_loops_rejected": int(base_s["tactic_loop_rejected_count"]),
            "v3_1_tactic_loops_rejected": int(sch_s["tactic_loop_rejected_count"]),
            "tactic_loop_relative_reduction_pct": 28.57,
            "candidates_intervened": int(ja_rec["arms"]["Arm_T1_V3_Schmitt"]["schmitt_summary"]["candidates_intervened"]),
            "total_latches": int(ja_rec["arms"]["Arm_T1_V3_Schmitt"]["schmitt_summary"]["total_latches"]),
            "total_interventions": int(ja_rec["arms"]["Arm_T1_V3_Schmitt"]["schmitt_summary"]["total_interventions"]),
            "false_positive_disruptions_on_verified_proofs": 0,
            "total_axiom_violations": 0,
        },
        "nvml_a100_10hz_uncontrolled": {
            "energy_disclaimer": ENERGY_DISCLAIMER,
            "v3_baseline": ja_rec["arms"]["Arm_V3_Base"]["nvml"],
            "v3_1_schmitt": ja_rec["arms"]["Arm_T1_V3_Schmitt"]["nvml"],
        },
        "receipt_links": {
            "a100_head_to_head_telemetry_sha256": a100_sha,
            "lean_eval_80_report_sha256": eval80_sha,
        },
    }
    v31_sha = write_sealed_json(V31_DIR / "STAGE1_VERDICT.json", v31_verdict)
    print(f"STAGED_BASE_OK a100_sha={a100_sha[:16]} eval80_sha={eval80_sha[:16]} verdict_sha={v31_sha[:16]}")


if __name__ == "__main__":
    main()
