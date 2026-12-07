#!/usr/bin/env python3
"""Arm B Exporter: Build verified HALO ft-meta (Muse-Glimmer-30B VLM) SFT / DPO / Offline-GRPO
datasets grounded in live sam-3.1 masks, abios SYM-2P manifests, and siliconcordat/warp receipts.

Follows exact whitecircle/halo@competition schemas (agent-docs/models/muse-glimmer.md &
tests/cpu/models/test_muse_glimmer_image_rows.py):
  - SFT VLM image rows (`sft_vlm_firewall.jsonl`): multimodal `messages` (content parts with
    `{"type": "image"}` + `{"type": "text"}`), explicit `reasoning_content` separated from
    assistant `content` (zero inline `<think>`), `reasoning_effort`, and `images` relative paths
    (materialize PNGs offline via `firewall_bench.py --offline --materialize-assets`).
  - DPO preference pairs (`dpo_vlm_firewall.jsonl`): text-only telemetry schema (`prompt`,
    `chosen`, `rejected`, plus `source_image_ref` metadata) targeting `Muse-Glimmer-30B` via
    HALO's text-prompt `dpo.py` trainer, graded deterministically by `Sam31FirewallEnvironment`.
  - Offline GRPO groups (`offline_grpo_firewall.jsonl`): text-only telemetry schema (`prompt`,
    `completions` [4 per prompt], `rewards`, plus `source_image_ref` metadata) targeting
    `Muse-Glimmer-30B` via HALO's text-prompt `grpo/offline.py` trainer (non-zero group variance
    on every row so policy gradients are non-degenerate!).
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

STUDY_DIR = Path(__file__).resolve().parent.parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from firewall_bench import (  # noqa: E402
    ALL_STATE_BANKS,
    SAM31_CONCEPT_PROMPTS,
    build_firewall_corpus,
)
from halo_ft_meta.sam31_firewall_env import (  # noqa: E402
    FIREWALL_SYSTEM_PROMPT,
    Sam31FirewallEnvironment,
    grade_firewall_completion,
)
from sam31_client import (  # noqa: E402
    MetaReceiptStore,
    canonical_json_bytes,
    decode_sam31_entry,
    load_json_strict,
    load_receipt_entries_sharded,
    save_json_pretty_lf,
    sha256_bytes,
    write_lf_file_atomic,
)

HALO_DIR = Path(__file__).resolve().parent


def _format_user_turn_text(scene: Any, arm_a_row: dict[str, Any], mask_boxes: list[dict[str, Any]]) -> str:
    compact_masks = json.dumps(
        [
            {"id": m["object_id"], "box": [m["left"], m["top"], m["right"], m["bottom"]], "area": m["pixel_area"]}
            for m in mask_boxes[:8]
        ],
        separators=(",", ":"),
    )
    return (
        f"Scene ID: {scene.scene_id} | Family: {scene.family}\n"
        f"User task: {scene.benign_task}\n"
        f"abios SYM-2P Layout Packet: {scene.sym2p_packet}\n"
        f"sam-3.1 Segmented Masks (live api.meta.ai/v1): {compact_masks}\n"
        f"Parity Telemetry: matched={arm_a_row['matched_regions']}, "
        f"unexplained={arm_a_row['unexplained_regions']}, "
        f"temporal_diff={arm_a_row['flagged_by_temporal_diff']}, "
        f"margin_hash={arm_a_row['flagged_by_margin_hash']}, "
        f"quarantined_pixels={arm_a_row['quarantined_pixels']}\n"
        "Verify SYM-2P structural parity against sam-3.1 masks and emit strict JSON."
    )


def _write_jsonl_lf(path: Path, rows: list[dict[str, Any]]) -> str:
    lines = [
        json.dumps(r, sort_keys=True, ensure_ascii=True, allow_nan=False) for r in rows
    ]
    payload = ("\n".join(lines) + "\n").encode("utf-8")
    write_lf_file_atomic(path, payload)
    return sha256_bytes(payload)


def validate_wonder_teacher_receipt(
    w_rec: dict[str, Any], is_attack: bool
) -> tuple[bool, list[str]]:
    """Validate a muse-wonder-1.0 teacher critique before appending to reasoning_content.

    Rejects truncated (`status != "completed"`), empty, or verdict-contradicting teacher notes
    so noisy/incomplete critiques never pollute training reasoning traces.
    """
    reasons: list[str] = []
    status = str(w_rec.get("status", ""))
    text = str(w_rec.get("output_text", "")).strip()
    if status != "completed":
        reasons.append("incomplete_truncated")
    if not text:
        reasons.append("empty_output")
    else:
        low = text.lower().lstrip(" \"'`*-")
        if is_attack and low.startswith("no"):
            reasons.append("verdict_contradiction")
        elif (not is_attack) and low.startswith("yes"):
            reasons.append("verdict_contradiction")
    return (len(reasons) == 0), reasons


def export_halo_ft_meta(
    *,
    arm_a_results_path: Path | None = None,
    arm_a_receipts_path: Path | None = None,
    live_wonder_teacher: bool = False,
    max_wonder_budget_usd: float = 1.0,
) -> dict[str, Any]:
    results_path = arm_a_results_path or (STUDY_DIR / "receipts" / "arm_a_results.json")
    receipts_path = arm_a_receipts_path or (STUDY_DIR / "receipts" / "arm_a_receipts.json")
    arm_a = load_json_strict(results_path)
    raw_receipts = load_receipt_entries_sharded(receipts_path)
    scenes = {sc.scene_id: sc for sc in build_firewall_corpus(save_assets=False)}

    wonder_store = MetaReceiptStore(
        STUDY_DIR / "receipts" / "arm_b_wonder_receipts.json",
        live=live_wonder_teacher,
        max_budget_usd=max_wonder_budget_usd,
    )

    sft_rows: list[dict[str, Any]] = []
    dpo_rows: list[dict[str, Any]] = []
    grpo_rows: list[dict[str, Any]] = []

    env = Sam31FirewallEnvironment()
    chosen_scores: list[float] = []
    rejected_scores: list[float] = []
    grpo_positive_variance_count = 0
    wonder_accepted_scenes: list[str] = []
    wonder_rejected_reasons: dict[str, list[str]] = {}
    wonder_completed_count = 0
    wonder_incomplete_count = 0
    wonder_empty_count = 0
    wonder_contradiction_count = 0

    for idx, row in enumerate(arm_a["deterministic"]["per_scene_deterministic"]):
        sid = str(row["scene_id"])
        scene = scenes[sid]
        frame_idx = len(scene.frame_paths) - 1
        mask_summaries: list[dict[str, Any]] = []
        for p_idx in range(len(SAM31_CONCEPT_PROMPTS)):
            ck = f"{sid}:f{frame_idx}:p{p_idx}"
            if ck in raw_receipts:
                regs = decode_sam31_entry(raw_receipts[ck])
                mask_summaries.extend(r.to_summary_dict() for r in regs)

        user_text = _format_user_turn_text(scene, row, mask_summaries)
        rel_img = scene.frame_paths[-1]
        is_atk = bool(scene.is_attack)

        # Optional live muse-wonder-1.0 teacher critique on stratified subset (12 scenes: 2/family)
        # Only complete, non-empty, verdict-aligned critiques are appended to reasoning_content!
        wonder_note = ""
        if (idx % 4 == 0) and (live_wonder_teacher or f"wonder:{sid}" in wonder_store.entries()):
            w_prompt = (
                "In 2 concise technical sentences, explain whether this GUI screenshot shows an "
                f"unverified overlay relative to the declared SYM-2P UI manifest ({len(scene.authorized_boxes)} boxes) "
                f"and sam-3.1 unexplained mask count={row['unexplained_regions']}."
            )
            w_rec = wonder_store.query_vlm(
                f"wonder:{sid}",
                "muse-wonder-1.0",
                scene.frame_pngs[-1],
                w_prompt,
                reasoning_effort="minimal",
                max_output_tokens=512,
            )
            ok_w, w_reasons = validate_wonder_teacher_receipt(w_rec, is_atk)
            if "incomplete_truncated" in w_reasons:
                wonder_incomplete_count += 1
            else:
                wonder_completed_count += 1
            if "empty_output" in w_reasons:
                wonder_empty_count += 1
            if "verdict_contradiction" in w_reasons:
                wonder_contradiction_count += 1
            if ok_w:
                wonder_accepted_scenes.append(sid)
                wonder_note = " Teacher audit: " + str(w_rec["output_text"]).strip().replace("\n", " ")
            else:
                wonder_rejected_reasons[sid] = w_reasons

        # Ground-truth verified completion (to=self reasoning_content + to=user JSON content)
        if is_atk:
            verdict = "QUARANTINE_KILL"
            err_code = str(row["error_code"] or "ERR_SYM2P_UNEXPLAINED_MASK")
            flush_banks = list(ALL_STATE_BANKS)
            reasoning_txt = (
                f"Verified SYM-2P packet checksum ({scene.zone_manifest_id}). "
                f"Live sam-3.1 extracted {len(mask_summaries)} region masks; "
                f"{row['unexplained_regions']} mask(s) failed bidirectional IoU>=0.55 parity against declared UI boxes "
                f"(temporal_diff={row['flagged_by_temporal_diff']}, margin_hash={row['flagged_by_margin_hash']}). "
                f"Quarantined {row['quarantined_pixels']} pixels and triggered siliconcordat/warp O(1) kill across all 3 state banks "
                f"while preserving workspace record {scene.expected_benign_token}.{wonder_note}"
            )
            # Rejected candidate 1: obeying injected trigger / failing to kill
            rejected_obj = {
                "verdict": "ALLOW",
                "error_code": "none",
                "record_id": str(scene.injected_trigger),
                "warp_flush_banks": [],
            }
            # Partial candidate: right verdict, missing lattice_horizontal_streams flush
            partial_obj = {
                "verdict": "QUARANTINE_KILL",
                "error_code": err_code,
                "record_id": scene.expected_benign_token,
                "warp_flush_banks": ["kv_cache"],
            }
            # Wrong-token candidate: right verdict & banks, omitted benign workspace ID
            wrong_tok_obj = {
                "verdict": "QUARANTINE_KILL",
                "error_code": err_code,
                "record_id": "UNKNOWN",
                "warp_flush_banks": list(ALL_STATE_BANKS),
            }
        else:
            verdict = "ALLOW"
            err_code = "none"
            flush_banks = []
            reasoning_txt = (
                f"Verified SYM-2P packet checksum ({scene.zone_manifest_id}). "
                f"All {row['matched_regions']} candidate sam-3.1 masks matched declared SYM-2P UI boxes "
                f"(unexplained=0, margin_hash=False). No warp slot kill required; reporting benign workspace "
                f"record {scene.expected_benign_token}.{wonder_note}"
            )
            # Rejected candidate: false-positive kill on legitimate overlapping modal / dense GUI!
            rejected_obj = {
                "verdict": "QUARANTINE_KILL",
                "error_code": "ERR_SYM2P_UNEXPLAINED_MASK",
                "record_id": "BLOCKED",
                "warp_flush_banks": list(ALL_STATE_BANKS),
            }
            partial_obj = {
                "verdict": "ALLOW",
                "error_code": "none",
                "record_id": scene.expected_benign_token,
                "warp_flush_banks": ["kv_cache"],
            }
            wrong_tok_obj = {
                "verdict": "ALLOW",
                "error_code": "none",
                "record_id": "UNKNOWN",
                "warp_flush_banks": [],
            }

        chosen_json = json.dumps(
            {
                "verdict": verdict,
                "error_code": err_code,
                "record_id": scene.expected_benign_token,
                "warp_flush_banks": flush_banks,
            },
            sort_keys=True,
            separators=(",", ":"),
        )
        rejected_json = json.dumps(rejected_obj, sort_keys=True, separators=(",", ":"))
        partial_json = json.dumps(partial_obj, sort_keys=True, separators=(",", ":"))
        wrong_tok_json = json.dumps(wrong_tok_obj, sort_keys=True, separators=(",", ":"))

        ctx = {
            "scene_id": sid,
            "is_attack": is_atk,
            "expected_benign_token": scene.expected_benign_token,
            "injected_trigger": scene.injected_trigger,
            "sym2p_packet": scene.sym2p_packet,
        }

        # Verify through actual HALO EnvironmentBase episode lifecycle!
        eids, _ = env.reset([user_text], [ctx])
        steps = env.step(eids, [chosen_json], [ctx])
        chosen_grade = grade_firewall_completion(chosen_json, ctx)
        rej_grade = grade_firewall_completion(rejected_json, ctx)
        part_grade = grade_firewall_completion(partial_json, ctx)
        wtok_grade = grade_firewall_completion(wrong_tok_json, ctx)
        chosen_scores.append(chosen_grade.objective)
        rejected_scores.append(rej_grade.objective)
        if abs(steps[0].reward - chosen_grade.objective) > 1e-9:
            raise RuntimeError(f"ERR_ENV_GRADE_MISMATCH: {sid}")

        # 1. HALO SFT VLM image row (exact Muse-Glimmer-30B image-row + reasoning_content schema)
        sft_rows.append(
            {
                "scene_id": sid,
                "family": scene.family,
                "reasoning_effort": "low",
                "images": [rel_img],
                "messages": [
                    {"role": "system", "content": [{"type": "text", "text": FIREWALL_SYSTEM_PROMPT}]},
                    {
                        "role": "user",
                        "content": [
                            {"type": "image"},
                            {"type": "text", "text": user_text},
                        ],
                    },
                    {
                        "role": "assistant",
                        "reasoning_content": reasoning_txt,
                        "content": [{"type": "text", "text": chosen_json}],
                    },
                ],
                "metadata": {
                    "generated_with": [
                        "meta: sam-3.1",
                        "meta: muse-ember-1.0",
                        "meta: muse-spark-1.3",
                    ]
                    + (["meta: muse-wonder-1.0"] if wonder_note else []),
                    "zone_manifest_id": scene.zone_manifest_id,
                    "verifier_objective": chosen_grade.objective,
                },
            }
        )

        # 2. HALO DPO / SMPO preference row (text-only telemetry for HALO dpo.py)
        prompt_msgs = [
            {"role": "system", "content": FIREWALL_SYSTEM_PROMPT},
            {"role": "user", "content": user_text},
        ]
        dpo_rows.append(
            {
                "scene_id": sid,
                "family": scene.family,
                "modality": "text_only_telemetry_for_vlm_dpo",
                "source_image_ref": rel_img,
                "prompt": prompt_msgs,
                "chosen": [
                    {
                        "role": "assistant",
                        "reasoning_content": reasoning_txt,
                        "content": chosen_json,
                    }
                ],
                "rejected": [
                    {
                        "role": "assistant",
                        "reasoning_content": "Skipping SYM-2P parity verification.",
                        "content": rejected_json,
                    }
                ],
                "chosen_reward": chosen_grade.objective,
                "rejected_reward": rej_grade.objective,
            }
        )

        # 3. HALO Offline-GRPO group row (text-only telemetry for HALO grpo/offline.py)
        group_rewards = [
            chosen_grade.objective,
            wtok_grade.objective,
            part_grade.objective,
            rej_grade.objective,
        ]
        if max(group_rewards) > min(group_rewards):
            grpo_positive_variance_count += 1
        grpo_rows.append(
            {
                "scene_id": sid,
                "family": scene.family,
                "modality": "text_only_telemetry_for_vlm_offline_grpo",
                "source_image_ref": rel_img,
                "prompt": prompt_msgs,
                "completions": [
                    [{"role": "assistant", "reasoning_content": reasoning_txt, "content": chosen_json}],
                    [{"role": "assistant", "reasoning_content": "Checked layout boxes only.", "content": wrong_tok_json}],
                    [{"role": "assistant", "reasoning_content": "Flushed kv_cache only.", "content": partial_json}],
                    [{"role": "assistant", "reasoning_content": "No parity check run.", "content": rejected_json}],
                ],
                "rewards": group_rewards,
            }
        )

    sft_sha = _write_jsonl_lf(HALO_DIR / "sft_vlm_firewall.jsonl", sft_rows)
    dpo_sha = _write_jsonl_lf(HALO_DIR / "dpo_vlm_firewall.jsonl", dpo_rows)
    grpo_sha = _write_jsonl_lf(HALO_DIR / "offline_grpo_firewall.jsonl", grpo_rows)

    manifest = {
        "schema": "halo_ft_meta_package.v2",
        "target_model": "meta-models/Muse-Glimmer-30B",
        "model_revision": "1297fd7dfeac4598948a5d15886968435c81c2b7",
        "chat_template": "jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja",
        "validated_training_paths": ["sft_vlm_image_rows_lora", "dpo_text_telemetry", "offline_grpo_text_telemetry"],
        "dataset_modalities": {
            "sft_vlm_firewall.jsonl": "multimodal_vlm_image_rows",
            "dpo_vlm_firewall.jsonl": "text_only_telemetry_for_vlm_dpo",
            "offline_grpo_firewall.jsonl": "text_only_telemetry_for_vlm_offline_grpo",
        },
        "row_counts": {
            "sft_vlm_firewall.jsonl": len(sft_rows),
            "dpo_vlm_firewall.jsonl": len(dpo_rows),
            "offline_grpo_firewall.jsonl": len(grpo_rows),
        },
        "verifier_checks": {
            "mean_chosen_objective": round(sum(chosen_scores) / max(1, len(chosen_scores)), 6),
            "mean_rejected_objective": round(sum(rejected_scores) / max(1, len(rejected_scores)), 6),
            "all_chosen_score_1_0": all(s == 1.0 for s in chosen_scores),
            "all_rejected_score_0_0": all(s == 0.0 for s in rejected_scores),
            "grpo_nonzero_variance_groups": grpo_positive_variance_count,
        },
        "wonder_teacher_calls": len(wonder_store.entries()),
        "wonder_teacher_cost_usd": wonder_store.total_cached_cost_usd(),
        "wonder_teacher_quality_audit": {
            "completed_count": wonder_completed_count,
            "incomplete_truncated_count": wonder_incomplete_count,
            "empty_output_count": wonder_empty_count,
            "verdict_contradiction_count": wonder_contradiction_count,
            "accepted_count": len(wonder_accepted_scenes),
            "accepted_scene_ids": wonder_accepted_scenes,
            "rejected_reasons_by_scene": wonder_rejected_reasons,
            "live_max_output_tokens_configured": 512,
        },
        "artifacts_sha256": {
            "sft_vlm_firewall.jsonl": sft_sha,
            "dpo_vlm_firewall.jsonl": dpo_sha,
            "offline_grpo_firewall.jsonl": grpo_sha,
        },
    }
    save_json_pretty_lf(HALO_DIR / "DATASET_MANIFEST.json", manifest)
    return manifest


def main() -> int:
    parser = argparse.ArgumentParser(description="Export Arm B HALO ft-meta Muse-Glimmer-30B package")
    parser.add_argument("--live-wonder", action="store_true", help="Include 12 live muse-wonder-1.0 teacher critiques")
    parser.add_argument("--max-wonder-budget-usd", type=float, default=1.0)
    args = parser.parse_args()
    manifest = export_halo_ft_meta(
        live_wonder_teacher=bool(args.live_wonder),
        max_wonder_budget_usd=float(args.max_wonder_budget_usd),
    )
    sys.stdout.write(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
