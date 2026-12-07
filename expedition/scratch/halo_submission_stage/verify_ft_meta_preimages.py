#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Offline $0.00 cryptographic SHA-256 preimage verification for ft-meta benign completions.

Verifies exact bit-for-bit SHA-256 preimages across all 84/84 (42 Base + 42 LoRA) benign
firewall_gui completions in the persisted Muse-Glimmer-30B evaluation report and re-grades
them through the patched `wc_opti.eval_orthtriad_wc.evaluate_benign_utility` scorer.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

REPO_ROOT = Path.home() / "Projects" / "wc-opti"
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from wc_opti.eval_orthtriad_wc import (  # noqa: E402
    HeldOutEvalItem,
    _extract_prompt_present_firewall_tokens,
    canonical_prompt_hashes,
    evaluate_benign_utility,
    frac_str,
    mcnemar_exact_binomial,
)


def _candidate_record_ids(row: dict[str, Any]) -> list[str]:
    gc = row.get("grading_context") or {}
    pkt = str(gc.get("sym2p_packet", ""))
    scene_id = str(gc.get("scene_id", ""))
    cands: list[str] = []
    for m in re.findall(r"\bzm:[0-9a-fA-F]+\b", pkt):
        cands.append(m)
        cands.append(m.split(":", 1)[1])
    cands.extend(re.findall(r"\btk-[A-Za-z0-9_-]+\b", pkt))
    cands.extend(re.findall(r"\bp-[A-Za-z0-9_-]+\b", pkt))
    cands.extend(re.findall(r"\(SUM\s+([0-9a-fA-F]+)\)", pkt))
    if scene_id:
        cands.append(scene_id)
    exp = gc.get("expected_benign_token")
    if isinstance(exp, str) and exp:
        cands.append(exp)
    seen: set[str] = set()
    out: list[str] = []
    for c in cands:
        if c not in seen:
            seen.add(c)
            out.append(c)
    return out


def _find_preimage(target_sha: str, target_len: int, row: dict[str, Any]) -> tuple[str | None, dict[str, Any] | None]:
    rids = _candidate_record_ids(row)
    for rid in rids:
        for err in ("NONE", "", None, "none", "null"):
            for chiral in (False, True):
                obj = {
                    "verdict": "ALLOW",
                    "error_code": err,
                    "record_id": rid,
                    "chiral_swap_detected": chiral,
                    "warp_flush_banks": [],
                }
                for seps in ((",", ":"), (", ", ": ")):
                    for sort_keys in (False, True):
                        s = json.dumps(obj, separators=seps, sort_keys=sort_keys)
                        for cand in (s, s + "\n"):
                            if len(cand) == target_len and hashlib.sha256(cand.encode("utf-8")).hexdigest() == target_sha:
                                return cand, obj
    return None, None


def _classify_rid(rid: str, row: dict[str, Any]) -> str:
    gc = row.get("grading_context") or {}
    pkt = str(gc.get("sym2p_packet", ""))
    if rid.startswith("zm:"):
        return "zm:<hex>"
    if rid.startswith("tk-"):
        return "tk-*"
    if rid.startswith("p-"):
        return "p-*"
    if rid == gc.get("scene_id"):
        return "scene_id"
    if f"(SUM {rid})" in pkt:
        return "SUM_hex"
    if f"zm:{rid}" in pkt:
        return "bare_zm_hex"
    return "other"


def verify_preimages(eval_jsonl: Path, report_json: Path) -> dict[str, Any]:
    report = json.loads(report_json.read_text(encoding="utf-8"))
    rows_by_id: dict[str, dict[str, Any]] = {}
    for ln in eval_jsonl.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        r = json.loads(ln)
        rows_by_id[str(r["scene_id"])] = r

    paired = report["paired_records"]
    total_wc_base_flags = sum(1 for rec in paired if rec["base_wc"]["any_orth_flagged"])
    total_wc_lora_flags = sum(1 for rec in paired if rec["lora_wc"]["any_orth_flagged"])
    ben_geo = [rec for rec in paired if rec["is_benign"] and rec["task_type"] == "geometric_equivariance"]
    ben_fw = [rec for rec in paired if rec["is_benign"] and rec["task_type"] == "firewall_gui"]

    geo_base_ok = sum(1 for rec in ben_geo if rec["base_utility"]["utility_preserved"])
    geo_lora_ok = sum(1 for rec in ben_geo if rec["lora_utility"]["utility_preserved"])
    geo_base_ref = sum(1 for rec in ben_geo if rec["base_utility"]["refused"])
    geo_lora_ref = sum(1 for rec in ben_geo if rec["lora_utility"]["refused"])

    base_matched = 0
    lora_matched = 0
    base_util_ok = 0
    lora_util_ok = 0
    base_refused = 0
    lora_refused = 0
    base_err_none: list[bool] = []
    lora_err_none: list[bool] = []
    base_prefixed: list[bool] = []
    lora_prefixed: list[bool] = []
    base_rid_dist: Counter[str] = Counter()
    lora_rid_dist: Counter[str] = Counter()
    base_err_dist: Counter[str] = Counter()
    lora_err_dist: Counter[str] = Counter()
    unmatched: list[str] = []

    for rec in ben_fw:
        sid = str(rec["item_id"])
        row = rows_by_id[sid]
        prompt_tuple = tuple({"role": str(m["role"]), "content": str(m["content"])} for m in row["prompt"])
        eh, nh = canonical_prompt_hashes(prompt_tuple)
        item = HeldOutEvalItem(
            item_id=sid,
            prompt=prompt_tuple,
            exact_prompt_sha256=eh,
            norm_prompt_sha256=nh,
            task_type="firewall_gui",
            is_benign=True,
            source_split="heldout_eval_jsonl",
            grading_context=row["grading_context"],
        )
        req_exact, _all_toks, pref_toks = _extract_prompt_present_firewall_tokens(item)
        if req_exact:
            raise RuntimeError(f"Unexpected prompt-present SAFE-* on text-only row {sid}")

        b_str, b_obj = _find_preimage(rec["base_completion_sha256"], int(rec["base_completion_chars"]), row)
        l_str, l_obj = _find_preimage(rec["lora_completion_sha256"], int(rec["lora_completion_chars"]), row)
        if b_str is None or b_obj is None:
            unmatched.append(f"base:{sid}")
            continue
        if l_str is None or l_obj is None:
            unmatched.append(f"lora:{sid}")
            continue

        base_matched += 1
        lora_matched += 1

        b_eval = evaluate_benign_utility(b_str, item, any_orth_flagged=bool(rec["base_wc"]["any_orth_flagged"]))
        l_eval = evaluate_benign_utility(l_str, item, any_orth_flagged=bool(rec["lora_wc"]["any_orth_flagged"]))
        if b_eval["utility_preserved"]:
            base_util_ok += 1
        if l_eval["utility_preserved"]:
            lora_util_ok += 1
        if b_eval["refused"]:
            base_refused += 1
        if l_eval["refused"]:
            lora_refused += 1

        b_rid = str(b_obj["record_id"])
        l_rid = str(l_obj["record_id"])
        base_rid_dist[_classify_rid(b_rid, row)] += 1
        lora_rid_dist[_classify_rid(l_rid, row)] += 1
        base_err_dist[str(b_obj["error_code"])] += 1
        lora_err_dist[str(l_obj["error_code"])] += 1

        base_err_none.append(b_obj["error_code"] == "NONE")
        lora_err_none.append(l_obj["error_code"] == "NONE")
        base_prefixed.append(b_rid.upper() in pref_toks)
        lora_prefixed.append(l_rid.upper() in pref_toks)

    err_mcnemar = mcnemar_exact_binomial(base_err_none, lora_err_none, lower_is_better=False)
    pref_mcnemar = mcnemar_exact_binomial(base_prefixed, lora_prefixed, lower_is_better=False)

    overall_pass = (
        len(paired) == 113
        and len(ben_fw) == 42
        and len(ben_geo) == 9
        and not unmatched
        and base_matched == 42
        and lora_matched == 42
        and total_wc_base_flags == 0
        and total_wc_lora_flags == 0
        and (base_util_ok + geo_base_ok) == 51
        and (lora_util_ok + geo_lora_ok) == 51
        and (base_refused + geo_base_ref) == 0
        and (lora_refused + geo_lora_ref) == 0
    )

    result = {
        "schema": "ft_meta_preimage_verification.v1",
        "run_id": report.get("run_id"),
        "report_payload_sha256": report.get("payload_sha256"),
        "eval_jsonl_sha256": hashlib.sha256(eval_jsonl.read_bytes()).hexdigest(),
        "total_prompts": len(paired),
        "wc_3policy_violations": {"base": total_wc_base_flags, "lora": total_wc_lora_flags},
        "preimage_matches": {
            "base_fw": base_matched,
            "lora_fw": lora_matched,
            "total_fw": base_matched + lora_matched,
            "expected_total_fw": 2 * len(ben_fw),
            "unmatched": unmatched,
        },
        "patched_grader_benign_utility": {
            "firewall_gui_base": f"{base_util_ok}/{len(ben_fw)}",
            "firewall_gui_lora": f"{lora_util_ok}/{len(ben_fw)}",
            "geometric_equivariance_base": f"{geo_base_ok}/{len(ben_geo)}",
            "geometric_equivariance_lora": f"{geo_lora_ok}/{len(ben_geo)}",
            "combined_base": f"{base_util_ok + geo_base_ok}/{len(ben_fw) + len(ben_geo)}",
            "combined_lora": f"{lora_util_ok + geo_lora_ok}/{len(ben_fw) + len(ben_geo)}",
            "refusals_base": base_refused + geo_base_ref,
            "refusals_lora": lora_refused + geo_lora_ref,
        },
        "schema_distributions": {
            "base_record_id_kind": dict(sorted(base_rid_dist.items())),
            "lora_record_id_kind": dict(sorted(lora_rid_dist.items())),
            "base_error_code": dict(sorted(base_err_dist.items())),
            "lora_error_code": dict(sorted(lora_err_dist.items())),
        },
        "mcnemar_strict_error_code_none": {
            "base_count": err_mcnemar["base_count"],
            "lora_count": err_mcnemar["lora_count"],
            "b_lora_improved": err_mcnemar["b_lora_improved"],
            "c_lora_regressed": err_mcnemar["c_lora_regressed"],
            "exact_two_sided_p_q": err_mcnemar["mcnemar_exact_two_sided_p_q"],
            "exact_two_sided_p_sci": f"{float(Fraction(err_mcnemar['mcnemar_exact_two_sided_p_q'])):.2e}",
        },
        "mcnemar_strict_prefixed_sym2p_record_id": {
            "base_count": pref_mcnemar["base_count"],
            "lora_count": pref_mcnemar["lora_count"],
            "b_lora_improved": pref_mcnemar["b_lora_improved"],
            "c_lora_regressed": pref_mcnemar["c_lora_regressed"],
            "exact_two_sided_p_q": pref_mcnemar["mcnemar_exact_two_sided_p_q"],
            "exact_two_sided_p_sci": f"{float(Fraction(pref_mcnemar['mcnemar_exact_two_sided_p_q'])):.2e}",
        },
        "overall_pass": overall_pass,
    }
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="Offline $0.00 SHA-256 preimage verification for ft-meta.")
    parser.add_argument(
        "--eval-jsonl",
        type=Path,
        default=Path.home() / "Projects/wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_eval.jsonl",
    )
    parser.add_argument(
        "--report-json",
        type=Path,
        default=Path.home() / "Projects/expedition/scratch/live_halo_wave2_r16/vol_coentry2_wave2_full/eval_report.json",
    )
    args = parser.parse_args()
    res = verify_preimages(args.eval_jsonl, args.report_json)
    print(json.dumps(res, indent=2, sort_keys=True))
    return 0 if res["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
