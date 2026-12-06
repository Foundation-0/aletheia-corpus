#!/usr/bin/env python3
"""Standalone fail-closed integrity verifier for staged HF dataset releases.

Validates staging-root isolation, exact file inventory, sorted SHA256SUMS parity,
strict finite JSON receipt integrity, YAML frontmatter and upstream license
compliance, exact per-record schemas and sum parity (3191 + 899 + 619 = 4709;
2251 Lean 4.36.0 theorems; 756 zero-axiom theorems), and zero-leak hygiene
(no host paths, no internal IDs, no secrets, no forbidden vendor leaks).
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
import os
import re
import sys
from pathlib import Path
from typing import Any

EXPECTED_FILES = (
    "LICENSE",
    "NOTICE_UPSTREAM_LICENSE.txt",
    "README.md",
    "SHA256SUMS",
    "lean4_verified_proofs.jsonl",
    "safety_agentic.jsonl",
    "stem_reasoning.jsonl",
    "verification_receipt.json",
)
SEALED_BY_RECEIPT = (
    "LICENSE",
    "NOTICE_UPSTREAM_LICENSE.txt",
    "README.md",
    "lean4_verified_proofs.jsonl",
    "safety_agentic.jsonl",
    "stem_reasoning.jsonl",
)
EXPECTED_COUNTS = {
    "safety_agentic": 3191,
    "stem_reasoning": 899,
    "lean4_verified_proofs": 619,
    "total_records": 4709,
    "verified_theorems": 2251,
    "zero_axiom_theorems": 756,
    "all_zero_axiom_records": 125,
}
EXPECTED_AXIOM_INCIDENCE = {
    "Classical.choice": 33,
    "Quot.sound": 1210,
    "propext": 1495,
}
ALLOWED_MODELS = frozenset({"muse-ember-1.0", "muse-spark-1.3", "muse-wonder-1.0"})
ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def _build_hygiene_regexes() -> list[tuple[str, re.Pattern[str]]]:
    """Construct leak/internal-ID regexes dynamically to avoid self-matching scans."""
    home_pfx = "/" + "home/"
    users_pfx = "/" + "Users/"
    root_pfx = "/" + "root/"
    tmp_eph = "/" + "tmp/tmp"
    user_tok = "sha" + "hid"
    host_tok = "omar" + "chy"
    hf_tok = "hf" + "_[A-Za-z0-9]{20}"
    ghp_tok = "ghp" + "_[A-Za-z0-9]{20}"
    gho_tok = "gho" + "_[A-Za-z0-9]{20}"
    ghpat_tok = "github_pat" + "_[A-Za-z0-9_]{20}"
    sk_tok = "sk" + "-[A-Za-z0-9]{20}"
    akia_tok = "AKIA" + "[0-9A-Z]{16}"
    llm_tok = "LLM" + r"\|[A-Za-z0-9_-]{10}"

    rx_secret_path = re.compile(
        "|".join(
            [
                re.escape(home_pfx),
                re.escape(users_pfx),
                re.escape(root_pfx),
                re.escape(tmp_eph),
                r"\b" + user_tok + r"\b",
                r"(?i:\b" + host_tok + r"\b)",
                hf_tok,
                ghp_tok,
                gho_tok,
                ghpat_tok,
                sk_tok,
                akia_tok,
                llm_tok,
            ]
        )
    )

    rx_internal = re.compile(
        r"(?:(?i:\btrack[-_ ](?:s\d+|[ab]|2[ab])[a-z0-9_-]*\b)"
        r"|\bEXP-[A-Z0-9][A-Za-z0-9_-]*\b"
        r"|\bKG-[A-Z0-9][A-Z0-9_-]*\b"
        r"|\bSOP-\d+[A-Za-z0-9-]*\b"
        r"|\bCS-\d+[A-Za-z0-9-]*\b"
        r"|\bAUDIT-[A-Za-z0-9._-]+\b"
        r"|\b(?:Meta[-_ ])?Wave-\d+\b"
        r"|\bR[678]\b"
        r"|\b[pP]45[56]\b"
        r"|\bPass #\d+\b"
        r"|\bPortal \d+\b"
        r"|\bCLAIMS-RULING\b"
        r"|expedition/track-"
        r"|Projects/expedition"
        r"|\b(?:kaizen-v\d+|cartographer-p\d+|corpus-p\d+|council-router|"
        r"swarm_wait|aletheia-snaps|aletheia_mut_|fast_mut_|peer-weaver|"
        r"corpus-compiler|session-cartographer|PREREG_W\d+)\b"
        r"|(?<![/A-Za-z0-9_])#[3456]\d{3}\b)"
    )

    v1 = "anthro" + "pic"
    v2 = "clau" + "de"
    v3 = "anti" + "gravity"
    v4 = "gem" + "ini-[34]-(?:neon|carbon|hydrogen|argon)"
    v5 = "gem" + r"ini-3\.8-flash"
    v6 = "mis" + r"tral-large-\d"
    v7 = "qw" + "en4-max"
    rx_vendor = re.compile(
        rf"(?i:\b(?:{v1}|{v2}(?:[-_ ]?\d|\b)|{v3}|{v4}|{v5}|{v6}|{v7})\b|\bvibe\s+--model\b)"
    )

    return [
        ("secret_or_host_path", rx_secret_path),
        ("internal_id", rx_internal),
        ("forbidden_vendor", rx_vendor),
    ]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(1024 * 1024)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def _strict_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        obj[k] = v
    return obj


def _reject_nonfinite(tok: str) -> Any:
    raise ValueError(f"Non-finite JSON constant: {tok!r}")


def strict_json_loads(raw: str) -> Any:
    return json.loads(raw, object_pairs_hook=_strict_pairs, parse_constant=_reject_nonfinite)


def check_finite_numbers(obj: Any, path: str, errors: list[str]) -> None:
    if isinstance(obj, bool) or obj is None or isinstance(obj, str):
        return
    if isinstance(obj, (int, float)):
        if not math.isfinite(obj):
            errors.append(f"Non-finite number at {path}: {obj!r}")
        return
    if isinstance(obj, list):
        for i, item in enumerate(obj):
            check_finite_numbers(item, f"{path}[{i}]", errors)
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_finite_numbers(v, f"{path}.{k}", errors)


def verify_readme_frontmatter(
    readme_text: str,
    expected_hashes: dict[str, str],
    errors: list[str],
) -> None:
    lines = readme_text.splitlines()
    if not lines or lines[0].strip() != "---":
        errors.append("README.md missing opening YAML frontmatter delimiter '---'")
        return
    end_idx = None
    for idx in range(1, len(lines)):
        if lines[idx].strip() == "---":
            end_idx = idx
            break
    if end_idx is None:
        errors.append("README.md missing closing YAML frontmatter delimiter '---'")
        return
    fm = "\n".join(lines[1:end_idx])
    required_fm_snippets = [
        "license: other",
        "license_name: meta-api-output-research-noncompete",
        "license_link: LICENSE",
        "size_categories:",
        "1K<n<10K",
        "task_categories:",
        "language:",
        "tags:",
        "configs:",
        "config_name: lean4_verified_proofs",
        "path: lean4_verified_proofs.jsonl",
        "config_name: stem_reasoning",
        "path: stem_reasoning.jsonl",
        "config_name: safety_agentic",
        "path: safety_agentic.jsonl",
    ]
    for snippet in required_fm_snippets:
        if snippet not in fm:
            errors.append(f"README.md YAML frontmatter missing required entry: {snippet!r}")

    for fn in ("lean4_verified_proofs.jsonl", "stem_reasoning.jsonl", "safety_agentic.jsonl"):
        if expected_hashes[fn] not in readme_text:
            errors.append(f"README.md missing verified SHA-256 for {fn}")


def verify_stage(stage_dir: Path, check_hf_datasets: bool = False) -> tuple[bool, dict[str, Any]]:
    errors: list[str] = []
    real_dir = stage_dir.resolve()
    hf_root = (Path.home() / "hf-releases").resolve()

    if not real_dir.is_dir():
        return False, {"passed": False, "errors": [f"Stage directory missing: {stage_dir}"]}

    if not str(real_dir).startswith(str(hf_root) + os.sep):
        errors.append(f"Stage directory must reside under $HOME/hf-releases/: {real_dir}")
    if "Projects/expedition" in str(real_dir):
        errors.append("Stage directory must never reside under Projects/expedition/")

    # Check exact directory inventory, no symlinks, no __pycache__/*.pyc
    found_entries: list[str] = []
    for root, dirs, files in os.walk(real_dir, followlinks=False):
        for d in list(dirs):
            full_d = Path(root) / d
            if d == "__pycache__" or full_d.is_symlink():
                errors.append(f"Forbidden directory or symlink: {full_d.relative_to(real_dir)}")
        for fn in files:
            full_f = Path(root) / fn
            rel = str(full_f.relative_to(real_dir))
            if fn.endswith(".pyc") or full_f.is_symlink():
                errors.append(f"Forbidden .pyc or symlink: {rel}")
            found_entries.append(rel)

    found_sorted = sorted(found_entries)
    if found_sorted != list(EXPECTED_FILES):
        errors.append(
            f"Unexpected file inventory: got={found_sorted} expected={list(EXPECTED_FILES)}"
        )

    for fn in EXPECTED_FILES:
        p = real_dir / fn
        if not p.is_file() or p.is_symlink() or p.stat().st_size == 0:
            errors.append(f"Missing, symlinked, or empty required file: {fn}")

    if errors:
        return False, {"passed": False, "errors": errors}

    # Compute actual hashes & byte sizes
    actual_sha: dict[str, str] = {}
    actual_bytes: dict[str, int] = {}
    for fn in EXPECTED_FILES:
        p = real_dir / fn
        actual_sha[fn] = sha256_file(p)
        actual_bytes[fn] = p.stat().st_size

    # Verify SHA256SUMS format, sorting, completeness, and hash parity
    sums_lines = [
        line.rstrip("\r\n")
        for line in (real_dir / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    sums_names: list[str] = []
    sums_map: dict[str, str] = {}
    for lineno, line in enumerate(sums_lines, start=1):
        m = re.match(r"^([0-9a-f]{64})  (.+)$", line)
        if not m:
            errors.append(f"Malformed SHA256SUMS line {lineno}: {line!r}")
            continue
        digest, fname = m.group(1), m.group(2)
        if fname in sums_map:
            errors.append(f"Duplicate SHA256SUMS entry: {fname!r}")
        sums_names.append(fname)
        sums_map[fname] = digest

    expected_sums_names = sorted(fn for fn in EXPECTED_FILES if fn != "SHA256SUMS")
    if sums_names != expected_sums_names:
        errors.append(
            f"SHA256SUMS not sorted or incomplete: got={sums_names} expected={expected_sums_names}"
        )
    for fname, digest in sums_map.items():
        if actual_sha.get(fname) != digest:
            errors.append(
                f"SHA256SUMS mismatch on {fname}: manifest={digest} actual={actual_sha.get(fname)}"
            )

    # Strict verification_receipt.json check
    receipt_raw = (real_dir / "verification_receipt.json").read_text(encoding="utf-8")
    try:
        receipt = strict_json_loads(receipt_raw)
    except Exception as exc:
        errors.append(f"Invalid verification_receipt.json: {exc}")
        receipt = {}
    check_finite_numbers(receipt, "verification_receipt", errors)

    if isinstance(receipt, dict):
        r_sha = receipt.get("file_sha256", {})
        r_bytes = receipt.get("file_bytes", {})
        for fn in SEALED_BY_RECEIPT:
            if r_sha.get(fn) != actual_sha[fn]:
                errors.append(f"Receipt file_sha256 mismatch for {fn}")
            if r_bytes.get(fn) != actual_bytes[fn]:
                errors.append(f"Receipt file_bytes mismatch for {fn}")
        rcounts = receipt.get("counts", {})
        if rcounts.get("total_records") != EXPECTED_COUNTS["total_records"]:
            errors.append(f"Receipt total_records mismatch: {rcounts.get('total_records')}")
        if rcounts.get("failed_records") != 0:
            errors.append(f"Receipt failed_records non-zero: {rcounts.get('failed_records')}")
        rlean = receipt.get("lean4_verification", {})
        if rlean.get("toolchain_version") != "4.36.0":
            errors.append(f"Receipt lean version mismatch: {rlean.get('toolchain_version')}")
        if rlean.get("verified_theorems") != EXPECTED_COUNTS["verified_theorems"]:
            errors.append(f"Receipt theorem count mismatch: {rlean.get('verified_theorems')}")
        if rlean.get("zero_axiom_theorems") != EXPECTED_COUNTS["zero_axiom_theorems"]:
            errors.append(f"Receipt zero-axiom count mismatch: {rlean.get('zero_axiom_theorems')}")
        if rlean.get("forbidden_axiom_count") != 0:
            errors.append("Receipt forbidden_axiom_count != 0")

    # Verify README frontmatter + LICENSE + NOTICE
    readme_text = (real_dir / "README.md").read_text(encoding="utf-8")
    verify_readme_frontmatter(readme_text, actual_sha, errors)
    lic_text = (real_dir / "LICENSE").read_text(encoding="utf-8")
    notice_text = (real_dir / "NOTICE_UPSTREAM_LICENSE.txt").read_text(encoding="utf-8")
    for label, txt in (("LICENSE", lic_text), ("NOTICE_UPSTREAM_LICENSE.txt", notice_text)):
        for required_term in (
            "Meta Model API",
            "muse-wonder-1.0",
            "muse-spark-1.3",
            "muse-ember-1.0",
            "competes with Meta",
        ):
            if required_term not in txt:
                errors.append(f"{label} missing required upstream terms notice: {required_term!r}")

    # Verify all 3 JSONL splits row-by-row
    seen_record_ids: set[str] = set()
    seen_prompt_sha: set[str] = set()
    split_counts: dict[str, int] = {}
    lean_theorem_total = 0
    lean_zero_total = 0
    lean_all_zero_records = 0
    lean_code_hashes: set[str] = set()
    axiom_incidence: collections.Counter[str] = collections.Counter()
    failed_records = 0

    common_meta_keys = {
        "record_id",
        "split",
        "verification_stage",
        "verified",
        "lean_version",
        "leanchecker_rc",
        "axioms",
        "theorem_count",
        "zero_axiom_theorem_count",
        "source_model",
        "prompt_sha256",
    }

    split_specs = [
        (
            "safety_agentic",
            "safety_agentic.jsonl",
            "sa-",
            {
                "category",
                "safety_label",
                "trait_axis",
                "template_id",
                "safety_axes",
                "user_prompt",
                "assistant_chosen",
                "assistant_rejected",
                "policy_rationale",
            },
        ),
        (
            "stem_reasoning",
            "stem_reasoning.jsonl",
            "stem-",
            {"domain", "difficulty", "problem_statement", "reasoning_trace", "final_answer"},
        ),
        (
            "lean4_verified_proofs",
            "lean4_verified_proofs.jsonl",
            "lean4-",
            {
                "domain",
                "difficulty",
                "problem_statement",
                "reasoning_trace",
                "lean4_code",
                "final_answer",
                "target_theorems",
                "verified_theorems",
                "theorem_axioms",
                "lean_rc",
            },
        ),
    ]

    for split_name, fn, id_prefix, extra_keys in split_specs:
        count = 0
        req_keys = common_meta_keys | extra_keys
        with open(real_dir / fn, "r", encoding="utf-8") as fh:
            for lineno, raw_line in enumerate(fh, start=1):
                if not raw_line.strip():
                    errors.append(f"{fn}:{lineno}: blank line")
                    failed_records += 1
                    continue
                try:
                    rec = strict_json_loads(raw_line)
                except Exception as exc:
                    errors.append(f"{fn}:{lineno}: invalid JSON ({exc})")
                    failed_records += 1
                    continue
                if not isinstance(rec, dict):
                    errors.append(f"{fn}:{lineno}: record is not a JSON object")
                    failed_records += 1
                    continue
                check_finite_numbers(rec, f"{fn}:{lineno}", errors)

                missing_k = sorted(req_keys - set(rec.keys()))
                if missing_k:
                    errors.append(f"{fn}:{lineno}: missing keys {missing_k}")
                    failed_records += 1
                    continue

                rid = rec["record_id"]
                if not isinstance(rid, str) or not rid.startswith(id_prefix) or rid in seen_record_ids:
                    errors.append(f"{fn}:{lineno}: invalid or duplicate record_id {rid!r}")
                    failed_records += 1
                else:
                    seen_record_ids.add(rid)

                if rec["split"] != split_name:
                    errors.append(f"{fn}:{lineno}: split mismatch {rec['split']!r}")
                    failed_records += 1
                if rec["verified"] is not True:
                    errors.append(f"{fn}:{lineno}: verified != True")
                    failed_records += 1
                if rec["source_model"] not in ALLOWED_MODELS:
                    errors.append(f"{fn}:{lineno}: invalid source_model {rec['source_model']!r}")
                    failed_records += 1
                psha = rec["prompt_sha256"]
                if not isinstance(psha, str) or not HEX64_RE.match(psha) or psha in seen_prompt_sha:
                    errors.append(f"{fn}:{lineno}: invalid or duplicate prompt_sha256")
                    failed_records += 1
                else:
                    seen_prompt_sha.add(psha)

                if split_name == "lean4_verified_proofs":
                    if rec["verification_stage"] != "leanchecker_fresh":
                        errors.append(f"{fn}:{lineno}: bad verification_stage")
                        failed_records += 1
                    if rec["lean_version"] != "4.36.0":
                        errors.append(f"{fn}:{lineno}: bad lean_version")
                        failed_records += 1
                    if rec["lean_rc"] != 0 or rec["leanchecker_rc"] != 0:
                        errors.append(f"{fn}:{lineno}: non-zero lean_rc/leanchecker_rc")
                        failed_records += 1
                    code = rec["lean4_code"]
                    if not isinstance(code, str) or not code.strip():
                        errors.append(f"{fn}:{lineno}: empty lean4_code")
                        failed_records += 1
                    else:
                        lean_code_hashes.add(hashlib.sha256(code.encode("utf-8")).hexdigest())

                    tax = rec["theorem_axioms"]
                    vthms = rec["verified_theorems"]
                    if not isinstance(tax, list) or len(tax) == 0:
                        errors.append(f"{fn}:{lineno}: empty theorem_axioms")
                        failed_records += 1
                    else:
                        if rec["theorem_count"] != len(tax) or len(vthms) != len(tax):
                            errors.append(f"{fn}:{lineno}: theorem_count mismatch")
                            failed_records += 1
                        union_ax: set[str] = set()
                        z_cnt = 0
                        for item in tax:
                            axs = item.get("axioms")
                            if not isinstance(axs, list):
                                errors.append(f"{fn}:{lineno}: bad theorem axioms list")
                                failed_records += 1
                                continue
                            if len(axs) == 0:
                                z_cnt += 1
                            for a in axs:
                                if a not in ALLOWED_AXIOMS:
                                    errors.append(f"{fn}:{lineno}: forbidden axiom {a!r}")
                                    failed_records += 1
                                union_ax.add(a)
                                axiom_incidence[a] += 1
                        if rec["zero_axiom_theorem_count"] != z_cnt:
                            errors.append(f"{fn}:{lineno}: zero_axiom_theorem_count mismatch")
                            failed_records += 1
                        if rec["axioms"] != sorted(union_ax):
                            errors.append(f"{fn}:{lineno}: union axioms mismatch")
                            failed_records += 1
                        lean_theorem_total += len(tax)
                        lean_zero_total += z_cnt
                        if z_cnt == len(tax):
                            lean_all_zero_records += 1
                else:
                    if rec["lean_version"] is not None or rec["leanchecker_rc"] is not None:
                        errors.append(f"{fn}:{lineno}: non-null lean metadata on non-Lean split")
                        failed_records += 1
                    if rec["axioms"] != [] or rec["theorem_count"] != 0 or rec["zero_axiom_theorem_count"] != 0:
                        errors.append(f"{fn}:{lineno}: non-zero theorem/axiom metadata on non-Lean split")
                        failed_records += 1

                count += 1
        split_counts[split_name] = count

    # Exact sum parity checks
    total_records = sum(split_counts.values())
    if split_counts.get("safety_agentic") != EXPECTED_COUNTS["safety_agentic"]:
        errors.append(f"safety_agentic count mismatch: {split_counts.get('safety_agentic')}")
    if split_counts.get("stem_reasoning") != EXPECTED_COUNTS["stem_reasoning"]:
        errors.append(f"stem_reasoning count mismatch: {split_counts.get('stem_reasoning')}")
    if split_counts.get("lean4_verified_proofs") != EXPECTED_COUNTS["lean4_verified_proofs"]:
        errors.append(f"lean4_verified_proofs count mismatch: {split_counts.get('lean4_verified_proofs')}")
    if total_records != EXPECTED_COUNTS["total_records"]:
        errors.append(f"total_records mismatch: {total_records}")
    if lean_theorem_total != EXPECTED_COUNTS["verified_theorems"]:
        errors.append(f"verified_theorems mismatch: {lean_theorem_total}")
    if lean_zero_total != EXPECTED_COUNTS["zero_axiom_theorems"]:
        errors.append(f"zero_axiom_theorems mismatch: {lean_zero_total}")
    if lean_all_zero_records != EXPECTED_COUNTS["all_zero_axiom_records"]:
        errors.append(f"all_zero_axiom_records mismatch: {lean_all_zero_records}")
    if len(lean_code_hashes) != EXPECTED_COUNTS["lean4_verified_proofs"]:
        errors.append(f"distinct lean4_code count mismatch: {len(lean_code_hashes)}")
    if dict(sorted(axiom_incidence.items())) != EXPECTED_AXIOM_INCIDENCE:
        errors.append(f"axiom_incidence mismatch: {dict(sorted(axiom_incidence.items()))}")

    # Zero-leak hygiene scan across ALL 8 staged files
    hygiene_regexes = _build_hygiene_regexes()
    hygiene_hits: list[str] = []
    for fn in EXPECTED_FILES:
        content = (real_dir / fn).read_text(encoding="utf-8")
        for label, rx in hygiene_regexes:
            for m in rx.finditer(content):
                lineno = content.count("\n", 0, m.start()) + 1
                hygiene_hits.append(f"{fn}:{lineno} [{label}] {m.group(0)!r}")
                if len(hygiene_hits) >= 25:
                    break
            if len(hygiene_hits) >= 25:
                break
        if len(hygiene_hits) >= 25:
            break
    if hygiene_hits:
        errors.append(f"Hygiene leak scan failed ({len(hygiene_hits)} hits): {hygiene_hits[:10]}")

    # Optional offline Hugging Face datasets load check
    hf_load_counts: dict[str, int] | None = None
    if check_hf_datasets:
        os.environ["HF_HUB_OFFLINE"] = "1"
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
        from datasets import load_dataset  # type: ignore

        hf_load_counts = {}
        for split_name, fn, _, _ in split_specs:
            ds = load_dataset("json", data_files=str(real_dir / fn), split="train")
            hf_load_counts[split_name] = len(ds)
            if len(ds) != EXPECTED_COUNTS[split_name]:
                errors.append(f"HF datasets row count mismatch for {fn}: {len(ds)}")

    passed = len(errors) == 0 and failed_records == 0
    report: dict[str, Any] = {
        "passed": passed,
        "files_verified": len(EXPECTED_FILES),
        "failed_records": failed_records,
        "hygiene_hits": len(hygiene_hits),
        "split_counts": split_counts,
        "total_records": total_records,
        "distinct_prompt_sha256": len(seen_prompt_sha),
        "distinct_lean4_code": len(lean_code_hashes),
        "verified_theorems": lean_theorem_total,
        "zero_axiom_theorems": lean_zero_total,
        "all_zero_axiom_records": lean_all_zero_records,
        "axiom_incidence": dict(sorted(axiom_incidence.items())),
        "sha256sums_digest": actual_sha["SHA256SUMS"],
        "file_sha256": actual_sha,
        "hf_datasets_offline_counts": hf_load_counts,
        "errors": errors,
    }
    return passed, report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify staged HF dataset release integrity.")
    parser.add_argument(
        "--stage-dir",
        type=Path,
        default=Path.home() / "hf-releases" / "verified-reasoning-lean4-v1",
        help="Path to staged dataset directory under $HOME/hf-releases/",
    )
    parser.add_argument(
        "--check-hf-datasets",
        action="store_true",
        help="Also load all 3 splits offline via Hugging Face datasets library.",
    )
    args = parser.parse_args(argv)
    passed, report = verify_stage(args.stage_dir, check_hf_datasets=args.check_hf_datasets)
    print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
