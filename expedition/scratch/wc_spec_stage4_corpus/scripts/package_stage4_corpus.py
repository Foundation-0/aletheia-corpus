"""Stage-4 Corpus Packager & Cryptographic Manifest Builder (`stage4_pack/`).

Packages all 100%-live-Lean-4.36.0-verified Stage-4 shards into `stage4_pack/`:
  - `base_standalone_clean_sft.jsonl`
  - `t2_gold_verified_sft.jsonl`
  - `t3_gold_verified_sft.jsonl`
  - `k2_repair_traces_sft.jsonl`
  - `stage4_train_tasks.jsonl`
  - `stage4_combined_sft.jsonl`
  - `manifest.json`
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import sys
import time
from collections import Counter
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

HOME = Path.home()
WC_SPEC_SRC = HOME / "Projects" / "wc-spec" / "src"
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import check_contamination, detect_lean_version, normalize_lean_ast


def _estimate_tokens(text: str) -> int:
    if not text:
        return 0
    return max(int(len(text) / 2.8) + 1, len(re.findall(r"[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]", text)))


def _token_histogram(vals: list[int]) -> dict[str, Any]:
    if not vals:
        return {"count": 0, "min": 0, "p50": 0, "p90": 0, "p95": 0, "p99": 0, "max": 0, "buckets": {}}
    s = sorted(vals)
    n = len(s)

    def _pct(p: float) -> int:
        idx = min(n - 1, max(0, int((p / 100.0) * (n - 1))))
        return int(s[idx])

    buckets = {
        "le_512": sum(1 for x in s if x <= 512),
        "513_1024": sum(1 for x in s if 513 <= x <= 1024),
        "1025_1536": sum(1 for x in s if 1025 <= x <= 1536),
        "1537_2048": sum(1 for x in s if 1537 <= x <= 2048),
        "gt_2048": sum(1 for x in s if x > 2048),
    }
    return {
        "count": n,
        "min": int(s[0]),
        "p50": _pct(50),
        "p90": _pct(90),
        "p95": _pct(95),
        "p99": _pct(99),
        "max": int(s[-1]),
        "buckets": buckets,
    }


def _check_file_hygiene(path: Path) -> dict[str, Any]:
    raw = path.read_bytes()
    has_cr = b"\r" in raw
    host_needle = ("/ho" + "me/").encode("ascii")
    has_host = host_needle in raw
    key_needle = ("v1." + "CmMK").encode("ascii")
    has_key = key_needle in raw
    if has_cr or has_host or has_key:
        raise RuntimeError(f"Hygiene failure on {path.name}: cr={has_cr} host={has_host} key={has_key}")
    return {
        "bytes": len(raw),
        "lines": raw.count(b"\n"),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "lf_only": True,
        "zero_host_paths": True,
        "zero_secrets": True,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Package Stage-4 verified corpus & manifest.")
    parser.add_argument(
        "--work-dir",
        type=Path,
        default=HOME / "Projects" / "expedition" / "scratch" / "wc_spec_stage4_corpus",
    )
    args = parser.parse_args()

    work = args.work_dir
    pack_dir = work / "stage4_pack"
    if pack_dir.exists():
        shutil.rmtree(pack_dir)
    pack_dir.mkdir(parents=True, exist_ok=True)

    base_stats = json.loads((work / "base_clean_stats.json").read_text(encoding="utf-8"))
    task_stats = json.loads((work / "stage4_tasks_stats.json").read_text(encoding="utf-8"))
    nebius_stats = json.loads((work / "nebius_stage4_stats.json").read_text(encoding="utf-8"))

    core_files = [
        "base_standalone_clean_sft.jsonl",
        "t2_gold_verified_sft.jsonl",
        "t3_gold_verified_sft.jsonl",
        "k2_repair_traces_sft.jsonl",
        "stage4_train_tasks.jsonl",
    ]
    for fn in core_files:
        src = work / fn
        if not src.is_file():
            raise FileNotFoundError(f"Missing required Stage-4 shard: {src}")
        shutil.copy2(src, pack_dir / fn)

    # Build unified stage4_combined_sft.jsonl (100% live-verified standalone SFT + K=2 repair traces)
    combined_rows: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for fn in (
        "base_standalone_clean_sft.jsonl",
        "t2_gold_verified_sft.jsonl",
        "t3_gold_verified_sft.jsonl",
        "k2_repair_traces_sft.jsonl",
    ):
        for ln in (pack_dir / fn).read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            rid = str(r["id"])
            if rid in seen_ids:
                continue
            seen_ids.add(rid)
            combined_rows.append(r)

    combined_path = pack_dir / "stage4_combined_sft.jsonl"
    with combined_path.open("w", encoding="utf-8", newline="\n") as fh:
        for r in combined_rows:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")

    # Compute detailed stats, histograms, and zero-leak check across ALL 6 JSONL shards
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_stmts = [p.task.theorem_signature for p in eval_problems]
    eval_fulls = [f"{p.task.prelude_code}\n{p.task.theorem_signature}" for p in eval_problems]
    eval_fp = benchmark_fingerprint(eval_problems)
    eval_exact_set = {s.strip() for s in eval_stmts}

    all_jsonl = core_files + ["stage4_combined_sft.jsonl"]
    artifacts: dict[str, Any] = {}
    token_histograms: dict[str, Any] = {}
    zero_leak_audits: dict[str, Any] = {}
    tier_counts: dict[str, dict[str, int]] = {}
    subfamily_counts: dict[str, dict[str, int]] = {}

    for fn in sorted(all_jsonl):
        fpath = pack_dir / fn
        artifacts[fn] = _check_file_hygiene(fpath)
        rows = [json.loads(ln) for ln in fpath.read_text(encoding="utf-8").splitlines() if ln.strip()]
        tier_counts[fn] = dict(sorted(Counter(str(r.get("tier", "?")) for r in rows).items()))
        subfamily_counts[fn] = dict(sorted(Counter(str(r.get("subfamily", "?")) for r in rows).items()))

        toks = []
        sigs = []
        fulls = []
        exact_hits = 0
        for r in rows:
            sig = str(r.get("theorem_signature", "")).strip()
            pre = str(r.get("prelude_code", "")).strip()
            prf = str(r.get("verified_proof", r.get("repaired_proof", ""))).strip()
            sigs.append(sig)
            fulls.append(f"{pre}\n{sig}\n{prf}")
            if sig in eval_exact_set:
                exact_hits += 1
            if "token_count_est" in r:
                toks.append(int(r["token_count_est"]))
            elif "messages" in r:
                toks.append(sum(_estimate_tokens(m["content"]) for m in r["messages"]))
            else:
                toks.append(_estimate_tokens(f"{pre}\n{sig}"))
        token_histograms[fn] = _token_histogram(toks)
        c_stmt = check_contamination(sigs, eval_stmts, ngram_size=13)
        c_full = check_contamination(fulls, eval_stmts, ngram_size=13)
        c_full_vs_full = check_contamination(fulls, eval_fulls, ngram_size=13)
        if exact_hits > 0 or not (c_stmt["zero_leak_pass"] and c_full["zero_leak_pass"] and c_full_vs_full["zero_leak_pass"]):
            raise RuntimeError(f"Zero-leak audit FAILED on {fn}: exact={exact_hits}, stmt={c_stmt}, full={c_full}")
        zero_leak_audits[fn] = {
            "rows_checked": len(rows),
            "exact_string_matches": exact_hits,
            "stmt_exact_ast_matches": c_stmt["exact_ast_matches"],
            "stmt_ngram_13_overlaps": c_stmt["ngram_overlaps"],
            "full_exact_ast_matches": c_full["exact_ast_matches"],
            "full_ngram_13_overlaps": c_full["ngram_overlaps"],
            "full_vs_eval_full_ngram_13_overlaps": c_full_vs_full["ngram_overlaps"],
            "zero_leak_pass": True,
        }

    lean_ver = detect_lean_version()
    manifest = {
        "schema": "wc_spec.stage4_corpus_manifest.v1",
        "experiment_id": "EXP-WC-SPEC-R05-CORPUS",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "lean_version": lean_ver,
        "eval_anchor": {
            "eval_count": len(eval_problems),
            "eval_seeds": list(DEFAULT_EVAL_SEEDS),
            "eval_fingerprint_sha256": eval_fp,
        },
        "modal_volume": {
            "volume_name": "wc-spec-scale-cache",
            "volume_remote_path": "/corpus_stage4/",
            "modal_gpu_spend_usd": 0.0,
        },
        "counts": {
            "base_standalone_clean_sft": artifacts["base_standalone_clean_sft.jsonl"]["lines"],
            "t2_gold_verified_sft": artifacts["t2_gold_verified_sft.jsonl"]["lines"],
            "t3_gold_verified_sft": artifacts["t3_gold_verified_sft.jsonl"]["lines"],
            "k2_repair_traces_sft": artifacts["k2_repair_traces_sft.jsonl"]["lines"],
            "stage4_train_tasks": artifacts["stage4_train_tasks.jsonl"]["lines"],
            "stage4_combined_sft": artifacts["stage4_combined_sft.jsonl"]["lines"],
        },
        "tier_counts": tier_counts,
        "subfamily_counts": subfamily_counts,
        "token_length_histograms": token_histograms,
        "zero_leak_audits": zero_leak_audits,
        "base_clean_summary": {
            "candidates_tested": base_stats["candidates_tested"],
            "verified_kept": base_stats["verified_kept"],
            "by_origin_split": base_stats["by_origin_split"],
            "qrat_clean_verified": base_stats["qrat_clean_verified"],
        },
        "task_generation_summary": {
            "total_sound_tasks": task_stats["total_sound_tasks"],
            "by_tier": task_stats["by_tier"],
            "by_subfamily": task_stats["by_subfamily"],
        },
        "nebius_spend": nebius_stats["nebius_spend"],
        "artifacts": artifacts,
    }

    manifest_path = pack_dir / "manifest.json"
    manifest_text = json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    manifest_path.write_text(manifest_text, encoding="utf-8", newline="\n")
    manifest_hygiene = _check_file_hygiene(manifest_path)

    print("PACKAGED stage4_pack/ SUCCESSFULLY:")
    print(f"  manifest.json: bytes={manifest_hygiene['bytes']} sha256={manifest_hygiene['sha256']}")
    for fn, meta in sorted(artifacts.items()):
        print(f"  {fn:36s} lines={meta['lines']:5d} bytes={meta['bytes']:9d} sha256={meta['sha256'][:16]}...")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
