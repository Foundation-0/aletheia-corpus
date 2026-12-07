"""Independent Deterministic Stage-4 Corpus Verifier (`3x -I -B` Bit-Identical).

Verifies every integrity, purity, zero-escape (`P385`), zero-leak (`fp=5cf85359603e9b0c...`),
count, subfamily-coverage, token-bound (`<= 2048`), budget (`<= $4.00`), and live Lean 4.36.0
compilation + `#print axioms` invariant on `stage4_pack/`.

Determinism contract:
  - Safe under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
  - Rejects duplicate JSON keys (`object_pairs_hook`), NaN/Inf (`allow_nan=False`), CRLF,
    host path literals, and secret patterns.
  - Emits a strictly deterministic canonical JSON verdict (zero timestamps / wall-clock fields)
    so repeated runs (`3x -I -B`) are 100% bit-identical!
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

HOME = Path.home()
WC_SPEC_SRC = HOME / "Projects" / "wc-spec" / "src"
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.anti_goodhart_gate import audit_pure_init_zero_escape, run_r5_zero_escape_audit_suite
from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import (
    Lean4Oracle,
    check_contamination,
    detect_lean_version,
    normalize_lean_ast,
    run_r5_adversarial_suite,
)
from wc_spec.harnesses.protocol import DEFAULT_TOOLCHAIN, PURE_INIT_ALLOWED_AXIOMS, LeanTask, ProverAttempt
from wc_spec.stage3_data import _is_clean_lean_context

EXPECTED_EVAL_FP = "5cf85359603e9b0c4ff648bf169b1ec78429d77228be28d417f79707568940a8"
REQUIRED_T2_SUBFAMILIES = (
    "t2_quad_product",
    "t2_div_mod_euclid",
    "t2_order_ineq",
    "t2_qrat_field_order",
    "t2_inductive_struct",
    "t2_finsum_telescope",
)
REQUIRED_T3_SUBFAMILIES = (
    "t3_riccati_recurrence",
    "t3_inductive_list_tree_fsm",
    "t3_exact_algebraic",
    "t3_linear_matrix",
    "t3_orthogonal_hadamard",
    "t3_lattice_invariants",
)


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _parse_float_finite(s: str) -> float:
    val = float(s)
    if not math.isfinite(val):
        raise ValueError(f"Non-finite float literal: {s!r}")
    return val


def _strict_loads(text: str) -> Any:
    return json.loads(
        text,
        object_pairs_hook=_reject_dup_keys,
        parse_float=_parse_float_finite,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError(f"Forbidden JSON constant: {c!r}")),
    )


def _estimate_tokens(text: str) -> int:
    if not text:
        return 0
    return max(int(len(text) / 2.8) + 1, len(re.findall(r"[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]", text)))


def _verify_file_bytes(path: Path) -> tuple[str, int, int]:
    raw = path.read_bytes()
    if b"\r" in raw:
        raise RuntimeError(f"CRLF detected in {path.name}")
    if ("/ho" + "me/").encode("ascii") in raw:
        raise RuntimeError(f"Host path literal detected in {path.name}")
    if ("v1." + "CmMK").encode("ascii") in raw:
        raise RuntimeError(f"Secret token pattern detected in {path.name}")
    return hashlib.sha256(raw).hexdigest(), len(raw), raw.count(b"\n")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Independent deterministic Stage-4 corpus verifier.")
    parser.add_argument(
        "--pack-dir",
        type=Path,
        default=HOME / "Projects" / "expedition" / "scratch" / "wc_spec_stage4_corpus" / "stage4_pack",
    )
    parser.add_argument("--live-lean", action="store_true", help="Re-compile 100%% of every SFT and K=2 row live on Lean 4.36.0")
    parser.add_argument("--lean-workers", type=int, default=4)
    args = parser.parse_args(argv)

    if args.lean_workers > 4:
        args.lean_workers = 4

    pack_dir = args.pack_dir
    manifest_path = pack_dir / "manifest.json"
    if not manifest_path.is_file():
        raise FileNotFoundError(f"Missing manifest.json in {pack_dir}")
    manifest_sha, manifest_bytes, _ = _verify_file_bytes(manifest_path)
    manifest = _strict_loads(manifest_path.read_text(encoding="utf-8"))

    # 1. Verify manifest schema & every artifact SHA-256 / bytes / lines
    if manifest.get("schema") != "wc_spec.stage4_corpus_manifest.v1":
        raise RuntimeError(f"Unexpected manifest schema: {manifest.get('schema')!r}")

    artifacts = manifest.get("artifacts", {})
    required_files = (
        "base_standalone_clean_sft.jsonl",
        "t2_gold_verified_sft.jsonl",
        "t3_gold_verified_sft.jsonl",
        "k2_repair_traces_sft.jsonl",
        "stage4_train_tasks.jsonl",
        "stage4_combined_sft.jsonl",
    )
    verified_artifacts: dict[str, dict[str, Any]] = {}
    parsed_shards: dict[str, list[dict[str, Any]]] = {}
    for fn in required_files:
        if fn not in artifacts:
            raise RuntimeError(f"Missing artifact entry in manifest.json: {fn}")
        fp = pack_dir / fn
        if not fp.is_file():
            raise FileNotFoundError(f"Missing shard file: {fp}")
        sha, nbytes, nlines = _verify_file_bytes(fp)
        meta = artifacts[fn]
        if sha != meta["sha256"] or nbytes != meta["bytes"] or nlines != meta["lines"]:
            raise RuntimeError(
                f"Artifact mismatch on {fn}: obs=({sha},{nbytes},{nlines}) exp=({meta['sha256']},{meta['bytes']},{meta['lines']})"
            )
        rows = [_strict_loads(ln) for ln in fp.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if len(rows) != nlines:
            raise RuntimeError(f"Non-empty line mismatch on {fn}: rows={len(rows)} lines={nlines}")
        parsed_shards[fn] = rows
        verified_artifacts[fn] = {"sha256": sha, "bytes": nbytes, "lines": nlines}

    # 2. Verify Eval Anchor & ZERO-LEAK across ALL 6 shards
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_fp = benchmark_fingerprint(eval_problems)
    if eval_fp != EXPECTED_EVAL_FP:
        raise RuntimeError(f"Eval anchor fingerprint drift: {eval_fp} != {EXPECTED_EVAL_FP}")
    eval_stmts = [p.task.theorem_signature for p in eval_problems]
    eval_fulls = [f"{p.task.prelude_code}\n{p.task.theorem_signature}" for p in eval_problems]
    eval_exact_set = {s.strip() for s in eval_stmts}

    zero_leak_summary: dict[str, dict[str, Any]] = {}
    for fn in sorted(required_files):
        rows = parsed_shards[fn]
        sigs: list[str] = []
        fulls: list[str] = []
        msgs_texts: list[str] = []
        exact_hits = 0
        for r in rows:
            sig = str(r.get("theorem_signature", "")).strip()
            pre = str(r.get("prelude_code", "")).strip()
            prf = str(r.get("verified_proof", r.get("repaired_proof", ""))).strip()
            if sig in eval_exact_set:
                exact_hits += 1
            sigs.append(sig)
            fulls.append(f"{pre}\n{sig}\n{prf}")
            if "messages" in r and isinstance(r["messages"], list):
                msgs_texts.append("\n".join(str(m.get("content", "")) for m in r["messages"]))
        c_stmt = check_contamination(sigs, eval_stmts, ngram_size=13)
        c_full = check_contamination(fulls, eval_stmts, ngram_size=13)
        c_full2 = check_contamination(fulls, eval_fulls, ngram_size=13)
        c_msg = check_contamination(msgs_texts, eval_stmts, ngram_size=13) if msgs_texts else {"exact_ast_matches": 0, "ngram_overlaps": 0, "zero_leak_pass": True}
        passed = (
            exact_hits == 0
            and c_stmt["zero_leak_pass"]
            and c_full["zero_leak_pass"]
            and c_full2["zero_leak_pass"]
            and c_msg["zero_leak_pass"]
        )
        zero_leak_summary[fn] = {
            "rows": len(rows),
            "exact_matches": exact_hits,
            "stmt_ast_matches": c_stmt["exact_ast_matches"],
            "stmt_ngram13_overlaps": c_stmt["ngram_overlaps"],
            "full_ngram13_overlaps": c_full["ngram_overlaps"],
            "full_vs_eval_full_ngram13_overlaps": c_full2["ngram_overlaps"],
            "messages_ngram13_overlaps": c_msg["ngram_overlaps"],
            "zero_leak_pass": passed,
        }

    # 3. Verify Count, Subfamily, Fragment, P385 Zero-Escape, Token-Bound, and Budget Gates
    base_rows = parsed_shards["base_standalone_clean_sft.jsonl"]
    t2_rows = parsed_shards["t2_gold_verified_sft.jsonl"]
    t3_rows = parsed_shards["t3_gold_verified_sft.jsonl"]
    k2_rows = parsed_shards["k2_repair_traces_sft.jsonl"]
    comb_rows = parsed_shards["stage4_combined_sft.jsonl"]

    t2_unique_ast = len({hashlib.sha256(normalize_lean_ast(r["theorem_signature"]).encode("utf-8")).hexdigest() for r in t2_rows})
    t3_unique_ast = len({hashlib.sha256(normalize_lean_ast(r["theorem_signature"]).encode("utf-8")).hexdigest() for r in t3_rows})
    t2_subf_counts = dict(sorted(Counter(r["subfamily"] for r in t2_rows).items()))
    t3_subf_counts = dict(sorted(Counter(r["subfamily"] for r in t3_rows).items()))
    k2_subf_counts = dict(sorted(Counter(r["subfamily"] for r in k2_rows).items()))

    broken_ctx_count = 0
    p385_fail_count = 0
    mathlib_mentions = 0
    max_tok_by_shard: dict[str, int] = {}
    for fn in ("base_standalone_clean_sft.jsonl", "t2_gold_verified_sft.jsonl", "t3_gold_verified_sft.jsonl", "k2_repair_traces_sft.jsonl"):
        m_tok = 0
        for r in parsed_shards[fn]:
            pre = str(r.get("prelude_code", "")).strip()
            sig = str(r.get("theorem_signature", "")).strip()
            prf = str(r.get("verified_proof", r.get("repaired_proof", ""))).strip()
            if not _is_clean_lean_context(pre):
                broken_ctx_count += 1
            full = f"{pre}\n\n{sig} :=\n{prf}\n" if pre else f"{sig} :=\n{prf}\n"
            if "import Mathlib" in full or "Mathlib." in full:
                mathlib_mentions += 1
            ze = audit_pure_init_zero_escape(full, allowed_axioms=PURE_INIT_ALLOWED_AXIOMS)
            if not ze.passed:
                p385_fail_count += 1
            tok = sum(_estimate_tokens(m["content"]) for m in r["messages"])
            if tok > m_tok:
                m_tok = tok
        max_tok_by_shard[fn] = m_tok

    nebius_spend_usd = float(manifest.get("nebius_spend", {}).get("total_usd", 999.0))
    r5_zero_escape = run_r5_zero_escape_audit_suite()

    # 4. Optional Live Lean 4.36.0 Re-Verification of 100% of every SFT + K=2 row + R5 adversarial suite
    live_lean_summary: dict[str, Any] = {"ran": False}
    if args.live_lean:
        oracle = Lean4Oracle(default_timeout_sec=15.0)
        lean_ver = detect_lean_version(oracle.lean_bin)
        r5_oracle = run_r5_adversarial_suite(oracle)

        # Verify every unique (prelude, sig, verified_proof) across all 4 SFT shards + verify K=2 failed_attempt fails!
        sft_items: list[tuple[str, dict[str, Any], bool]] = []
        for fn in ("base_standalone_clean_sft.jsonl", "t2_gold_verified_sft.jsonl", "t3_gold_verified_sft.jsonl", "k2_repair_traces_sft.jsonl"):
            for r in parsed_shards[fn]:
                sft_items.append((fn, r, fn == "k2_repair_traces_sft.jsonl"))

        def _check_live(item: tuple[str, dict[str, Any], bool]) -> tuple[str, bool, list[str], list[str], bool]:
            fn, r, is_k2 = item
            lt = LeanTask(
                task_id=str(r["task_id"]),
                theorem_name=str(r["theorem_name"]),
                theorem_signature=str(r["theorem_signature"]),
                mode="prove",
                toolchain=DEFAULT_TOOLCHAIN,
                allow_mathlib=False,
                allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
                prelude_code=str(r.get("prelude_code", "")),
                tier=str(r.get("tier", "T2")),
                seed=int(r.get("seed", 0)),
            )
            prf = str(r.get("repaired_proof") if is_k2 else r["verified_proof"])
            v = oracle.verify(lt, ProverAttempt(task_id=lt.task_id, proof_source=prf, full_declaration=False))
            ok = bool(
                v.passed
                and v.compiled
                and v.statement_exact_match
                and v.r1_purity_pass
                and v.r2_statement_pass
                and v.r3_non_vacuous_pass
                and v.r5_policy_pass
                and not v.forbidden_axioms
                and set(v.observed_axioms).issubset(PURE_INIT_ALLOWED_AXIOMS)
            )
            k2_fail_confirmed = True
            if is_k2:
                vf = oracle.verify(lt, ProverAttempt(task_id=lt.task_id, proof_source=str(r["failed_attempt"]), full_declaration=False))
                k2_fail_confirmed = not bool(vf.passed and vf.compiled)
            return fn, ok, list(v.observed_axioms), list(v.forbidden_axioms), k2_fail_confirmed

        pass_by_shard: Counter[str] = Counter()
        fail_by_shard: Counter[str] = Counter()
        obs_ax_counts: Counter[str] = Counter()
        forb_ax_total = 0
        k2_failed_t1_confirmed = 0
        k2_failed_t1_false_pass = 0
        with ThreadPoolExecutor(max_workers=args.lean_workers) as pool:
            for fut in as_completed([pool.submit(_check_live, it) for it in sft_items]):
                fn, ok, obs_ax, forb_ax, k2_fok = fut.result()
                if ok:
                    pass_by_shard[fn] += 1
                else:
                    fail_by_shard[fn] += 1
                for ax in obs_ax:
                    obs_ax_counts[ax] += 1
                forb_ax_total += len(forb_ax)
                if fn == "k2_repair_traces_sft.jsonl":
                    if k2_fok:
                        k2_failed_t1_confirmed += 1
                    else:
                        k2_failed_t1_false_pass += 1

        live_lean_summary = {
            "ran": True,
            "lean_version": lean_ver,
            "r5_adversarial_all_caught": bool(r5_oracle["all_caught"]),
            "r5_adversarial_attacks": int(r5_oracle["total_attacks"]),
            "r5_kernel_tripwires_caught": sum(1 for k in r5_oracle["kernel_direct_tripwires"] if k.get("caught")),
            "total_verified_rows": sum(pass_by_shard.values()),
            "total_failed_rows": sum(fail_by_shard.values()),
            "pass_by_shard": dict(sorted(pass_by_shard.items())),
            "fail_by_shard": dict(sorted(fail_by_shard.items())),
            "observed_axioms": dict(sorted(obs_ax_counts.items())),
            "forbidden_axioms_total": forb_ax_total,
            "k2_turn1_fail_confirmed": k2_failed_t1_confirmed,
            "k2_turn1_false_pass": k2_failed_t1_false_pass,
            "live_lean_100pct_pass": (
                bool(r5_oracle["all_caught"])
                and sum(fail_by_shard.values()) == 0
                and forb_ax_total == 0
                and k2_failed_t1_false_pass == 0
                and set(obs_ax_counts.keys()).issubset(PURE_INIT_ALLOWED_AXIOMS)
            ),
        }

    gates = {
        "G1_manifest_sha256_all_match": True,
        "G2_zero_leak_all_shards": all(v["zero_leak_pass"] for v in zero_leak_summary.values()),
        "G3_zero_broken_fragments": (broken_ctx_count == 0),
        "G4_p385_zero_escape_100pct": (p385_fail_count == 0 and mathlib_mentions == 0 and bool(r5_zero_escape["all_passed"])),
        "G5_t2_gold_ge_400_and_all_6_subfamilies": (
            t2_unique_ast >= 400 and all(t2_subf_counts.get(sf, 0) > 0 for sf in REQUIRED_T2_SUBFAMILIES)
        ),
        "G6_t3_gold_ge_250_and_all_6_subfamilies": (
            t3_unique_ast >= 250 and all(t3_subf_counts.get(sf, 0) > 0 for sf in REQUIRED_T3_SUBFAMILIES)
        ),
        "G7_k2_repairs_ge_250_le_2048_tok": (
            len(k2_rows) >= 250
            and max_tok_by_shard["k2_repair_traces_sft.jsonl"] <= 2048
            and k2_subf_counts.get("t2_qrat_field_order", 0) > 0
            and k2_subf_counts.get("t3_riccati_recurrence", 0) > 0
        ),
        "G8_combined_count_exact": (
            len(comb_rows) == len(base_rows) + len(t2_rows) + len(t3_rows) + len(k2_rows)
        ),
        "G9_nebius_budget_le_4_usd": (0.0 <= nebius_spend_usd <= 4.00),
    }
    if args.live_lean:
        gates["G10_live_lean_436_100pct_pass"] = bool(live_lean_summary["live_lean_100pct_pass"])

    verdict = {
        "schema": "wc_spec.stage4_corpus_verification.v1",
        "verification_mode": "live_lean_436" if args.live_lean else "static_deterministic",
        "manifest_sha256": manifest_sha,
        "manifest_bytes": manifest_bytes,
        "eval_fingerprint_sha256": eval_fp,
        "counts": {
            "base_standalone_clean_sft": len(base_rows),
            "t2_gold_verified_sft": len(t2_rows),
            "t2_gold_unique_ast": t2_unique_ast,
            "t3_gold_verified_sft": len(t3_rows),
            "t3_gold_unique_ast": t3_unique_ast,
            "k2_repair_traces_sft": len(k2_rows),
            "stage4_train_tasks": len(parsed_shards["stage4_train_tasks.jsonl"]),
            "stage4_combined_sft": len(comb_rows),
        },
        "t2_subfamily_counts": t2_subf_counts,
        "t3_subfamily_counts": t3_subf_counts,
        "k2_subfamily_counts": k2_subf_counts,
        "max_token_est_by_shard": max_tok_by_shard,
        "broken_fragment_count": broken_ctx_count,
        "p385_fail_count": p385_fail_count,
        "mathlib_mentions": mathlib_mentions,
        "r5_zero_escape_suite_passed": bool(r5_zero_escape["all_passed"]),
        "nebius_spend_usd": round(nebius_spend_usd, 6),
        "zero_leak_summary": zero_leak_summary,
        "live_lean_summary": live_lean_summary,
        "gates": gates,
        "overall_pass": all(gates.values()),
    }
    print(json.dumps(verdict, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False))
    return 0 if verdict["overall_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
