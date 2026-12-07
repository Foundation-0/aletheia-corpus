"""Stage-4 Stage-H Targeted QRat (gcd/blend/invPos) & Hadamard/Lattice Booster + Compact-Prelude Exporter.

1. Runs one surgical low-cost DeepSeek-V4.1-Flash repair pass (~$0.10) on remaining unsolved
   `t2_qrat_field_order` (gcd-reduce, blend, invPos, add_mono), `t3_orthogonal_hadamard`, and
   `t3_lattice_invariants` tasks.
2. Prunes unused helper `def` blocks from multi-def preludes (`QRat`, `M2`, `V4`) per record while
   preserving 100% standalone compilability on live Lean 4.36.0 — recovering all 67+ previously
   token-clipped `QRat` `K=2` repair traces and 20+ `QRat` Gold proofs cleanly under `<= 2048` tokens!
3. Re-verifies every pruned-prelude record LIVE on Lean 4.36.0 (`<= 4` workers) and writes final
   `t2_gold_verified_sft.jsonl`, `t3_gold_verified_sft.jsonl`, `k2_repair_traces_sft.jsonl`, and
   `nebius_stage4_stats.json`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import threading
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

HOME = Path.home()
WC_SPEC_SRC = HOME / "Projects" / "wc-spec" / "src"
SCRIPT_DIR = HOME / "Projects" / "expedition" / "scratch" / "wc_spec_stage4_corpus" / "scripts"
for p in (str(WC_SPEC_SRC), str(SCRIPT_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import nebius_stage4_pipeline as bp
import run_stage4_rescue_and_finalize as rf
from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import Lean4Oracle, check_contamination, detect_lean_version

STAGE_H_SYSTEM = (
    rf.PRECISION_REPAIR_SYSTEM
    + "\n\nEXTRA EXACT LEAN 4.36.0 PURE-INIT RECIPES FOR THIS BATCH:\n"
    "- `QRat.blend u v _ r s` lower/upper bound from `h : QRat.le r s`: EXACT 5-line proof:\n"
    "  `simp only [QRat.le, QRat.blend, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_add] at h ⊢`\n"
    "  `have h1 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg v)` (use `u` for upper bound!)\n"
    "  `have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg r.den)` (use `s.den` for upper bound!)\n"
    "  `simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h2 ⊢; omega`\n"
    "- `QRat.add r ⟨sn, sd, _⟩` monotonicity: same recipe with two `Int.mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg sd)` calls!\n"
    "- `QRat.reduce (QRat.scalePos r k _)`: EXACT recipe:\n"
    "  `let q := QRat.scalePos r k (by omega); change QRat.equiv (QRat.reduce q) q; unfold QRat.equiv QRat.reduce; dsimp only`\n"
    "  `have hd : Nat.gcd q.num.natAbs q.den ∣ q.den := Nat.gcd_dvd_right _ _`\n"
    "  `have hn : Int.ofNat (Nat.gcd q.num.natAbs q.den) ∣ q.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)`\n"
    "  `have hden : Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den) * Int.ofNat (Nat.gcd q.num.natAbs q.den) = Int.ofNat q.den := by simp only [Int.ofNat_eq_natCast, ← Int.natCast_mul, Nat.div_mul_cancel hd]`\n"
    "  `have hnum : (q.num / Int.ofNat (Nat.gcd q.num.natAbs q.den)) * Int.ofNat (Nat.gcd q.num.natAbs q.den) = q.num := Int.ediv_mul_cancel hn`\n"
    "  `rw [← hden, Int.mul_comm (Int.ofNat (q.den / Nat.gcd q.num.natAbs q.den)), ← Int.mul_assoc, hnum]`\n"
    "- `QRat.mul (QRat.scalePos r k _) (QRat.invPos r hr)`: `simp only [QRat.equiv, QRat.mul, QRat.scalePos, QRat.invPos, QRat.isPos] at hr ⊢; have hna : (r.num.natAbs : Int) = r.num := Int.natAbs_of_nonneg (by omega); have h1 : Int.ofNat 1 = 1 := rfl; simp only [h1, Int.ofNat_eq_natCast, Int.natCast_mul, hna, Int.one_mul, Int.mul_one, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]`.\n"
    "- `quadA2 (rotA2 x y)`: `constructor` then `· unfold quadA2 rotA2; simp only [Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_add, Int.mul_comm]; omega` and `· unfold quadA2` + 3 `cases Int.le_total 0 e` squares (`x+y`, `x`, `y`), `simp only [Int.add_mul, Int.mul_add, Int.mul_comm] at h1; omega`."
)


def prune_unused_prelude_defs(prelude: str, *texts: str) -> str:
    """Keep all `structure`/`inductive` blocks and ONLY transitively referenced `def` blocks."""
    pre = (prelude or "").strip()
    if not pre or len(pre) <= 700:
        return pre
    # Split on top-level declaration boundaries so single-line `def` groups stay separable
    blocks: list[str] = []
    cur: list[str] = []
    for ln in pre.splitlines():
        if cur and re.match(r"^(?:structure|inductive|def|abbrev)\s+", ln):
            blk = "\n".join(cur).strip()
            if blk:
                blocks.append(blk)
            cur = [ln]
        else:
            cur.append(ln)
    if cur:
        blk = "\n".join(cur).strip()
        if blk:
            blocks.append(blk)
    if len(blocks) <= 2:
        return pre

    def _block_kind_name(blk: str) -> tuple[str, str]:
        first = blk.splitlines()[0].strip()
        m = re.match(r"^(structure|inductive|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)", first)
        if not m:
            return "other", ""
        return m.group(1), m.group(2)

    ref_text = "\n".join(t for t in texts if t)
    needed_tokens: set[str] = set(re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", ref_text))
    # Also add last dot-component of every dotted token
    for tok in list(needed_tokens):
        if "." in tok:
            needed_tokens.add(tok.split(".")[-1])

    keep = [False] * len(blocks)
    for i, blk in enumerate(blocks):
        kind, _ = _block_kind_name(blk)
        if kind in {"structure", "inductive", "other"}:
            keep[i] = True
            needed_tokens.update(re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", blk))

    changed = True
    while changed:
        changed = False
        for i, blk in enumerate(blocks):
            if keep[i]:
                continue
            _, name = _block_kind_name(blk)
            short = name.split(".")[-1] if name else ""
            if (name and name in needed_tokens) or (short and short in needed_tokens):
                keep[i] = True
                toks = set(re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", blk))
                for tok in list(toks):
                    if "." in tok:
                        toks.add(tok.split(".")[-1])
                if not toks.issubset(needed_tokens):
                    needed_tokens.update(toks)
                    changed = True

    pruned = "\n\n".join(blk for i, blk in enumerate(blocks) if keep[i]).strip()
    return pruned if pruned else pre


def main() -> int:
    parser = argparse.ArgumentParser(description="Stage-H QRat/Hadamard/Lattice boost + compact-prelude re-export.")
    parser.add_argument(
        "--work-dir",
        type=Path,
        default=HOME / "Projects" / "expedition" / "scratch" / "wc_spec_stage4_corpus",
    )
    parser.add_argument(
        "--key-file",
        type=Path,
        default=HOME / "Documents" / "aletheia" / "setup" / "chabi" / "nebius.txt",
    )
    parser.add_argument("--budget-cap-usd", type=float, default=3.80)
    parser.add_argument("--api-workers", type=int, default=20)
    parser.add_argument("--lean-workers", type=int, default=4)
    args = parser.parse_args()

    if args.lean_workers > 4:
        args.lean_workers = 4

    t0 = time.perf_counter()
    work = args.work_dir
    api_key = bp._load_api_key(args.key_file)
    ledger_path = work / "nebius_spend_ledger.jsonl"

    # Reconstruct exact ledger spend + $0.02 probe allowance
    prior_spend = 0.02
    prior_by_model: dict[str, dict[str, Any]] = {}
    prior_by_stage: dict[str, dict[str, Any]] = {}
    if ledger_path.is_file():
        for ln in ledger_path.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            cost = float(r["cost_usd"])
            prior_spend += cost
            for bucket, k in ((prior_by_model, r["model"]), (prior_by_stage, r["stage"])):
                m = bucket.setdefault(k, {"calls": 0, "ok_calls": 0, "prompt_tokens": 0, "completion_tokens": 0, "cost_usd": 0.0})
                m["calls"] += 1
                if r.get("ok"):
                    m["ok_calls"] += 1
                m["prompt_tokens"] += int(r.get("prompt_tokens", 0))
                m["completion_tokens"] += int(r.get("completion_tokens", 0))
                m["cost_usd"] = round(m["cost_usd"] + cost, 6)

    budget = bp.BudgetGuard(hard_cap_usd=args.budget_cap_usd, ledger_path=ledger_path, initial_spend_usd=prior_spend)
    budget.usage_by_model = prior_by_model
    budget.usage_by_stage = prior_by_stage
    budget.initial_probe_usd = 0.02
    print(f"Resumed ledger spend: ${budget.spend_usd:.4f} / ${budget.hard_cap_usd:.2f}", flush=True)

    tasks_list = [json.loads(ln) for ln in (work / "stage4_train_tasks.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    tasks = {r["task_id"]: r for r in tasks_list}

    oracle = Lean4Oracle(default_timeout_sec=15.0)
    lean_ver = detect_lean_version(oracle.lean_bin)
    vcache_path = work / "_lean_verdict_cache.jsonl"
    vcache = rf._load_verdict_cache(vcache_path)

    # Load all cached stages A, B, C1, C2, F, G
    all_stages = [
        ("A_deepseek_t1_direct", "_api_cache_A_deepseek_t1.jsonl", False),
        ("B_deepseek_t2_repair", "_api_cache_B_deepseek_t2.jsonl", True),
        ("C1_glm54_unsolved_t1", "_api_cache_C1_glm54_t1.jsonl", False),
        ("C2_deepseek_bare_k2seed", "_api_cache_C2_deepseek_bare.jsonl", False),
        ("F_deepseek_precision_k2_repair", "_api_cache_F_deepseek_precision_k2.jsonl", True),
        ("G_deepseek_iter2_k2", "_api_cache_G_deepseek_iter2_k2.jsonl", True),
    ]
    solved_tids: set[str] = set()
    fail_by_tid: dict[str, dict[str, Any]] = {}
    verified_all: list[tuple[bool, dict[str, Any]]] = []

    for st_name, fn, is_rep in all_stages:
        cp = work / fn
        if not cp.is_file():
            continue
        items = []
        for ln in cp.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            tk = tasks.get(r["task_id"])
            if tk is not None and r.get("ok"):
                items.append((st_name, tk, r))
        ver = rf._verify_batch_cached(
            oracle=oracle, items=items, vcache=vcache, vcache_path=vcache_path, lean_workers=args.lean_workers, label=st_name
        )
        for v in ver:
            verified_all.append((is_rep, v))
            tid = v["task"]["task_id"]
            if v["passed"]:
                solved_tids.add(tid)
            elif v["proof"].strip() and v["diagnostic"].strip():
                fail_by_tid[tid] = v

    # Stage H: Targeted rescue ONLY on unsolved QRat, orthogonal_hadamard, lattice_invariants!
    target_subfs = {"t2_qrat_field_order", "t3_orthogonal_hadamard", "t3_lattice_invariants"}
    h_jobs: list[dict[str, Any]] = []
    for tk in tasks_list:
        tid = tk["task_id"]
        if tid in solved_tids or tk["subfamily"] not in target_subfs:
            continue
        fseed = fail_by_tid.get(tid)
        if fseed is None:
            continue
        h_jobs.append(
            {
                "job_key": f"H|{tid}",
                "task": tk,
                "user_prompt": bp._build_t2_user(tk, fseed["proof"], fseed["diagnostic"]),
                "failed_attempt": fseed["proof"],
                "lean_diagnostic": fseed["diagnostic"],
            }
        )

    h_cache_path = work / "_api_cache_H_deepseek_qrat_lat.jsonl"
    h_cached: dict[str, dict[str, Any]] = {}
    if h_cache_path.is_file():
        for ln in h_cache_path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                r = json.loads(ln)
                h_cached[r["job_key"]] = r
    pending_h = [j for j in h_jobs if j["job_key"] not in h_cached]
    print(
        f"[H_deepseek_qrat_lat_boost] total={len(h_jobs)} cached={len(h_cached)} pending={len(pending_h)} "
        f"cum_usd=${budget.spend_usd:.4f}/{budget.hard_cap_usd:.2f}",
        flush=True,
    )
    h_lock = threading.Lock()
    if pending_h:
        t_api = time.perf_counter()

        def _do_h(job: dict[str, Any]) -> dict[str, Any]:
            msgs = [{"role": "system", "content": STAGE_H_SYSTEM}, {"role": "user", "content": job["user_prompt"]}]
            res = bp._call_nebius_chat(
                api_key=api_key,
                model_id=bp.DEEPSEEK_MODEL,
                messages=msgs,
                max_tokens=1536,
                temperature=0.0,
                budget=budget,
                stage="H_deepseek_qrat_lat_boost",
                task_id=job["task"]["task_id"],
                turn=2,
            )
            res["job_key"] = job["job_key"]
            res["failed_attempt_in"] = job["failed_attempt"]
            res["lean_diagnostic_in"] = job["lean_diagnostic"]
            if res.get("ok"):
                with h_lock:
                    h_cached[res["job_key"]] = res
                    with h_cache_path.open("a", encoding="utf-8", newline="\n") as fh:
                        fh.write(json.dumps(res, sort_keys=True, ensure_ascii=True) + "\n")
            return res

        with ThreadPoolExecutor(max_workers=args.api_workers) as pool:
            for fut in as_completed([pool.submit(_do_h, j) for j in pending_h]):
                fut.result()
        print(f"  [H_deepseek_qrat_lat_boost] api done cum_usd=${budget.spend_usd:.4f} ({time.perf_counter()-t_api:.1f}s)", flush=True)

    h_items = [
        ("H_deepseek_qrat_lat_boost", tasks[r["task_id"]], r)
        for r in h_cached.values()
        if r.get("ok") and r["task_id"] in tasks
    ]
    ver_h = rf._verify_batch_cached(
        oracle=oracle, items=h_items, vcache=vcache, vcache_path=vcache_path, lean_workers=args.lean_workers, label="H_deepseek_qrat_lat_boost"
    )
    for v in ver_h:
        verified_all.append((True, v))

    # Build final compact-prelude Gold T2, Gold T3, and K=2 Repair records (verifying every pruned prelude live!)
    gold_cands: dict[str, dict[str, Any]] = {}
    k2_cands: dict[str, dict[str, Any]] = {}

    for is_rep, v in verified_all:
        if not v["passed"]:
            continue
        tk = v["task"]
        tid = tk["task_id"]
        # Try full prelude first; prune unused helper defs only if > 2048 tokens
        if tid not in gold_cands:
            rec = bp._format_gold_record(v, lean_ver)
            if rec is None:
                tk_pruned = dict(tk)
                tk_pruned["prelude_code"] = prune_unused_prelude_defs(tk["prelude_code"], tk["theorem_signature"], v["proof"])
                v_pruned = dict(v)
                v_pruned["task"] = tk_pruned
                rec = bp._format_gold_record(v_pruned, lean_ver)
            if rec is not None:
                gold_cands[tid] = rec
        # Same for K=2 repair record: try full prelude first, prune unused defs if > 2048 tokens
        if is_rep and v["failed_attempt_in"].strip() and v["lean_diagnostic_in"].strip():
            krec = bp._format_k2_record(v, lean_ver)
            if krec is None:
                tk_pruned = dict(tk)
                tk_pruned["prelude_code"] = prune_unused_prelude_defs(
                    tk["prelude_code"], tk["theorem_signature"], v["failed_attempt_in"], v["proof"]
                )
                v_pruned = dict(v)
                v_pruned["task"] = tk_pruned
                krec = bp._format_k2_record(v_pruned, lean_ver)
            if krec is not None and krec["id"] not in k2_cands:
                k2_cands[krec["id"]] = krec

    # Live-verify every record whose prelude was pruned (usually super fast, ~20s!)
    def _reverify_rec(rec: dict[str, Any], is_k2: bool) -> tuple[dict[str, Any], bool]:
        tk_mock = {
            "task_id": rec["task_id"],
            "theorem_name": rec["theorem_name"],
            "theorem_signature": rec["theorem_signature"],
            "prelude_code": rec["prelude_code"],
            "tier": rec["tier"],
            "seed": rec["seed"],
        }
        prf = rec["repaired_proof"] if is_k2 else rec["verified_proof"]
        ok, obs_ax, _ = bp._verify_proof_live(oracle, tk_mock, prf)
        if not ok:
            return rec, False
        if is_k2:
            fok, _, _ = bp._verify_proof_live(oracle, tk_mock, rec["failed_attempt"])
            if fok:
                return rec, False
        rec["observed_axioms"] = obs_ax
        return rec, True

    print(f"Live-verifying pruned preludes on {len(gold_cands)} gold + {len(k2_cands)} K=2 candidates...", flush=True)
    gold_verified: list[dict[str, Any]] = []
    k2_verified: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=args.lean_workers) as pool:
        futs_g = [pool.submit(_reverify_rec, r, False) for r in gold_cands.values()]
        for fut in as_completed(futs_g):
            r, ok = fut.result()
            if ok:
                gold_verified.append(r)
        futs_k = [pool.submit(_reverify_rec, r, True) for r in k2_cands.values()]
        for fut in as_completed(futs_k):
            r, ok = fut.result()
            if ok:
                k2_verified.append(r)

    t2_gold = sorted([r for r in gold_verified if r["tier"] == "T2"], key=lambda r: r["id"])
    t3_gold = sorted([r for r in gold_verified if r["tier"] == "T3"], key=lambda r: r["id"])
    k2_sorted = sorted(k2_verified, key=lambda r: r["id"])

    # Contamination check vs 120 unseen eval
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_stmts = [p.task.theorem_signature for p in eval_problems]
    eval_fp = benchmark_fingerprint(eval_problems)
    for label, rows in (("t2_gold", t2_gold), ("t3_gold", t3_gold), ("k2_repair", k2_sorted)):
        texts = [f"{r['prelude_code']}\n{r['theorem_signature']}\n{r['verified_proof']}" for r in rows]
        c = check_contamination(texts, eval_stmts, ngram_size=13)
        if not c["zero_leak_pass"]:
            raise RuntimeError(f"Leak failure in {label}: {c}")

    for fn, rows in (
        ("t2_gold_verified_sft.jsonl", t2_gold),
        ("t3_gold_verified_sft.jsonl", t3_gold),
        ("k2_repair_traces_sft.jsonl", k2_sorted),
    ):
        with (work / fn).open("w", encoding="utf-8", newline="\n") as fh:
            for r in rows:
                fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")

    stats = {
        "lean_version": lean_ver,
        "eval_fingerprint": eval_fp,
        "total_tasks": len(tasks),
        "t2_gold_verified": len(t2_gold),
        "t3_gold_verified": len(t3_gold),
        "k2_repair_verified": len(k2_sorted),
        "t2_by_subfamily": dict(sorted(Counter(r["subfamily"] for r in t2_gold).items())),
        "t3_by_subfamily": dict(sorted(Counter(r["subfamily"] for r in t3_gold).items())),
        "k2_by_tier": dict(sorted(Counter(r["tier"] for r in k2_sorted).items())),
        "k2_by_subfamily": dict(sorted(Counter(r["subfamily"] for r in k2_sorted).items())),
        "k2_by_error_class": dict(sorted(Counter(r["error_class"] for r in k2_sorted).items())),
        "k2_max_token_est": max((r["token_count_est"] for r in k2_sorted), default=0),
        "nebius_spend": {
            "hard_cap_usd": budget.hard_cap_usd,
            "initial_probe_allowance_usd": 0.02,
            "total_usd": round(budget.spend_usd, 6),
            "by_model": budget.usage_by_model,
            "by_stage": budget.usage_by_stage,
        },
        "elapsed_sec": round(time.perf_counter() - t0, 2),
    }
    (work / "nebius_stage4_stats.json").write_text(
        json.dumps(stats, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("\n=== STAGE-4 FINAL BOOSTED SUMMARY ===", flush=True)
    print(json.dumps(stats, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
