"""Stage-4 Precision Rescue & Finalizer (`DeepSeek-V4.1-Flash`, `<= $3.80` total cap).

Reuses 100% of cached Stages A/B/C1/C2 API calls (`$1.9310` already spent), verifies them live on
Lean 4.36.0 with a persistent verdict cache (`_lean_verdict_cache.jsonl`), and runs precision
Turn-2 compiler-error repair (`F_deepseek_precision_k2_repair`, `max_tokens=1536`) with exact
Pure-Init Lean 4.36.0 idioms to cleanly deliver:
  - `t2_gold_verified_sft.jsonl` (`>= 400` unique verified T2 theorems across QRat + all 6 subfamilies)
  - `t3_gold_verified_sft.jsonl` (`>= 250` unique verified T3 theorems across all 6 subfamilies)
  - `k2_repair_traces_sft.jsonl` (`>= 250` verified K=2 error-repair traces, `<= 2048` tokens,
    real Lean 4.36.0 diagnostics, covering QRat, nonlinear T2, and 2048-tok Riccati/T3 problems).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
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

import nebius_stage4_pipeline as base_pipe
from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import Lean4Oracle, check_contamination, detect_lean_version

PRECISION_REPAIR_SYSTEM = (
    "You are a Pure-Init Lean 4.36.0 compiler-error repair expert.\n"
    "Output ONE concise, valid Pure-Init Lean 4.36.0 proof body starting with `by` inside ONE ```lean ... ``` block.\n"
    "FORBIDDEN: Mathlib (`ring`, `linarith`, `nlinarith`, `norm_num`, `aesop`, `positivity`, `field_simp`), `sorry`, `admit`, `axiom`, `native_decide`, `Classical`, `set` tactic (use `let`), `ext` on custom structs, `import`, `set_option`.\n"
    "CRITICAL LEAN 4.36.0 PURE-INIT IDIOMS (KEEP PROOFS SHORT: 1-14 LINES, NEVER LONG MANUAL `rw` CHAINS!):\n"
    "1. Linear Nat/Int div/mod/congruence (`(m*q + k)/m`, `(a*x+b)%m`, `(z + m*k)%m`): try literally `by omega`!\n"
    "2. Divisibility `d ∣ c1 * a + c2 * b` or `Nat.gcd a b ∣ c1 * a + c2 * b`: `Nat.dvd_mul_of_dvd_right` DOES NOT EXIST! Use `exact Nat.dvd_add (Nat.dvd_trans ha (Nat.dvd_mul_left a c1)) (Nat.dvd_trans hb (Nat.dvd_mul_left b c2))` (with `Nat.gcd_dvd_left` / `Nat.gcd_dvd_right` for gcd).\n"
    "3. `Int.ofNat (n + 1)` / `Int.ofNat (a + b)`: NEVER use `Int.ofNat_succ`, `Int.ofNat_add`, `Int.ofNat_mul`, or `Nat.cast_add`! ALWAYS use `simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul]`.\n"
    "4. Struct equality goals (`V4`, `GaussZ`, `M2`): NEVER use `ext`! Use `simp only [LocalDefs]; congr 1 <;> omega`.\n"
    "5. Polynomial / matrix (`M2.det2`, `M2.comp`, `M2.mv`, `M2.upperS`, `M2.lowerS`, `M2.orthS`) / `QRat.equiv` / `alg_diff_cubes` / `SL2` equalities: ONE short call `simp only [LocalDefs, Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at *` then `omega` (or `constructor <;> · simp only [...]; omega` for `∧`!).\n"
    "6. Explicit numeral * variable squares (`(a*x - b*y)*(a*x - b*y)` or `(a*u + b*w)*(c*u + d*w)` or `GaussZ.normSq`): NEVER put `Int.mul_comm`/`Nat.mul_comm` across numerals before `omega` (it pushes numerals right like `x * (x * 49)` and blinds `omega`)! Expand with `simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]`, then prove each product keeping numeral LEFT via `have a1 : c1 * x * (c2 * y) = (c1*c2) * (x * y) := by rw [Int.mul_assoc, Int.mul_left_comm x c2 y, ← Int.mul_assoc]; rfl` (on Nat drop `; rfl`), then `omega`! For `0 ≤ e * e`, split with `cases Int.le_total 0 e with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h`.\n"
    "7. `QRat.le`/`QRat.blend`/`QRat.mediant`/`QRat.add` monotonicity: use `simp only [QRat.le, QRat.blend, ..., Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_add] at h ⊢` (NEVER `unfold ... at h ⊢`!). Write `have h1 := Int.mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)` WITHOUT `(k : Int)` annotation so `↑k` matches `Int.ofNat_eq_natCast`, multiply by `Int.natCast_nonneg r.den` if needed, then `simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at h2 ⊢; omega`.\n"
    "8. `QRat.isPos`: `have hspos : (0 : Int) < Int.ofNat s.den := by rw [Int.ofNat_eq_natCast]; exact Int.natCast_pos.mpr s.pos`; `Int.mul_pos (by decide) hr`.\n"
    "9. `QRat.reduce`: `let q := ...; change QRat.equiv (QRat.reduce q) q; unfold QRat.equiv QRat.reduce; dsimp only`, `Nat.gcd_dvd_right`, `Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)`, `Nat.div_mul_cancel`, `Int.ediv_mul_cancel`.\n"
    "10. Hadamard Parseval `4 * ((op * oq) * V4.inner4 u w)`: write `have hr : 4 * Y = Y + Y + Y + Y := by omega; rw [hr]` BEFORE `simp only [V4.inner4, V4.had4, V4.scale4, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]; omega`.\n"
    "11. `finSumNat` induction: `dsimp only [finSumNat]; rw [Nat.mul_add, ih]` (or `rw [ih]` first); for `6 * finSumNat (fun k => c * ((k+1)*(k+1)))`, prove the unscaled `k*(k+1)*(2*k+1) + 6*((k+1)*(k+1)) = ...` step with `Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one` + `Nat.mul_left_comm` keeping `2` on the left, then `omega`.\n"
    "12. `List` / `Riccati` recursion with varying state/acc: ALWAYS use `induction ... generalizing ... with`; for `xs ++ ys`, induct on `xs` (`List.cons_append`, `List.nil_append`)."
)


def _load_verdict_cache(path: Path) -> dict[str, dict[str, Any]]:
    cache: dict[str, dict[str, Any]] = {}
    if path.is_file():
        for ln in path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                r = json.loads(ln)
                cache[r["key"]] = r
    return cache


def _verify_batch_cached(
    *,
    oracle: Lean4Oracle,
    items: list[tuple[str, dict[str, Any], dict[str, Any]]],
    vcache: dict[str, dict[str, Any]],
    vcache_path: Path,
    lean_workers: int,
    label: str,
) -> list[dict[str, Any]]:
    t0 = time.perf_counter()
    results: list[dict[str, Any]] = []
    todo: list[tuple[str, str, dict[str, Any], dict[str, Any], str]] = []
    for stage, tk, api_r in items:
        prf = base_pipe._clean_extracted_proof(api_r.get("content", ""), tk["theorem_name"])
        vkey = hashlib.sha256(f"{tk['task_id']}|{prf}".encode("utf-8")).hexdigest()
        if vkey in vcache:
            cv = vcache[vkey]
            results.append(
                {
                    "task": tk,
                    "stage": stage,
                    "model": api_r["model"],
                    "turn": int(api_r.get("turn", 1)),
                    "proof": prf,
                    "passed": bool(cv["passed"]),
                    "observed_axioms": list(cv["observed_axioms"]),
                    "diagnostic": str(cv["diagnostic"]),
                    "failed_attempt_in": str(api_r.get("failed_attempt_in", "")),
                    "lean_diagnostic_in": str(api_r.get("lean_diagnostic_in", "")),
                }
            )
        else:
            todo.append((vkey, stage, tk, api_r, prf))

    lock = threading.Lock()
    if todo:
        def _run_one(entry: tuple[str, str, dict[str, Any], dict[str, Any], str]) -> dict[str, Any]:
            vkey, stage, tk, api_r, prf = entry
            ok, obs_ax, diag = base_pipe._verify_proof_live(oracle, tk, prf)
            crec = {"key": vkey, "passed": ok, "observed_axioms": obs_ax, "diagnostic": diag[:1600]}
            with lock:
                vcache[vkey] = crec
                with vcache_path.open("a", encoding="utf-8", newline="\n") as fh:
                    fh.write(json.dumps(crec, sort_keys=True, ensure_ascii=True) + "\n")
            return {
                "task": tk,
                "stage": stage,
                "model": api_r["model"],
                "turn": int(api_r.get("turn", 1)),
                "proof": prf,
                "passed": ok,
                "observed_axioms": obs_ax,
                "diagnostic": diag,
                "failed_attempt_in": str(api_r.get("failed_attempt_in", "")),
                "lean_diagnostic_in": str(api_r.get("lean_diagnostic_in", "")),
            }

        with ThreadPoolExecutor(max_workers=lean_workers) as pool:
            for fut in as_completed([pool.submit(_run_one, e) for e in todo]):
                results.append(fut.result())

    pass_cnt = sum(1 for r in results if r["passed"])
    by_t = Counter(r["task"]["tier"] for r in results if r["passed"])
    print(
        f"  [verify:{label}] total={len(results)} fresh={len(todo)} pass={pass_cnt} ({100*pass_cnt/max(1,len(results)):.1f}%) "
        f"by_tier={dict(by_t)} ({time.perf_counter()-t0:.1f}s)",
        flush=True,
    )
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description="Stage-4 precision DeepSeek K=2 rescue & finalizer.")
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
    if args.budget_cap_usd > 3.90:
        raise ValueError("Budget cap must stay strictly below $4.00")

    t0 = time.perf_counter()
    work = args.work_dir
    api_key = base_pipe._load_api_key(args.key_file)
    ledger_path = work / "nebius_spend_ledger.jsonl"

    # Reconstruct exact cumulative spend from ledger + $0.02 pre-run probe allowance!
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

    budget = base_pipe.BudgetGuard(hard_cap_usd=args.budget_cap_usd, ledger_path=ledger_path, initial_spend_usd=prior_spend)
    budget.usage_by_model = prior_by_model
    budget.usage_by_stage = prior_by_stage
    budget.initial_probe_usd = 0.02
    print(f"Resumed exact ledger spend: ${budget.spend_usd:.4f} / ${budget.hard_cap_usd:.2f}", flush=True)

    tasks_list = [json.loads(ln) for ln in (work / "stage4_train_tasks.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    tasks = {r["task_id"]: r for r in tasks_list}

    oracle = Lean4Oracle(default_timeout_sec=15.0)
    lean_ver = detect_lean_version(oracle.lean_bin)
    vcache_path = work / "_lean_verdict_cache.jsonl"
    vcache = _load_verdict_cache(vcache_path)

    gold_by_task: dict[str, dict[str, Any]] = {}
    k2_pairs: list[dict[str, Any]] = []
    seen_k2_ids: set[str] = set()
    # Best authentic failed attempt per task_id (for Turn-2 precision repair!)
    failed_seed_by_task: dict[str, dict[str, Any]] = {}

    def _ingest(ver_list: list[dict[str, Any]], *, is_repair: bool) -> None:
        for v in ver_list:
            tid = v["task"]["task_id"]
            if v["passed"]:
                if tid not in gold_by_task:
                    rec = base_pipe._format_gold_record(v, lean_ver)
                    if rec is not None:
                        gold_by_task[tid] = rec
                if is_repair:
                    krec = base_pipe._format_k2_record(v, lean_ver)
                    if krec is not None and krec["id"] not in seen_k2_ids:
                        seen_k2_ids.add(krec["id"])
                        k2_pairs.append(krec)
            else:
                if v["proof"].strip() and v["diagnostic"].strip():
                    # Prefer clean non-truncated real Lean error diagnostics
                    prev = failed_seed_by_task.get(tid)
                    if prev is None or ("unexpected token 'theorem'" in prev["diagnostic"] and "unexpected token 'theorem'" not in v["diagnostic"]):
                        failed_seed_by_task[tid] = v

    # 1. Replay & live-verify all cached Stages A, B, C1, C2 (ZERO API calls!)
    for stage_lbl, cache_fn, is_rep in (
        ("A_deepseek_t1_direct", "_api_cache_A_deepseek_t1.jsonl", False),
        ("B_deepseek_t2_repair", "_api_cache_B_deepseek_t2.jsonl", True),
        ("C1_glm54_unsolved_t1", "_api_cache_C1_glm54_t1.jsonl", False),
        ("C2_deepseek_bare_k2seed", "_api_cache_C2_deepseek_bare.jsonl", False),
    ):
        cp = work / cache_fn
        if not cp.is_file():
            continue
        items = []
        for ln in cp.read_text(encoding="utf-8").splitlines():
            if not ln.strip():
                continue
            r = json.loads(ln)
            tk = tasks.get(r["task_id"])
            if tk is not None and r.get("ok"):
                items.append((stage_lbl, tk, r))
        ver = _verify_batch_cached(
            oracle=oracle, items=items, vcache=vcache, vcache_path=vcache_path, lean_workers=args.lean_workers, label=stage_lbl
        )
        _ingest(ver, is_repair=is_rep)

    print(
        f"After cached replay: T2_gold={sum(1 for r in gold_by_task.values() if r['tier']=='T2')}, "
        f"T3_gold={sum(1 for r in gold_by_task.values() if r['tier']=='T3')}, "
        f"K2_repairs={len(k2_pairs)}, failed_seeds={len(failed_seed_by_task)}",
        flush=True,
    )

    # 2. STAGE F: Precision DeepSeek-V4.1-Flash Turn-2 Repair (`max_tokens=1536`, full 12-point Pure-Init repair idioms!)
    #    Targets:
    #    (a) ALL remaining unsolved tasks that have a real Turn-1 failure + Lean 4.36.0 diagnostic, PLUS
    #    (b) All real Turn-1 failures from C2_deepseek_bare_k2seed (yielding rich K=2 repairs on QRat/T2/Riccati-T3!).
    stage_f_jobs: list[dict[str, Any]] = []
    seen_f_tids: set[str] = set()
    # Priority 1: All unsolved tasks!
    for tk in tasks_list:
        tid = tk["task_id"]
        if tid in gold_by_task:
            continue
        fseed = failed_seed_by_task.get(tid)
        if fseed is None:
            continue
        seen_f_tids.add(tid)
        stage_f_jobs.append(
            {
                "job_key": f"F|{tid}",
                "task": tk,
                "user_prompt": base_pipe._build_t2_user(tk, fseed["proof"], fseed["diagnostic"]),
                "failed_attempt": fseed["proof"],
                "lean_diagnostic": fseed["diagnostic"],
            }
        )
    # Priority 2: Solved tasks that failed in C2_deepseek_bare_k2seed (for extra authentic K=2 traces!)
    for tid, fseed in sorted(failed_seed_by_task.items()):
        if tid in seen_f_tids:
            continue
        if fseed["stage"] == "C2_deepseek_bare_k2seed":
            tk = tasks[tid]
            seen_f_tids.add(tid)
            stage_f_jobs.append(
                {
                    "job_key": f"F|{tid}",
                    "task": tk,
                    "user_prompt": base_pipe._build_t2_user(tk, fseed["proof"], fseed["diagnostic"]),
                    "failed_attempt": fseed["proof"],
                    "lean_diagnostic": fseed["diagnostic"],
                }
            )

    f_cache_path = work / "_api_cache_F_deepseek_precision_k2.jsonl"
    f_cached: dict[str, dict[str, Any]] = {}
    if f_cache_path.is_file():
        for ln in f_cache_path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                r = json.loads(ln)
                f_cached[r["job_key"]] = r

    pending_f = [j for j in stage_f_jobs if j["job_key"] not in f_cached]
    print(
        f"[F_deepseek_precision_k2_repair] total={len(stage_f_jobs)} cached={len(f_cached)} pending={len(pending_f)} "
        f"cum_usd=${budget.spend_usd:.4f}/{budget.hard_cap_usd:.2f}",
        flush=True,
    )
    f_lock = threading.Lock()
    if pending_f:
        t_api = time.perf_counter()
        done_api = 0

        def _do_f(job: dict[str, Any]) -> dict[str, Any]:
            msgs = [{"role": "system", "content": PRECISION_REPAIR_SYSTEM}, {"role": "user", "content": job["user_prompt"]}]
            res = base_pipe._call_nebius_chat(
                api_key=api_key,
                model_id=base_pipe.DEEPSEEK_MODEL,
                messages=msgs,
                max_tokens=1536,
                temperature=0.0,
                budget=budget,
                stage="F_deepseek_precision_k2_repair",
                task_id=job["task"]["task_id"],
                turn=2,
            )
            res["job_key"] = job["job_key"]
            res["failed_attempt_in"] = job["failed_attempt"]
            res["lean_diagnostic_in"] = job["lean_diagnostic"]
            if res.get("ok"):
                with f_lock:
                    f_cached[res["job_key"]] = res
                    with f_cache_path.open("a", encoding="utf-8", newline="\n") as fh:
                        fh.write(json.dumps(res, sort_keys=True, ensure_ascii=True) + "\n")
            return res

        with ThreadPoolExecutor(max_workers=args.api_workers) as pool:
            for fut in as_completed([pool.submit(_do_f, j) for j in pending_f]):
                fut.result()
                done_api += 1
                if done_api % 100 == 0 or done_api == len(pending_f):
                    print(
                        f"  [F_deepseek_precision_k2_repair] api {done_api}/{len(pending_f)} "
                        f"cum_usd=${budget.spend_usd:.4f} ({time.perf_counter()-t_api:.1f}s)",
                        flush=True,
                    )

    f_items = [
        ("F_deepseek_precision_k2_repair", tasks[r["task_id"]], r)
        for r in f_cached.values()
        if r.get("ok") and r["task_id"] in tasks
    ]
    ver_f = _verify_batch_cached(
        oracle=oracle,
        items=f_items,
        vcache=vcache,
        vcache_path=vcache_path,
        lean_workers=args.lean_workers,
        label="F_deepseek_precision_k2_repair",
    )
    _ingest(ver_f, is_repair=True)

    # 3. STAGE G: Second-chance precision repair (`T=0.35`, `max_tokens=1536`) on any remaining Stage-F failures
    #    using Stage-F's OWN fresh Lean 4.36.0 compiler error (only while budget < $3.60!)
    still_fail_f = [v for v in ver_f if (not v["passed"]) and v["task"]["task_id"] not in gold_by_task and v["proof"].strip() and v["diagnostic"].strip()]
    if still_fail_f and budget.spend_usd < 3.45:
        g_jobs = [
            {
                "job_key": f"G|{v['task']['task_id']}",
                "task": v["task"],
                "user_prompt": base_pipe._build_t2_user(v["task"], v["proof"], v["diagnostic"]),
                "failed_attempt": v["proof"],
                "lean_diagnostic": v["diagnostic"],
            }
            for v in still_fail_f
        ]
        g_cache_path = work / "_api_cache_G_deepseek_iter2_k2.jsonl"
        g_cached: dict[str, dict[str, Any]] = {}
        if g_cache_path.is_file():
            for ln in g_cache_path.read_text(encoding="utf-8").splitlines():
                if ln.strip():
                    r = json.loads(ln)
                    g_cached[r["job_key"]] = r
        pending_g = [j for j in g_jobs if j["job_key"] not in g_cached]
        print(
            f"[G_deepseek_iter2_k2] total={len(g_jobs)} cached={len(g_cached)} pending={len(pending_g)} "
            f"cum_usd=${budget.spend_usd:.4f}/{budget.hard_cap_usd:.2f}",
            flush=True,
        )
        g_lock = threading.Lock()
        if pending_g:
            t_api = time.perf_counter()
            done_api = 0

            def _do_g(job: dict[str, Any]) -> dict[str, Any]:
                msgs = [{"role": "system", "content": PRECISION_REPAIR_SYSTEM}, {"role": "user", "content": job["user_prompt"]}]
                res = base_pipe._call_nebius_chat(
                    api_key=api_key,
                    model_id=base_pipe.DEEPSEEK_MODEL,
                    messages=msgs,
                    max_tokens=1536,
                    temperature=0.35,
                    budget=budget,
                    stage="G_deepseek_iter2_k2",
                    task_id=job["task"]["task_id"],
                    turn=2,
                )
                res["job_key"] = job["job_key"]
                res["failed_attempt_in"] = job["failed_attempt"]
                res["lean_diagnostic_in"] = job["lean_diagnostic"]
                if res.get("ok"):
                    with g_lock:
                        g_cached[res["job_key"]] = res
                        with g_cache_path.open("a", encoding="utf-8", newline="\n") as fh:
                            fh.write(json.dumps(res, sort_keys=True, ensure_ascii=True) + "\n")
                return res

            with ThreadPoolExecutor(max_workers=args.api_workers) as pool:
                for fut in as_completed([pool.submit(_do_g, j) for j in pending_g]):
                    fut.result()
                    done_api += 1
                    if done_api % 50 == 0 or done_api == len(pending_g):
                        print(
                            f"  [G_deepseek_iter2_k2] api {done_api}/{len(pending_g)} "
                            f"cum_usd=${budget.spend_usd:.4f} ({time.perf_counter()-t_api:.1f}s)",
                            flush=True,
                        )
        g_items = [
            ("G_deepseek_iter2_k2", tasks[r["task_id"]], r)
            for r in g_cached.values()
            if r.get("ok") and r["task_id"] in tasks
        ]
        ver_g = _verify_batch_cached(
            oracle=oracle,
            items=g_items,
            vcache=vcache,
            vcache_path=vcache_path,
            lean_workers=args.lean_workers,
            label="G_deepseek_iter2_k2",
        )
        _ingest(ver_g, is_repair=True)

    # --- Write Final Verified Stage-4 Gold T2, Gold T3, and K=2 Repair JSONLs ---
    t2_gold = sorted([r for r in gold_by_task.values() if r["tier"] == "T2"], key=lambda r: r["id"])
    t3_gold = sorted([r for r in gold_by_task.values() if r["tier"] == "T3"], key=lambda r: r["id"])
    k2_sorted = sorted(k2_pairs, key=lambda r: r["id"])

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
    print("\n=== STAGE-4 PRECISION RESCUE SUMMARY ===", flush=True)
    print(json.dumps(stats, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
