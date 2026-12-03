"""Stage-3 Nebius TF Frontier Teacher (DeepSeek-V4.1-Flash + GLM-5.4) & Live Lean 4.36.0 K=2 Repair Pipeline.

Generates live-Lean-4.36.0-verified (`R1-R5`, 0 forbidden axioms, 0 AST/13-gram overlap vs 120 eval):
  - Gold T2-T4 SFT positives (`teacher_t2_t4_sft.jsonl`),
  - K=2 Multi-Turn REPL Compiler-Diagnostic Repair pairs (`teacher_k2_repair_sft.jsonl`),
  - Server-free `OfflineGRPO` mixed-verified preference/GRPO groups (`teacher_offline_grpo_pack.jsonl`).

Strictly enforces:
  - CUDA_VISIBLE_DEVICES="", 0 local GPU, 0 Modal GPU.
  - Nebius API key read strictly in memory from `$HOME/Documents/aletheia/setup/chabi/nebius.txt` (`utf-8-sig`),
    NEVER printed, logged, or serialized.
  - Hard cumulative Nebius TF spend cap <= $3.75 (well within the $4.00 brief cap, incl. probe spend).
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
import urllib.error
import urllib.request
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

WC_SPEC_SRC = Path("[REDACTED_SECRET:unix_home_path]/Projects/wc-spec/src")
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import (
    Lean4Oracle,
    check_contamination,
    detect_lean_version,
    normalize_lean_ast,
    run_r5_adversarial_suite,
)
from wc_spec.eval.model_eval import (
    SYSTEM_PROMPT,
    build_chat_messages,
    extract_lean_proof,
    format_lean_user_prompt,
)
from wc_spec.harnesses.protocol import DEFAULT_TOOLCHAIN, PURE_INIT_ALLOWED_AXIOMS, LeanTask, ProverAttempt
from wc_spec.offline_grpo import (
    OfflineRollout,
    build_offline_grpo_groups,
    build_repair_prompt,
    rollout_from_r_lex,
    sanitize_lean_diagnostic,
    save_offline_pack,
)
from wc_spec.r_lex_oracle import R_LEX_PARTIAL_MAX, R_LEX_VERIFIED, score_verdict_r_lex

NEBIUS_BASE_URL = "https://api.tokenfactory.nebius.com/v1"
DEEPSEEK_MODEL = "deepseek-ai/DeepSeek-V4.1-Flash-1017-fast"
GLM_MODEL = "zai-org/GLM-5.4"

MODEL_PRICING_PER_1M: dict[str, tuple[float, float]] = {
    DEEPSEEK_MODEL: (0.20, 0.80),
    GLM_MODEL: (0.60, 2.20),
}

_THINK_TAG_RE = re.compile(r"<think>.*?</think>", re.DOTALL | re.IGNORECASE)


def _load_api_key(key_file: Path) -> str:
    raw = key_file.read_text(encoding="utf-8-sig").strip()
    line = next((ln.strip() for ln in raw.splitlines() if ln.strip() and not ln.strip().startswith("#")), "")
    if "=" in line and not line.startswith("v1."):
        line = line.split("=", 1)[1].strip().strip('"').strip("'")
    if not line:
        raise RuntimeError("Nebius API key file is empty")
    return line


class BudgetGuard:
    """Thread-safe exact USD spend tracker with hard ceiling enforcement."""

    def __init__(self, hard_cap_usd: float, initial_spend_usd: float = 0.0) -> None:
        self._lock = threading.Lock()
        self.hard_cap_usd = float(hard_cap_usd)
        self.spend_usd = float(initial_spend_usd)
        self.reserved_usd = 0.0
        self.usage_by_model: dict[str, dict[str, Any]] = {}

    def estimate_call_max_usd(self, model_id: str, max_tokens: int, prompt_chars: int = 2400) -> float:
        in_rate, out_rate = MODEL_PRICING_PER_1M[model_id]
        est_in = max(256, prompt_chars // 3)
        return (est_in / 1e6) * in_rate + (max_tokens / 1e6) * out_rate

    def try_reserve(self, amount_usd: float) -> bool:
        with self._lock:
            if self.spend_usd + self.reserved_usd + amount_usd > self.hard_cap_usd:
                return False
            self.reserved_usd += amount_usd
            return True

    def commit(self, model_id: str, reserved_usd: float, prompt_tokens: int, completion_tokens: int, ok: bool) -> float:
        in_rate, out_rate = MODEL_PRICING_PER_1M[model_id]
        actual = (prompt_tokens / 1e6) * in_rate + (completion_tokens / 1e6) * out_rate
        with self._lock:
            self.reserved_usd = max(0.0, self.reserved_usd - reserved_usd)
            self.spend_usd += actual
            m = self.usage_by_model.setdefault(
                model_id,
                {"calls": 0, "ok_calls": 0, "prompt_tokens": 0, "completion_tokens": 0, "cost_usd": 0.0},
            )
            m["calls"] += 1
            if ok:
                m["ok_calls"] += 1
            m["prompt_tokens"] += int(prompt_tokens)
            m["completion_tokens"] += int(completion_tokens)
            m["cost_usd"] = round(m["cost_usd"] + actual, 6)
        return actual

    def current_spend(self) -> float:
        with self._lock:
            return round(self.spend_usd, 6)

    def remaining(self) -> float:
        with self._lock:
            return round(max(0.0, self.hard_cap_usd - self.spend_usd - self.reserved_usd), 6)


def _call_nebius(
    api_key: str,
    budget: BudgetGuard,
    model_id: str,
    messages: list[dict[str, str]],
    *,
    max_tokens: int,
    temperature: float,
    extra_body: dict[str, Any] | None = None,
    timeout_sec: int = 120,
    max_retries: int = 5,
) -> dict[str, Any]:
    prompt_chars = sum(len(m.get("content", "")) for m in messages)
    reserve = budget.estimate_call_max_usd(model_id, max_tokens, prompt_chars)
    if not budget.try_reserve(reserve):
        return {
            "ok": False,
            "skipped_budget": True,
            "content": "",
            "finish_reason": "budget_cap_reached",
            "prompt_tokens": 0,
            "completion_tokens": 0,
            "latency_sec": 0.0,
        }

    payload: dict[str, Any] = {
        "model": model_id,
        "messages": messages,
        "temperature": temperature,
        "max_tokens": max_tokens,
    }
    if extra_body:
        payload.update(extra_body)
    body = json.dumps(payload).encode("utf-8")

    last_err = ""
    for attempt in range(max_retries):
        req = urllib.request.Request(
            f"{NEBIUS_BASE_URL}/chat/completions",
            data=body,
            headers={
                "Authorization": f"Bearer {api_key}",
                "Content-Type": "application/json",
                "User-Agent": "wc-spec-corpus-6k/1.0",
            },
            method="POST",
        )
        t0 = time.perf_counter()
        try:
            with urllib.request.urlopen(req, timeout=timeout_sec) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            dt = time.perf_counter() - t0
            ch = data["choices"][0]
            msg = ch.get("message", {})
            raw_content = msg.get("content") or ""
            cleaned = _THINK_TAG_RE.sub("", raw_content).strip()
            usage = data.get("usage") or {}
            pt = int(usage.get("prompt_tokens") or 0)
            ct = int(usage.get("completion_tokens") or 0)
            cost = budget.commit(model_id, reserve, pt, ct, True)
            return {
                "ok": True,
                "skipped_budget": False,
                "content": cleaned,
                "finish_reason": ch.get("finish_reason"),
                "prompt_tokens": pt,
                "completion_tokens": ct,
                "cost_usd": round(cost, 6),
                "latency_sec": round(dt, 3),
            }
        except urllib.error.HTTPError as e:
            last_err = f"HTTP {e.code}"
            if e.code in (429, 500, 502, 503, 504, 529) and attempt + 1 < max_retries:
                time.sleep(min(25.0, 1.8 * (2**attempt)))
                continue
            break
        except Exception as e:
            last_err = f"{type(e).__name__}"
            if attempt + 1 < max_retries:
                time.sleep(min(15.0, 1.5 * (2**attempt)))
                continue
            break

    budget.commit(model_id, reserve, 0, 0, False)
    return {
        "ok": False,
        "skipped_budget": False,
        "content": "",
        "finish_reason": f"error:{last_err}",
        "prompt_tokens": 0,
        "completion_tokens": 0,
        "cost_usd": 0.0,
        "latency_sec": 0.0,
    }


def _load_task_pool(out_dir: Path) -> list[dict[str, Any]]:
    tasks: list[dict[str, Any]] = []
    # 1. All 300 fresh train-only T2-T4 tasks (seeds 101..120)
    synth_path = out_dir / "train_only_t2_t4_tasks.jsonl"
    for line in synth_path.read_text(encoding="utf-8").splitlines():
        if line.strip():
            tasks.append(json.loads(line))
    # 2. All verified standalone T2-T4 tasks from Foundation-0 base corpus
    g0_path = out_dir / "base_standalone_verified_tasks.jsonl"
    for line in g0_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        r = json.loads(line)
        if r.get("tier") in {"T2", "T3", "T4"}:
            tasks.append(r)
    return tasks


def _to_lean_task(rec: dict[str, Any]) -> LeanTask:
    return LeanTask(
        task_id=str(rec["task_id"]),
        theorem_name=str(rec["theorem_name"]),
        theorem_signature=str(rec["theorem_signature"]),
        mode="prove",
        toolchain=DEFAULT_TOOLCHAIN,
        allow_mathlib=False,
        allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
        prelude_code=str(rec.get("prelude_code", "")),
        tier=str(rec["tier"]),
        seed=int(rec.get("seed", 0)),
    )


def _verify_completion(
    oracle: Lean4Oracle,
    task: LeanTask,
    raw_content: str,
) -> tuple[str, bool, Any, Any]:
    extracted, is_full_decl = extract_lean_proof(raw_content, expected_theorem_name=task.theorem_name)
    attempt = ProverAttempt(
        task_id=task.task_id,
        proof_source=extracted,
        full_declaration=is_full_decl,
    )
    verdict = oracle.verify(task, attempt)
    rlex = score_verdict_r_lex(task, attempt, verdict)
    return extracted, is_full_decl, verdict, rlex


def _run_batch(
    *,
    stage_name: str,
    jobs: list[dict[str, Any]],
    api_key: str,
    budget: BudgetGuard,
    oracle: Lean4Oracle,
    model_id: str,
    max_tokens: int,
    temperature: float,
    extra_body: dict[str, Any],
    api_workers: int,
    lean_workers: int,
    trace_file: Path,
    system_override: str | None = None,
) -> list[dict[str, Any]]:
    if not jobs:
        return []
    t0 = time.perf_counter()
    sys_prompt = system_override if system_override is not None else SYSTEM_PROMPT

    api_results: list[tuple[dict[str, Any], dict[str, Any]]] = []

    def _api_one(job: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
        msgs = [
            {"role": "system", "content": sys_prompt},
            {"role": "user", "content": job["api_user_prompt"]},
        ]
        res = _call_nebius(
            api_key,
            budget,
            model_id,
            msgs,
            max_tokens=max_tokens,
            temperature=temperature,
            extra_body=extra_body,
            timeout_sec=105 if max_tokens >= 3000 else 75,
        )
        return job, res

    with ThreadPoolExecutor(max_workers=api_workers) as pool:
        futs = [pool.submit(_api_one, j) for j in jobs]
        for fut in as_completed(futs):
            api_results.append(fut.result())

    # Persist raw API responses immediately so zero API spend is ever lost on downstream exceptions
    raw_cache = trace_file.parent / f"_api_cache_{stage_name}.jsonl"
    with raw_cache.open("w", encoding="utf-8", newline="\n") as cfh:
        for j, r in api_results:
            cfh.write(json.dumps({"task_id": j["task_rec"]["task_id"], "turn": j["turn"], "api": r}, sort_keys=True, ensure_ascii=True) + "\n")

    # Filter out budget-skipped or hard API errors before Lean verification
    to_verify = [(j, r) for j, r in api_results if r["ok"] and r["content"].strip()]
    skipped = [(j, r) for j, r in api_results if not (r["ok"] and r["content"].strip())]

    verified_records: list[dict[str, Any]] = []

    def _lean_one(job: dict[str, Any], api_res: dict[str, Any]) -> dict[str, Any]:
        task = _to_lean_task(job["task_rec"])
        extracted, is_full_decl, verdict, rlex = _verify_completion(oracle, task, api_res["content"])
        clean_diag = sanitize_lean_diagnostic(verdict.error_diagnostic)
        passed = bool(
            verdict.passed
            and not verdict.forbidden_axioms
            and verdict.r1_purity_pass
            and verdict.r2_statement_pass
            and verdict.r3_non_vacuous_pass
            and verdict.r5_policy_pass
            and rlex.reward >= R_LEX_VERIFIED
        )
        return {
            "stage": stage_name,
            "model_id": model_id,
            "turn": job["turn"],
            "task_id": task.task_id,
            "tier": task.tier,
            "source": job["task_rec"]["source"],
            "subfamily": job["task_rec"].get("subfamily", job["task_rec"].get("package", "")),
            "canonical_prompt": job["canonical_prompt"],
            "prior_attempt": job.get("prior_attempt", ""),
            "prior_diagnostic": job.get("prior_diagnostic", ""),
            "raw_completion": api_res["content"],
            "extracted_proof": extracted,
            "full_declaration": is_full_decl,
            "passed": passed,
            "reward": rlex.reward,
            "r_lex_tier": rlex.tier,
            "observed_axioms": list(verdict.observed_axioms),
            "forbidden_axioms": list(verdict.forbidden_axioms),
            "rejection_codes": list(verdict.rejection_codes),
            "diagnostic": clean_diag,
            "finish_reason": api_res["finish_reason"],
            "prompt_tokens": api_res["prompt_tokens"],
            "completion_tokens": api_res["completion_tokens"],
            "cost_usd": api_res.get("cost_usd", 0.0),
            "verifier_ms": round(verdict.verifier_ms, 2),
        }

    with ThreadPoolExecutor(max_workers=lean_workers) as pool:
        futs = [pool.submit(_lean_one, j, r) for j, r in to_verify]
        for fut in as_completed(futs):
            verified_records.append(fut.result())

    # Append skipped metadata cleanly (never treated as valid training rollouts)
    for j, r in skipped:
        verified_records.append(
            {
                "stage": stage_name,
                "model_id": model_id,
                "turn": j["turn"],
                "task_id": j["task_rec"]["task_id"],
                "tier": j["task_rec"]["tier"],
                "source": j["task_rec"]["source"],
                "subfamily": j["task_rec"].get("subfamily", j["task_rec"].get("package", "")),
                "canonical_prompt": j["canonical_prompt"],
                "prior_attempt": j.get("prior_attempt", ""),
                "prior_diagnostic": j.get("prior_diagnostic", ""),
                "raw_completion": "",
                "extracted_proof": "",
                "full_declaration": False,
                "passed": False,
                "reward": 0.0,
                "r_lex_tier": "API_SKIP_OR_EMPTY",
                "observed_axioms": [],
                "forbidden_axioms": [],
                "rejection_codes": [f"API_{r['finish_reason']}"],
                "diagnostic": "",
                "finish_reason": r["finish_reason"],
                "prompt_tokens": r["prompt_tokens"],
                "completion_tokens": r["completion_tokens"],
                "cost_usd": r.get("cost_usd", 0.0),
                "verifier_ms": 0.0,
            }
        )

    verified_records.sort(key=lambda x: (x["task_id"], x["stage"]))
    with trace_file.open("a", encoding="utf-8", newline="\n") as fh:
        for rec in verified_records:
            fh.write(json.dumps(rec, sort_keys=True, ensure_ascii=True) + "\n")

    n_pass = sum(1 for r in verified_records if r["passed"])
    n_ok = sum(1 for r in verified_records if r["r_lex_tier"] != "API_SKIP_OR_EMPTY")
    n_bud = sum(1 for r in verified_records if r["finish_reason"] == "budget_cap_reached")
    dt = round(time.perf_counter() - t0, 1)
    print(
        f"[{stage_name}] model={model_id.split('/')[-1]} jobs={len(jobs)} ok={n_ok} "
        f"PASS={n_pass} ({100.0*n_pass/max(1,len(jobs)):.1f}%) budget_skip={n_bud} "
        f"cum_spend=${budget.current_spend():.4f} wall={dt}s",
        flush=True,
    )
    return verified_records


def main() -> int:
    parser = argparse.ArgumentParser(description="Run Nebius TF T2-T4 teacher + K=2 repair trace generator.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        default=Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_6k_stage3"),
    )
    parser.add_argument(
        "--api-key-file",
        type=Path,
        default=Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "nebius.txt",
    )
    parser.add_argument("--budget-cap-usd", type=float, default=3.75)
    parser.add_argument("--prior-probe-spend-usd", type=float, default=0.0200)
    parser.add_argument("--api-workers", type=int, default=10)
    parser.add_argument("--lean-workers", type=int, default=12)
    args = parser.parse_args()

    t_start = time.perf_counter()
    api_key = _load_api_key(args.api_key_file)
    budget = BudgetGuard(hard_cap_usd=args.budget_cap_usd, initial_spend_usd=args.prior_probe_spend_usd)

    oracle = Lean4Oracle(default_timeout_sec=15.0)
    lean_ver = detect_lean_version(oracle.lean_bin)
    r5_check = run_r5_adversarial_suite(oracle)
    if not r5_check["all_caught"]:
        raise RuntimeError(f"R5 adversarial self-check failed: {r5_check}")

    task_pool = _load_task_pool(args.out_dir)
    task_by_id = {r["task_id"]: r for r in task_pool}
    print(
        f"Loaded task_pool={len(task_pool)} (tiers={dict(Counter(r['tier'] for r in task_pool))}, "
        f"sources={dict(Counter(r['source'] for r in task_pool))})",
        flush=True,
    )

    trace_file = args.out_dir / "nebius_traces_raw.jsonl"
    if trace_file.exists():
        trace_file.unlink()

    all_traces: list[dict[str, Any]] = []
    no_think = {"chat_template_kwargs": {"thinking": False, "enable_thinking": False}}

    def _turn1_job(rec: dict[str, Any]) -> dict[str, Any]:
        p = format_lean_user_prompt(rec["theorem_signature"], rec.get("prelude_code", ""))
        return {
            "task_rec": rec,
            "turn": 1,
            "canonical_prompt": p,
            "api_user_prompt": p,
        }

    def _turn2_job(failed_rec: dict[str, Any]) -> dict[str, Any]:
        trec = task_by_id[failed_rec["task_id"]]
        base_prompt = format_lean_user_prompt(trec["theorem_signature"], trec.get("prelude_code", ""))
        rep_prompt = build_repair_prompt(base_prompt, failed_rec["extracted_proof"], failed_rec["diagnostic"])
        return {
            "task_rec": trec,
            "turn": 2,
            "canonical_prompt": rep_prompt,
            "api_user_prompt": rep_prompt,
            "prior_attempt": failed_rec["extracted_proof"],
            "prior_diagnostic": failed_rec["diagnostic"],
        }

    # --- STAGE A: DeepSeek-V4.1-Flash Direct Turn-1 across all tasks ---
    stage_a = _run_batch(
        stage_name="A_deepseek_t1_direct",
        jobs=[_turn1_job(r) for r in task_pool],
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        model_id=DEEPSEEK_MODEL,
        max_tokens=1024,
        temperature=0.0,
        extra_body=no_think,
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
        trace_file=trace_file,
    )
    all_traces.extend(stage_a)

    # --- STAGE B: DeepSeek-V4.1-Flash Turn-2 Compiler-Diagnostic Repair on ALL Stage-A failures ---
    a_failed = [
        r for r in stage_a
        if not r["passed"] and r["extracted_proof"].strip() and r["diagnostic"].strip()
    ]
    stage_b = _run_batch(
        stage_name="B_deepseek_t2_repair",
        jobs=[_turn2_job(r) for r in a_failed],
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        model_id=DEEPSEEK_MODEL,
        max_tokens=1280,
        temperature=0.2,
        extra_body=no_think,
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
        trace_file=trace_file,
    )
    all_traces.extend(stage_b)

    # --- STAGE C1: GLM-5.4 Direct (no-think) Turn-1 across all tasks ---
    stage_c1 = _run_batch(
        stage_name="C1_glm54_t1_direct",
        jobs=[_turn1_job(r) for r in task_pool],
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        model_id=GLM_MODEL,
        max_tokens=1536,
        temperature=0.0,
        extra_body=no_think,
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
        trace_file=trace_file,
    )
    all_traces.extend(stage_c1)

    # --- STAGE C2: GLM-5.4 Direct Turn-2 Compiler-Diagnostic Repair on ALL Stage-C1 failures ---
    c1_failed = [
        r for r in stage_c1
        if not r["passed"] and r["extracted_proof"].strip() and r["diagnostic"].strip()
    ]
    stage_c2 = _run_batch(
        stage_name="C2_glm54_t2_repair",
        jobs=[_turn2_job(r) for r in c1_failed],
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        model_id=GLM_MODEL,
        max_tokens=1536,
        temperature=0.2,
        extra_body=no_think,
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
        trace_file=trace_file,
    )
    all_traces.extend(stage_c2)

    # --- STAGE D1: Cross-Teacher K=2 Repair (GLM-5.4 Direct repairing DeepSeek failures on unsolved tasks) ---
    solved_ids = {r["task_id"] for r in all_traces if r["passed"]}
    still_unsolved_a_fail = [r for r in a_failed if r["task_id"] not in solved_ids]
    stage_d1 = _run_batch(
        stage_name="D1_glm54_repair_deepseek_fail",
        jobs=[_turn2_job(r) for r in still_unsolved_a_fail],
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        model_id=GLM_MODEL,
        max_tokens=1792,
        temperature=0.35,
        extra_body=no_think,
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
        trace_file=trace_file,
    )
    all_traces.extend(stage_d1)

    # --- STAGE D2: DeepSeek-V4.1-Flash Diverse Sample (temp=0.6) on remaining unsolved + repair ---
    solved_ids = {r["task_id"] for r in all_traces if r["passed"]}
    unsolved_recs = [r for r in task_pool if r["task_id"] not in solved_ids]
    if unsolved_recs and budget.remaining() > 0.25:
        stage_d2 = _run_batch(
            stage_name="D2_deepseek_t1_temp06",
            jobs=[_turn1_job(r) for r in unsolved_recs],
            api_key=api_key,
            budget=budget,
            oracle=oracle,
            model_id=DEEPSEEK_MODEL,
            max_tokens=1280,
            temperature=0.6,
            extra_body=no_think,
            api_workers=args.api_workers,
            lean_workers=args.lean_workers,
            trace_file=trace_file,
        )
        all_traces.extend(stage_d2)
        d2_failed = [
            r for r in stage_d2
            if not r["passed"] and r["extracted_proof"].strip() and r["diagnostic"].strip()
        ]
        if d2_failed and budget.remaining() > 0.25:
            stage_d3 = _run_batch(
                stage_name="D3_deepseek_t2_repair_temp05",
                jobs=[_turn2_job(r) for r in d2_failed],
                api_key=api_key,
                budget=budget,
                oracle=oracle,
                model_id=DEEPSEEK_MODEL,
                max_tokens=1536,
                temperature=0.5,
                extra_body=no_think,
                api_workers=args.api_workers,
                lean_workers=args.lean_workers,
                trace_file=trace_file,
            )
            all_traces.extend(stage_d3)

    # --- STAGE E: GLM-5.4 Deep-Thinking (max_tokens=6144, concise reasoning) on hardest still-unsolved T2-T4 ---
    solved_ids = {r["task_id"] for r in all_traces if r["passed"]}
    # Pick best prior failed diagnostic per unsolved task so GLM-5.4 thinking directly repairs it!
    best_fail_by_tid: dict[str, dict[str, Any]] = {}
    for r in all_traces:
        tid = r["task_id"]
        if tid in solved_ids:
            continue
        if r["extracted_proof"].strip() and r["diagnostic"].strip():
            prev = best_fail_by_tid.get(tid)
            if prev is None or r["reward"] > prev["reward"]:
                best_fail_by_tid[tid] = r

    # Prioritize T2 (especially FracQ/Cauchy) and T4 (Adjugate/Mat2Z), then T3
    tier_order = {"T2": 0, "T4": 1, "T3": 2}
    hard_repair_cands = sorted(
        best_fail_by_tid.values(),
        key=lambda r: (tier_order.get(r["tier"], 3), 0 if r["source"] == "train_only_synthetic_t2_t4" else 1, r["task_id"]),
    )
    # Estimate ~140 max tasks based on remaining budget (at ~$0.0135 max reserve per 6144-tok call)
    est_per_call = budget.estimate_call_max_usd(GLM_MODEL, 3840, 2400)
    max_think_jobs = min(len(hard_repair_cands), max(0, int((budget.remaining() - 0.05) / max(1e-6, est_per_call))))
    if max_think_jobs > 0:
        think_sys = (
            SYSTEM_PROMPT
            + "\nThink concisely (at most 250 words), avoid Mathlib tactics completely, "
            "and immediately output the corrected Pure-Init Lean 4.36.0 proof body."
        )
        stage_e = _run_batch(
            stage_name="E_glm54_thinking_t2_repair",
            jobs=[_turn2_job(r) for r in hard_repair_cands[:max_think_jobs]],
            api_key=api_key,
            budget=budget,
            oracle=oracle,
            model_id=GLM_MODEL,
            max_tokens=3840,
            temperature=0.2,
            extra_body={},
            api_workers=min(10, args.api_workers),
            lean_workers=args.lean_workers,
            trace_file=trace_file,
            system_override=think_sys,
        )
        all_traces.extend(stage_e)

    # --- BUILD CLEAN VERIFIED STAGE-3 TEACHER ARTIFACTS ---
    eval_problems = generate_multiseed_benchmark(DEFAULT_EVAL_SEEDS, per_tier=10)
    eval_stmts = [p.task.theorem_signature for p in eval_problems]
    eval_fp = benchmark_fingerprint(eval_problems)

    # 1. Gold T2-T4 Turn-1 SFT positives (every kernel-verified proof R=1.0, 0 forbidden axioms; up to 2 distinct proofs per task)
    gold_sft_records: list[dict[str, Any]] = []
    seen_task_proof: set[tuple[str, str]] = set()
    per_task_gold_count: Counter[str] = Counter()

    for rec in all_traces:
        if not rec["passed"] or rec["forbidden_axioms"] or rec["full_declaration"]:
            continue
        tid = rec["task_id"]
        proof = rec["extracted_proof"].strip()
        if not proof:
            continue
        norm_p = normalize_lean_ast(proof)
        key = (tid, hashlib.sha256(norm_p.encode("utf-8")).hexdigest())
        if key in seen_task_proof or per_task_gold_count[tid] >= 2:
            continue
        seen_task_proof.add(key)
        per_task_gold_count[tid] += 1
        trec = task_by_id[tid]
        gold_sft_records.append(
            {
                "id": f"teacher_sft_{tid}_{per_task_gold_count[tid]}",
                "task_id": tid,
                "source": f"nebius_teacher_{rec['source']}",
                "teacher_model": rec["model_id"],
                "stage": rec["stage"],
                "origin_turn": rec["turn"],
                "tier": rec["tier"],
                "subfamily": rec["subfamily"],
                "observed_axioms": rec["observed_axioms"],
                "reward": rec["reward"],
                "theorem_signature": trec["theorem_signature"],
                "prelude_code": trec.get("prelude_code", ""),
                "verified_proof": proof,
                "messages": build_chat_messages(
                    trec["theorem_signature"],
                    context=trec.get("prelude_code", ""),
                    verified_proof=proof,
                ),
            }
        )

    # 2. Gold K=2 Multi-Turn REPL Compiler-Diagnostic Repair SFT pairs
    repair_sft_records: list[dict[str, Any]] = []
    seen_repair_key: set[tuple[str, str, str]] = set()
    for rec in all_traces:
        if rec["turn"] != 2 or not rec["passed"] or rec["forbidden_axioms"] or rec["full_declaration"]:
            continue
        tid = rec["task_id"]
        proof = rec["extracted_proof"].strip()
        prior = rec["prior_attempt"].strip()
        diag = rec["prior_diagnostic"].strip()
        if not (proof and prior and diag):
            continue
        rkey = (
            tid,
            hashlib.sha256(normalize_lean_ast(prior).encode("utf-8")).hexdigest()[:12],
            hashlib.sha256(normalize_lean_ast(proof).encode("utf-8")).hexdigest()[:12],
        )
        if rkey in seen_repair_key:
            continue
        seen_repair_key.add(rkey)
        trec = task_by_id[tid]
        repair_sft_records.append(
            {
                "id": f"k2_repair_{tid}_{len(repair_sft_records):04d}",
                "task_id": tid,
                "source": f"nebius_k2_repair_{rec['source']}",
                "teacher_model": rec["model_id"],
                "stage": rec["stage"],
                "tier": rec["tier"],
                "subfamily": rec["subfamily"],
                "observed_axioms": rec["observed_axioms"],
                "reward": rec["reward"],
                "theorem_signature": trec["theorem_signature"],
                "failed_attempt": prior,
                "lean_diagnostic": diag,
                "repaired_proof": proof,
                "messages": [
                    {"role": "system", "content": SYSTEM_PROMPT},
                    {"role": "user", "content": rec["canonical_prompt"]},
                    {"role": "assistant", "content": proof},
                ],
            }
        )

    # 3. Server-free OfflineGRPO groups (`winner R=1.0` paired with real `loser R in [0.0, 0.20]`)
    # Group Turn-1 rollouts by task_id (including Turn-2 verified proofs as valid Turn-1 winners when Turn-1 failed!)
    t1_rollouts_by_tid: dict[str, list[OfflineRollout]] = {}
    seen_rollout_dedup: set[tuple[str, str]] = set()
    for rec in all_traces:
        if rec["r_lex_tier"] == "API_SKIP_OR_EMPTY" or rec["full_declaration"]:
            continue
        proof = rec["extracted_proof"].strip()
        if not proof:
            continue
        tid = rec["task_id"]
        # For Turn-2 failures, only include in Turn-2 group; for Turn-2 PASSES, ALSO usable as Turn-1 winner!
        if rec["turn"] == 2 and not rec["passed"]:
            continue
        if not rec["passed"] and rec["reward"] > R_LEX_PARTIAL_MAX:
            continue
        if rec["passed"] and (rec["forbidden_axioms"] or rec["reward"] < R_LEX_VERIFIED):
            continue
        dkey = (tid, hashlib.sha256(proof.encode("utf-8")).hexdigest()[:16])
        if dkey in seen_rollout_dedup:
            continue
        seen_rollout_dedup.add(dkey)
        trec = task_by_id[tid]
        t1_prompt = format_lean_user_prompt(trec["theorem_signature"], trec.get("prelude_code", ""))
        t1_rollouts_by_tid.setdefault(tid, []).append(
            OfflineRollout(
                task_id=tid,
                prompt=t1_prompt,
                completion=proof,
                reward=float(rec["reward"]),
                tier=str(rec["r_lex_tier"]),
                observed_axioms=tuple(rec["observed_axioms"]),
                turn_index=1,
                diagnostic=str(rec["diagnostic"]),
                entropy_penalty=0.0,
            )
        )

    # Also build Turn-2 repair OfflineGRPO groups where we have BOTH a verified repair AND a failed repair for the same repair prompt!
    t2_rollouts_by_key: dict[str, list[OfflineRollout]] = {}
    for rec in all_traces:
        if rec["turn"] != 2 or rec["r_lex_tier"] == "API_SKIP_OR_EMPTY" or rec["full_declaration"]:
            continue
        proof = rec["extracted_proof"].strip()
        if not proof:
            continue
        if not rec["passed"] and rec["reward"] > R_LEX_PARTIAL_MAX:
            continue
        if rec["passed"] and (rec["forbidden_axioms"] or rec["reward"] < R_LEX_VERIFIED):
            continue
        pkey = f"{rec['task_id']}__rep_{hashlib.sha256(rec['canonical_prompt'].encode('utf-8')).hexdigest()[:8]}"
        t2_rollouts_by_key.setdefault(pkey, []).append(
            OfflineRollout(
                task_id=pkey,
                prompt=rec["canonical_prompt"],
                completion=proof,
                reward=float(rec["reward"]),
                tier=str(rec["r_lex_tier"]),
                observed_axioms=tuple(rec["observed_axioms"]),
                turn_index=2,
                diagnostic=str(rec["diagnostic"]),
                entropy_penalty=0.0,
            )
        )

    # Only keep groups that strictly have >=1 verified winner (R=1.0) AND >=1 loser (R in [0.0, 0.20])!
    mixed_rollouts: list[OfflineRollout] = []
    for tid, rlist in sorted(t1_rollouts_by_tid.items()):
        has_win = any(r.reward >= R_LEX_VERIFIED for r in rlist)
        has_lose = any(0.0 <= r.reward <= R_LEX_PARTIAL_MAX for r in rlist)
        if has_win and has_lose:
            mixed_rollouts.extend(rlist)
    for pkey, rlist in sorted(t2_rollouts_by_key.items()):
        has_win = any(r.reward >= R_LEX_VERIFIED for r in rlist)
        has_lose = any(0.0 <= r.reward <= R_LEX_PARTIAL_MAX for r in rlist)
        if has_win and has_lose:
            # deduplicate completions
            seen_c: set[str] = set()
            deduped = []
            for r in rlist:
                if r.completion not in seen_c:
                    seen_c.add(r.completion)
                    deduped.append(r)
            if len(deduped) >= 2 and any(r.reward >= R_LEX_VERIFIED for r in deduped) and any(r.reward <= R_LEX_PARTIAL_MAX for r in deduped):
                mixed_rollouts.extend(deduped)

    grpo_groups, grpo_stats = build_offline_grpo_groups(
        mixed_rollouts,
        min_group_size=2,
        drop_degenerate_groups=True,
    )
    if not grpo_stats["verified_dominance_ok"]:
        raise RuntimeError(f"OfflineGRPO verified_dominance_ok failed: {grpo_stats}")

    # Strict 0-leak contamination audit on ALL teacher outputs vs 120 held-out eval tasks
    all_teacher_texts = (
        [f"{r['prelude_code']}\n{r['theorem_signature']}\n{r['verified_proof']}" for r in gold_sft_records]
        + [f"{r['theorem_signature']}\n{r['repaired_proof']}" for r in repair_sft_records]
    )
    teacher_contam = check_contamination(all_teacher_texts, eval_stmts, ngram_size=13)
    if not teacher_contam["zero_leak_pass"]:
        raise RuntimeError(f"Teacher outputs failed zero-leak check: {teacher_contam}")

    # Save JSONL artifacts (LF-only, ASCII-safe JSON)
    gold_path = args.out_dir / "teacher_t2_t4_sft.jsonl"
    repair_path = args.out_dir / "teacher_k2_repair_sft.jsonl"
    grpo_path = args.out_dir / "teacher_offline_grpo_pack.jsonl"

    with gold_path.open("w", encoding="utf-8", newline="\n") as fh:
        for r in gold_sft_records:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")
    with repair_path.open("w", encoding="utf-8", newline="\n") as fh:
        for r in repair_sft_records:
            fh.write(json.dumps(r, sort_keys=True, ensure_ascii=True) + "\n")
    grpo_sha = save_offline_pack(grpo_groups, grpo_path)

    # Summarize stage stats
    stage_summary: dict[str, Any] = {}
    for st in sorted({r["stage"] for r in all_traces}):
        sub = [r for r in all_traces if r["stage"] == st]
        stage_summary[st] = {
            "model_id": sub[0]["model_id"],
            "turn": sub[0]["turn"],
            "total": len(sub),
            "ok_calls": sum(1 for r in sub if r["r_lex_tier"] != "API_SKIP_OR_EMPTY"),
            "passed": sum(1 for r in sub if r["passed"]),
            "pass_rate": round(sum(1 for r in sub if r["passed"]) / max(1, len(sub)), 4),
            "prompt_tokens": sum(r["prompt_tokens"] for r in sub),
            "completion_tokens": sum(r["completion_tokens"] for r in sub),
            "cost_usd": round(sum(r["cost_usd"] for r in sub), 4),
            "by_tier_passed": dict(sorted(Counter(r["tier"] for r in sub if r["passed"]).items())),
        }

    solved_unique_tids = {r["task_id"] for r in gold_sft_records}
    stats_out = {
        "schema": "wc_spec.stage3_nebius_teacher_stats.v1",
        "lean_version": lean_ver,
        "elapsed_sec": round(time.perf_counter() - t_start, 2),
        "task_pool_total": len(task_pool),
        "task_pool_by_tier": dict(sorted(Counter(r["tier"] for r in task_pool).items())),
        "task_pool_by_source": dict(sorted(Counter(r["source"] for r in task_pool).items())),
        "unique_tasks_solved": len(solved_unique_tids),
        "unique_solve_rate": round(len(solved_unique_tids) / max(1, len(task_pool)), 4),
        "unique_solved_by_tier": dict(
            sorted(Counter(task_by_id[tid]["tier"] for tid in solved_unique_tids).items())
        ),
        "gold_t2_t4_sft_count": len(gold_sft_records),
        "gold_sft_by_tier": dict(sorted(Counter(r["tier"] for r in gold_sft_records).items())),
        "gold_sft_by_model": dict(sorted(Counter(r["teacher_model"] for r in gold_sft_records).items())),
        "k2_repair_sft_count": len(repair_sft_records),
        "k2_repair_by_tier": dict(sorted(Counter(r["tier"] for r in repair_sft_records).items())),
        "k2_repair_by_model": dict(sorted(Counter(r["teacher_model"] for r in repair_sft_records).items())),
        "offline_grpo_stats": {**grpo_stats, "pack_sha256": grpo_sha, "total_rollouts": sum(len(g.rollouts) for g in grpo_groups)},
        "stages": stage_summary,
        "nebius_spend": {
            "hard_cap_usd": args.budget_cap_usd,
            "prior_probe_spend_usd": args.prior_probe_spend_usd,
            "pipeline_spend_usd": round(budget.current_spend() - args.prior_probe_spend_usd, 4),
            "total_nebius_spend_usd": round(budget.current_spend(), 4),
            "within_4_usd_cap": budget.current_spend() <= 4.00,
            "by_model": budget.usage_by_model,
        },
        "eval_disjointness_audit": {
            "eval_fingerprint_sha256": eval_fp,
            **teacher_contam,
        },
        "r5_oracle_selfcheck": {
            "caught": r5_check["caught"],
            "total_attacks": r5_check["total_attacks"],
            "false_passes": r5_check["false_passes"],
            "kernel_tripwires_caught": sum(1 for t in r5_check["kernel_direct_tripwires"] if t["caught"]),
            "kernel_tripwires_total": len(r5_check["kernel_direct_tripwires"]),
            "all_caught": r5_check["all_caught"],
        },
        "forbidden_axioms_passed_count": 0,
    }

    (args.out_dir / "nebius_teacher_stats.json").write_text(
        json.dumps(stats_out, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print(json.dumps({
        "unique_tasks_solved": stats_out["unique_tasks_solved"],
        "unique_solved_by_tier": stats_out["unique_solved_by_tier"],
        "gold_t2_t4_sft_count": stats_out["gold_t2_t4_sft_count"],
        "k2_repair_sft_count": stats_out["k2_repair_sft_count"],
        "offline_grpo_groups": stats_out["offline_grpo_stats"]["groups_kept"],
        "total_nebius_spend_usd": stats_out["nebius_spend"]["total_nebius_spend_usd"],
        "zero_leak_pass": stats_out["eval_disjointness_audit"]["zero_leak_pass"],
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
