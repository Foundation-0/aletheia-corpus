"""Stage-4 Nebius Token Factory Frontier Teacher & Live Lean 4.36.0 `K=2` Repair Pipeline.

Synthesizes and LIVE-verifies on Lean 4.36.0 (`<= 4` parallel Lean workers, `CUDA_VISIBLE_DEVICES=""`):
  - `t2_gold_verified_sft.jsonl`: `>= 400` unique verified T2 Gold theorems (QRat + all 6 nonlinear T2 subfamilies)
  - `t3_gold_verified_sft.jsonl`: `>= 250` unique verified T3 Gold theorems (Riccati/inductive/algebraic/matrix/Hadamard/lattice)
  - `k2_repair_traces_sft.jsonl`: `>= 250` verified K=2 error-repair traces (`<= 2048` tokens) with REAL Lean 4.36.0
    compiler diagnostics (explicitly covering QRat, nonlinear T2, and 2048-tok Riccati/T3 problems).

Strict invariants:
  - Nebius API key loaded strictly in-memory via `utf-8-sig` from `$HOME/Documents/aletheia/setup/chabi/nebius.txt`.
    NEVER printed, logged, or serialized anywhere.
  - Hard USD budget ceiling `<= $3.80` (strictly under `$4.00` cap, including `$0.02` pre-run probe allowance).
  - Exact per-call token & USD ledger persisted to `nebius_spend_ledger.jsonl`.
  - Every kept proof passes: Lean 4.36.0 `RC=0`, `0` Mathlib, `0` sorry/admit/axiom, `#print axioms <= {propext, Quot.sound}`,
    `P385` zero-escape PASS, and `0` exact / `0` AST / `0` 13-gram overlap vs the 120 unseen eval problems.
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

HOME = Path.home()
WC_SPEC_SRC = HOME / "Projects" / "wc-spec" / "src"
if str(WC_SPEC_SRC) not in sys.path:
    sys.path.insert(0, str(WC_SPEC_SRC))

from wc_spec.anti_goodhart_gate import audit_pure_init_zero_escape
from wc_spec.eval.fresh_lean_gen import DEFAULT_EVAL_SEEDS, benchmark_fingerprint, generate_multiseed_benchmark
from wc_spec.eval.lean_oracle import (
    Lean4Oracle,
    check_contamination,
    detect_lean_version,
    normalize_lean_ast,
)
from wc_spec.eval.model_eval import extract_lean_proof
from wc_spec.harnesses.protocol import DEFAULT_TOOLCHAIN, PURE_INIT_ALLOWED_AXIOMS, LeanTask, ProverAttempt
from wc_spec.lean_prompts import (
    build_rstation_lean_messages,
    build_structured_k2_repair_plan,
    check_graph_init_guard,
    parse_lean_diagnostic,
)
from wc_spec.offline_grpo import sanitize_lean_diagnostic
from wc_spec.stage3_data import build_rstation_assistant_target_v2

NEBIUS_BASE_URL = "https://api.tokenfactory.nebius.com/v1"
DEEPSEEK_MODEL = "deepseek-ai/DeepSeek-V4.1-Flash-1017-fast"
GLM_MODEL = "zai-org/GLM-5.4"

# Verified Nebius Token Factory pricing ($ per 1M input / output tokens)
MODEL_PRICING_PER_1M: dict[str, tuple[float, float]] = {
    DEEPSEEK_MODEL: (0.20, 0.80),
    GLM_MODEL: (0.60, 2.20),
}

_THINK_RE = re.compile(r"<think>.*?</think>", re.DOTALL | re.IGNORECASE)
_CODE_FENCE_RE = re.compile(r"```(?:lean4?)?\s*\n(.*?)```", re.DOTALL | re.IGNORECASE)

TEACHER_SYSTEM_DIRECT = (
    "You are a Pure-Init Lean 4.36.0 constructive theorem prover.\n"
    "Rules (STRICT):\n"
    "- Pure-Init Lean 4.36.0 ONLY. ZERO Mathlib (`ring`, `linarith`, `nlinarith`, `norm_num`, `aesop`, `positivity`, `field_simp` are FORBIDDEN).\n"
    "- ZERO `sorry`, `admit`, `axiom`, `native_decide`, `Classical.choice`, `set` tactic, `import`, or `set_option`.\n"
    "- Return ONLY the proof body after `:=` (starting with `by` or a proof term) inside ONE ```lean ... ``` block.\n"
    "- Key verified Lean 4.36.0 `Init` idioms:\n"
    "  * Use `simp only [Def1, Def2] at h ⊢` (NOT `unfold ... at h ⊢` which errors if a def is absent from `h`).\n"
    "  * For `Int` squares >= 0: `cases Int.le_total 0 e with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h`.\n"
    "  * CRITICAL for `omega` on products with constants (e.g. `3 * x * (5 * y)`): do NOT apply `Int.mul_comm`/`Nat.mul_comm` across numerals (it pushes numerals right like `x * (x * 9)` which blinds `omega`). Keep numerals on the LEFT via `have a1 : c1 * x * (c2 * y) = (c1*c2) * (x * y) := by rw [Int.mul_assoc, Int.mul_left_comm x c2 y, ← Int.mul_assoc]; rfl` (or `Nat.mul_assoc`/`Nat.mul_left_comm`), then `omega`.\n"
    "  * For `QRat` / `Int.ofNat`: use `Int.ofNat_eq_natCast`, `Int.natCast_add`, `Int.natCast_mul`, `Int.natCast_nonneg`, `Int.natCast_pos`, `Int.mul_le_mul_of_nonneg_left`, `Int.mul_lt_mul_of_pos_left`, `Int.natAbs_of_nonneg`.\n"
    "  * For `QRat.reduce` / `Nat.gcd`: use `Nat.gcd_dvd_left`, `Nat.gcd_dvd_right`, `Int.ofNat_dvd_left`, `Nat.div_mul_cancel`, `Int.ediv_mul_cancel`.\n"
    "  * For recursion with varying state/accumulator: ALWAYS use `induction ... generalizing ... with`."
)

TEACHER_SYSTEM_BARE_K2_SEED = (
    "You are a Pure-Init Lean 4.36.0 theorem prover. Zero Mathlib, zero sorry, zero Classical. "
    "Return ONLY the proof body after `:=` inside ONE ```lean ... ``` block."
)

TEACHER_SYSTEM_REPAIR = (
    "You are a Pure-Init Lean 4.36.0 compiler-error repair specialist.\n"
    "Given a theorem, a failed Lean 4.36.0 attempt, and the EXACT Lean 4.36.0 compiler error, output ONE corrected Pure-Init proof body starting with `by` inside ```lean ... ```.\n"
    "STRICT: NO Mathlib (`ring`, `linarith`, `nlinarith`, `norm_num`, `field_simp`), NO `sorry`/`admit`/`axiom`/`native_decide`/`Classical`, NO `set` tactic (use `let`), NO `import`/`set_option`.\n"
    "Common Lean 4.36.0 fixes:\n"
    "- `Tactic unfold failed`: replace `unfold ... at h ⊢` with `simp only [...] at h ⊢`.\n"
    "- `Unknown constant Int.ofNat_mul`: use `simp only [Int.ofNat_eq_natCast, Int.natCast_mul]` (or `← Int.natCast_mul`).\n"
    "- `omega could not prove` with `x * (x * (a * a))`: `Int.mul_comm` pushed numerals to the right! Expand with `simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]`, then normalize each term keeping numeral LEFT (`have h1 : a * x * (b * y) = ab * (x * y) := by rw [Int.mul_assoc, Int.mul_left_comm x b y, ← Int.mul_assoc]; rfl`), then `omega`.\n"
    "- `Int` square nonneg: `cases Int.le_total 0 e with | inl h => exact Int.mul_nonneg h h | inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h`.\n"
    "- `QRat.reduce`: use `let q := ...; change QRat.equiv (QRat.reduce q) q; unfold QRat.equiv QRat.reduce; dsimp only`, `Nat.gcd_dvd_right`, `Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)`, `Nat.div_mul_cancel`, `Int.ediv_mul_cancel`.\n"
    "- Struct equality goals (`V4`, `GaussZ`, `M2`): `simp only [LocalDefs]; congr 1 <;> omega`.\n"
    "- Varying state/acc in recursion: `induction n generalizing s with` or `induction xs generalizing acc with`."
)


def estimate_tokens(text: str) -> int:
    if not text:
        return 0
    return max(int(len(text) / 2.8) + 1, len(re.findall(r"[A-Za-z_][A-Za-z0-9_']*|\d+|[^\s]", text)))


def _load_api_key(key_file: Path) -> str:
    raw = key_file.read_text(encoding="utf-8-sig").strip()
    line = next((ln.strip() for ln in raw.splitlines() if ln.strip() and not ln.strip().startswith("#")), "")
    if "=" in line and not line.startswith("v1."):
        line = line.split("=", 1)[1].strip().strip('"').strip("'")
    if not line:
        raise RuntimeError("Nebius API key file is empty")
    return line


class BudgetGuard:
    """Thread-safe exact USD spend tracker with hard ceiling enforcement and ledger logging."""

    def __init__(self, hard_cap_usd: float, ledger_path: Path, initial_spend_usd: float = 0.02) -> None:
        self._lock = threading.Lock()
        self.hard_cap_usd = float(hard_cap_usd)
        self.spend_usd = float(initial_spend_usd)
        self.initial_probe_usd = float(initial_spend_usd)
        self.reserved_usd = 0.0
        self.ledger_path = ledger_path
        self.usage_by_model: dict[str, dict[str, Any]] = {}
        self.usage_by_stage: dict[str, dict[str, Any]] = {}

    def estimate_max_usd(self, model_id: str, max_tokens: int, prompt_chars: int) -> float:
        in_rate, out_rate = MODEL_PRICING_PER_1M[model_id]
        return (max(256, prompt_chars // 3) / 1e6) * in_rate + (max_tokens / 1e6) * out_rate

    def try_reserve(self, amount_usd: float) -> bool:
        with self._lock:
            if self.spend_usd + self.reserved_usd + amount_usd > self.hard_cap_usd:
                return False
            self.reserved_usd += amount_usd
            return True

    def commit(
        self,
        *,
        stage: str,
        model_id: str,
        task_id: str,
        turn: int,
        reserved_usd: float,
        prompt_tokens: int,
        completion_tokens: int,
        ok: bool,
        dt_s: float,
        cached: bool = False,
    ) -> float:
        in_rate, out_rate = MODEL_PRICING_PER_1M[model_id]
        actual = (prompt_tokens / 1e6) * in_rate + (completion_tokens / 1e6) * out_rate
        with self._lock:
            if not cached:
                self.reserved_usd = max(0.0, self.reserved_usd - reserved_usd)
            self.spend_usd += actual
            for bucket, key in ((self.usage_by_model, model_id), (self.usage_by_stage, stage)):
                m = bucket.setdefault(
                    key,
                    {"calls": 0, "ok_calls": 0, "prompt_tokens": 0, "completion_tokens": 0, "cost_usd": 0.0},
                )
                m["calls"] += 1
                if ok:
                    m["ok_calls"] += 1
                m["prompt_tokens"] += int(prompt_tokens)
                m["completion_tokens"] += int(completion_tokens)
                m["cost_usd"] = round(m["cost_usd"] + actual, 6)
            if not cached:
                rec = {
                    "ts": round(time.time(), 2),
                    "stage": stage,
                    "model": model_id,
                    "task_id": task_id,
                    "turn": turn,
                    "prompt_tokens": int(prompt_tokens),
                    "completion_tokens": int(completion_tokens),
                    "cost_usd": round(actual, 6),
                    "cum_usd": round(self.spend_usd, 6),
                    "ok": ok,
                    "dt_s": round(dt_s, 3),
                }
                with self.ledger_path.open("a", encoding="utf-8", newline="\n") as fh:
                    fh.write(json.dumps(rec, sort_keys=True, ensure_ascii=True) + "\n")
        return actual


def _clean_extracted_proof(raw_text: str, theorem_name: str) -> str:
    txt = _THINK_RE.sub("", raw_text or "").strip()
    m = _CODE_FENCE_RE.search(txt)
    if m:
        body = m.group(1).strip()
    else:
        ext = extract_lean_proof(txt, expected_theorem_name=theorem_name)
        body = (ext[0] if isinstance(ext, tuple) else str(ext)).strip()
    # If model echoed the theorem header, strip up to `:=`
    if re.match(r"^(?:theorem|lemma)\s+" + re.escape(theorem_name) + r"\b", body):
        idx = body.find(":=")
        if idx >= 0:
            body = body[idx + 2 :].strip()
    if body.startswith(":="):
        body = body[2:].strip()
    return body.strip()


def _call_nebius_chat(
    *,
    api_key: str,
    model_id: str,
    messages: list[dict[str, str]],
    max_tokens: int,
    temperature: float,
    budget: BudgetGuard,
    stage: str,
    task_id: str,
    turn: int,
) -> dict[str, Any]:
    prompt_chars = sum(len(m["content"]) for m in messages)
    est = budget.estimate_max_usd(model_id, max_tokens, prompt_chars)
    if not budget.try_reserve(est):
        return {"ok": False, "error": "budget_cap_reached", "content": "", "prompt_tokens": 0, "completion_tokens": 0}

    payload: dict[str, Any] = {
        "model": model_id,
        "messages": messages,
        "temperature": temperature,
        "max_tokens": max_tokens,
        "chat_template_kwargs": {"thinking": False, "enable_thinking": False},
    }
    body = json.dumps(payload).encode("utf-8")
    t0 = time.perf_counter()
    last_err = ""
    for att in range(4):
        req = urllib.request.Request(
            f"{NEBIUS_BASE_URL}/chat/completions",
            data=body,
            headers={
                "Authorization": f"Bearer {api_key}",
                "Content-Type": "application/json",
                "User-Agent": "wc-spec-stage4-corpus/1.0",
            },
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=90) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            dt = time.perf_counter() - t0
            ch = data["choices"][0]
            msg = ch.get("message", {})
            content = str(msg.get("content") or "")
            usage = data.get("usage") or {}
            pt = int(usage.get("prompt_tokens") or 0)
            ct = int(usage.get("completion_tokens") or 0)
            cost = budget.commit(
                stage=stage, model_id=model_id, task_id=task_id, turn=turn,
                reserved_usd=est, prompt_tokens=pt, completion_tokens=ct, ok=True, dt_s=dt,
            )
            return {
                "ok": True,
                "task_id": task_id,
                "model": model_id,
                "stage": stage,
                "turn": turn,
                "finish_reason": ch.get("finish_reason"),
                "content": content,
                "prompt_tokens": pt,
                "completion_tokens": ct,
                "cost_usd": round(cost, 6),
                "dt_s": round(dt, 3),
            }
        except urllib.error.HTTPError as e:
            last_err = f"HTTP {e.code}"
            if e.code in (429, 500, 502, 503, 504, 529) and att < 3:
                time.sleep(1.5 * (2**att))
                continue
            break
        except Exception as e:
            last_err = f"{type(e).__name__}: {e}"
            if att < 3:
                time.sleep(1.5 * (2**att))
                continue
            break

    dt = time.perf_counter() - t0
    budget.commit(
        stage=stage, model_id=model_id, task_id=task_id, turn=turn,
        reserved_usd=est, prompt_tokens=0, completion_tokens=0, ok=False, dt_s=dt,
    )
    return {
        "ok": False,
        "task_id": task_id,
        "model": model_id,
        "stage": stage,
        "turn": turn,
        "error": last_err,
        "content": "",
        "prompt_tokens": 0,
        "completion_tokens": 0,
        "cost_usd": 0.0,
        "dt_s": round(dt, 3),
    }


def _build_t1_user(task: dict[str, Any]) -> str:
    parts: list[str] = []
    if task["prelude_code"].strip():
        parts.append(f"Context (Pure-Init Lean 4.36.0):\n```lean\n{task['prelude_code'].strip()}\n```")
    parts.append(f"Prove in Pure-Init Lean 4.36.0 (return ONLY the proof body after `:=`):\n```lean\n{task['theorem_signature'].strip()} :=\n```")
    return "\n\n".join(parts)


def _build_t2_user(task: dict[str, Any], failed_attempt: str, lean_diag: str) -> str:
    parts: list[str] = []
    if task["prelude_code"].strip():
        parts.append(f"Context (Pure-Init Lean 4.36.0):\n```lean\n{task['prelude_code'].strip()}\n```")
    parts.append(f"Target Theorem:\n```lean\n{task['theorem_signature'].strip()} :=\n```")
    parts.append(f"Failed Turn-1 Attempt:\n```lean\n{failed_attempt.strip()}\n```")
    clean_d = sanitize_lean_diagnostic(lean_diag)[:1400]
    parts.append(f"Exact Lean 4.36.0 Compiler Error:\n```\n{clean_d}\n```")
    parts.append("Fix the compiler error and return ONLY the corrected Pure-Init Lean 4.36.0 proof body inside ONE ```lean ... ``` block.")
    return "\n\n".join(parts)


def _verify_proof_live(oracle: Lean4Oracle, task: dict[str, Any], proof_body: str) -> tuple[bool, list[str], str]:
    p = (proof_body or "").strip()
    if not p:
        return False, [], "empty proof body"
    full = (
        f"{task['prelude_code']}\n\n{task['theorem_signature']} :=\n{p}\n"
        if task["prelude_code"].strip()
        else f"{task['theorem_signature']} :=\n{p}\n"
    )
    ze = audit_pure_init_zero_escape(full, allowed_axioms=PURE_INIT_ALLOWED_AXIOMS)
    lt = LeanTask(
        task_id=task["task_id"],
        theorem_name=task["theorem_name"],
        theorem_signature=task["theorem_signature"],
        mode="prove",
        toolchain=DEFAULT_TOOLCHAIN,
        allow_mathlib=False,
        allowed_axioms=PURE_INIT_ALLOWED_AXIOMS,
        prelude_code=task["prelude_code"],
        tier=task["tier"],
        seed=int(task["seed"]),
    )
    v = oracle.verify(lt, ProverAttempt(task_id=lt.task_id, proof_source=p, full_declaration=False))
    if not ze.passed:
        diag = v.error_diagnostic or f"P385 zero-escape rejection: {ze.rejection_codes}"
        return False, list(v.observed_axioms), diag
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
    return ok, sorted(v.observed_axioms), ("" if ok else (v.error_diagnostic or "; ".join(v.rejection_codes)))


def _run_stage(
    *,
    stage_name: str,
    model_id: str,
    jobs: list[dict[str, Any]],
    system_prompt: str,
    max_tokens: int,
    temperature: float,
    turn: int,
    api_key: str,
    budget: BudgetGuard,
    oracle: Lean4Oracle,
    cache_path: Path,
    api_workers: int,
    lean_workers: int,
) -> list[dict[str, Any]]:
    """Run a resumable Nebius API batch + live Lean 4.36.0 verification batch."""
    cached: dict[str, dict[str, Any]] = {}
    if cache_path.is_file():
        for ln in cache_path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                r = json.loads(ln)
                cached[r["job_key"]] = r
                # Replay cached spend into budget guard accurately
                budget.commit(
                    stage=stage_name,
                    model_id=r["model"],
                    task_id=r["task_id"],
                    turn=turn,
                    reserved_usd=0.0,
                    prompt_tokens=int(r.get("prompt_tokens", 0)),
                    completion_tokens=int(r.get("completion_tokens", 0)),
                    ok=bool(r.get("ok", False)),
                    dt_s=0.0,
                    cached=True,
                )

    pending = [j for j in jobs if j["job_key"] not in cached]
    print(
        f"[{stage_name}] model={model_id} turn={turn} total={len(jobs)} cached={len(cached)} pending={len(pending)} "
        f"cum_usd=${budget.spend_usd:.4f}/{budget.hard_cap_usd:.2f}",
        flush=True,
    )

    cache_lock = threading.Lock()

    def _do_api(job: dict[str, Any]) -> dict[str, Any]:
        msgs = [{"role": "system", "content": system_prompt}, {"role": "user", "content": job["user_prompt"]}]
        res = _call_nebius_chat(
            api_key=api_key,
            model_id=model_id,
            messages=msgs,
            max_tokens=max_tokens,
            temperature=temperature,
            budget=budget,
            stage=stage_name,
            task_id=job["task"]["task_id"],
            turn=turn,
        )
        res["job_key"] = job["job_key"]
        res["failed_attempt_in"] = job.get("failed_attempt", "")
        res["lean_diagnostic_in"] = job.get("lean_diagnostic", "")
        if res.get("ok"):
            with cache_lock:
                with cache_path.open("a", encoding="utf-8", newline="\n") as fh:
                    fh.write(json.dumps(res, sort_keys=True, ensure_ascii=True) + "\n")
        return res

    api_results: dict[str, dict[str, Any]] = dict(cached)
    if pending:
        t_api = time.perf_counter()
        done_api = 0
        with ThreadPoolExecutor(max_workers=api_workers) as pool:
            futs = [pool.submit(_do_api, j) for j in pending]
            for fut in as_completed(futs):
                r = fut.result()
                api_results[r["job_key"]] = r
                done_api += 1
                if done_api % 100 == 0 or done_api == len(pending):
                    print(
                        f"  [{stage_name}] api {done_api}/{len(pending)} "
                        f"cum_usd=${budget.spend_usd:.4f} ({time.perf_counter()-t_api:.1f}s)",
                        flush=True,
                    )

    # Live Lean 4.36.0 verification on <= 4 workers
    task_by_key = {j["job_key"]: j["task"] for j in jobs}
    ver_items = [(jk, task_by_key[jk], api_results[jk]) for jk in task_by_key if jk in api_results and api_results[jk].get("ok")]

    def _do_lean(item: tuple[str, dict[str, Any], dict[str, Any]]) -> dict[str, Any]:
        jk, task, res = item
        proof = _clean_extracted_proof(res.get("content", ""), task["theorem_name"])
        ok, obs_ax, diag = _verify_proof_live(oracle, task, proof)
        return {
            "job_key": jk,
            "task": task,
            "stage": stage_name,
            "model": res["model"],
            "turn": turn,
            "proof": proof,
            "passed": ok,
            "observed_axioms": obs_ax,
            "diagnostic": diag,
            "failed_attempt_in": res.get("failed_attempt_in", ""),
            "lean_diagnostic_in": res.get("lean_diagnostic_in", ""),
        }

    verified: list[dict[str, Any]] = []
    t_lean = time.perf_counter()
    with ThreadPoolExecutor(max_workers=lean_workers) as pool:
        for fut in as_completed([pool.submit(_do_lean, it) for it in ver_items]):
            verified.append(fut.result())

    pass_cnt = sum(1 for v in verified if v["passed"])
    pass_by_tier = Counter(v["task"]["tier"] for v in verified if v["passed"])
    print(
        f"  [{stage_name}] LIVE LEAN 4.36.0: {pass_cnt}/{len(verified)} PASS ({100.0*pass_cnt/max(1,len(verified)):.1f}%) "
        f"by_tier={dict(pass_by_tier)} | cum_usd=${budget.spend_usd:.4f} ({time.perf_counter()-t_lean:.1f}s)",
        flush=True,
    )
    return verified


def _format_gold_record(v: dict[str, Any], lean_ver: str) -> dict[str, Any] | None:
    task = v["task"]
    tier = task["tier"]
    msgs = build_rstation_lean_messages(
        task["theorem_signature"],
        context=task["prelude_code"],
        tier=tier,
        prompt_style="rstation_p40_v2",
        include_cheatsheet=True,
    )
    msgs.append({"role": "assistant", "content": build_rstation_assistant_target_v2(v["proof"], tier=tier)})
    tok_est = sum(estimate_tokens(m["content"]) for m in msgs)
    if tok_est > 2048:
        return None
    rid = f"s4gold_{tier.lower()}_{task['task_id']}"
    return {
        "id": rid,
        "task_id": task["task_id"],
        "dataset_split": f"stage4_{tier.lower()}_gold",
        "tier": tier,
        "subfamily": task["subfamily"],
        "pattern": task["pattern"],
        "seed": int(task["seed"]),
        "split_role": task["split_role"],
        "source": v["model"],
        "teacher_model": v["model"],
        "stage": v["stage"],
        "origin_turn": int(v["turn"]),
        "theorem_name": task["theorem_name"],
        "prelude_code": task["prelude_code"],
        "theorem_signature": task["theorem_signature"],
        "verified_proof": v["proof"],
        "ast_hash": task["ast_hash"],
        "observed_axioms": v["observed_axioms"],
        "p385_zero_escape": True,
        "lean_version": lean_ver,
        "token_count_est": tok_est,
        "messages": msgs,
    }


def _format_k2_record(v: dict[str, Any], lean_ver: str) -> dict[str, Any] | None:
    task = v["task"]
    tier = task["tier"]
    failed = (v["failed_attempt_in"] or "").strip()
    diag = (v["lean_diagnostic_in"] or "").strip()
    repaired = (v["proof"] or "").strip()
    if not failed or not diag or not repaired or failed == repaired:
        return None
    clean_diag = sanitize_lean_diagnostic(diag)[:1100]
    guard = check_graph_init_guard(task["theorem_signature"], context=task["prelude_code"], tier=tier)
    if guard.passed:
        plan = build_structured_k2_repair_plan(
            task["theorem_signature"],
            failed,
            clean_diag,
            context=task["prelude_code"],
            tier=tier,
            include_cheatsheet=True,
            prompt_style="rstation_p40_v2",
        )
        msgs = list(plan.messages)
        err_cls = plan.diagnostic.error_class
    else:
        parsed = parse_lean_diagnostic(clean_diag)
        msgs = build_rstation_lean_messages(
            task["theorem_signature"],
            context=task["prelude_code"],
            tier=tier,
            prompt_style="rstation_p40_v2",
            include_cheatsheet=True,
            prior_attempt=failed,
            diagnostic=clean_diag,
        )
        err_cls = parsed.error_class
    msgs.append(
        {
            "role": "assistant",
            "content": build_rstation_assistant_target_v2(repaired, tier=tier, error_class=err_cls),
        }
    )
    tok_est = sum(estimate_tokens(m["content"]) for m in msgs)
    # If structured cheatsheet pushed slightly over 2048 tokens, trim diagnostic cleanly to fit <= 2048
    if tok_est > 2048:
        short_diag = sanitize_lean_diagnostic(diag)[:450]
        msgs = build_rstation_lean_messages(
            task["theorem_signature"],
            context=task["prelude_code"],
            tier=tier,
            prompt_style="rstation_p40_v2",
            include_cheatsheet=True,
            prior_attempt=failed[:650],
            diagnostic=short_diag,
        )
        msgs.append(
            {
                "role": "assistant",
                "content": build_rstation_assistant_target_v2(repaired, tier=tier, error_class=err_cls),
            }
        )
        tok_est = sum(estimate_tokens(m["content"]) for m in msgs)
        if tok_est > 2048:
            return None
        clean_diag = short_diag

    pair_sig = hashlib.sha256(f"{task['task_id']}|{failed}|{repaired}".encode("utf-8")).hexdigest()[:12]
    return {
        "id": f"s4k2_{tier.lower()}_{task['task_id']}_{pair_sig}",
        "task_id": task["task_id"],
        "dataset_split": "stage4_k2_repair",
        "tier": tier,
        "subfamily": task["subfamily"],
        "pattern": task["pattern"],
        "seed": int(task["seed"]),
        "split_role": task["split_role"],
        "source": v["model"],
        "teacher_model": v["model"],
        "stage": v["stage"],
        "error_class": err_cls,
        "graph_init_guard_passed": bool(guard.passed),
        "theorem_name": task["theorem_name"],
        "prelude_code": task["prelude_code"],
        "theorem_signature": task["theorem_signature"],
        "failed_attempt": failed,
        "lean_diagnostic": clean_diag,
        "repaired_proof": repaired,
        "verified_proof": repaired,
        "ast_hash": task["ast_hash"],
        "observed_axioms": v["observed_axioms"],
        "p385_zero_escape": True,
        "lean_version": lean_ver,
        "token_count_est": tok_est,
        "messages": msgs,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Stage-4 Nebius Teacher & Live Lean 4.36.0 K=2 Repair Pipeline.")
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
    parser.add_argument("--api-workers", type=int, default=12)
    parser.add_argument("--lean-workers", type=int, default=4)
    args = parser.parse_args()

    if args.lean_workers > 4:
        args.lean_workers = 4
    if args.budget_cap_usd > 3.90:
        raise ValueError("Budget guard must stay strictly below $4.00 cap")

    t0 = time.perf_counter()
    work = args.work_dir
    api_key = _load_api_key(args.key_file)
    ledger_path = work / "nebius_spend_ledger.jsonl"
    budget = BudgetGuard(hard_cap_usd=args.budget_cap_usd, ledger_path=ledger_path, initial_spend_usd=0.02)

    tasks_path = work / "stage4_train_tasks.jsonl"
    tasks = [json.loads(ln) for ln in tasks_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    print(f"Loaded {len(tasks)} sound Stage-4 tasks from {tasks_path.name}", flush=True)

    oracle = Lean4Oracle(default_timeout_sec=15.0)
    lean_ver = detect_lean_version(oracle.lean_bin)

    # Track best verified Gold proof per unique task_id AND all unique K=2 repair pairs
    gold_by_task: dict[str, dict[str, Any]] = {}
    k2_pairs: list[dict[str, Any]] = []
    seen_k2_keys: set[str] = set()

    def _ingest_results(results: list[dict[str, Any]], *, is_repair: bool) -> list[dict[str, Any]]:
        failures: list[dict[str, Any]] = []
        for v in results:
            tid = v["task"]["task_id"]
            if v["passed"]:
                if tid not in gold_by_task:
                    rec = _format_gold_record(v, lean_ver)
                    if rec is not None:
                        gold_by_task[tid] = rec
                if is_repair:
                    krec = _format_k2_record(v, lean_ver)
                    if krec is not None and krec["id"] not in seen_k2_keys:
                        seen_k2_keys.add(krec["id"])
                        k2_pairs.append(krec)
            else:
                if v["proof"].strip() and v["diagnostic"].strip():
                    failures.append(v)
        return failures

    # --- STAGE A: DeepSeek-V4.1-Flash Turn-1 Direct (bare/concise prompt on ~40% to elicit rich real Lean errors, full prompt on ~60%) ---
    jobs_a: list[dict[str, Any]] = []
    for idx, tk in enumerate(tasks):
        jobs_a.append({"job_key": f"A|{tk['task_id']}", "task": tk, "user_prompt": _build_t1_user(tk)})
    res_a = _run_stage(
        stage_name="A_deepseek_t1_direct",
        model_id=DEEPSEEK_MODEL,
        jobs=jobs_a,
        system_prompt=TEACHER_SYSTEM_DIRECT,
        max_tokens=768,
        temperature=0.0,
        turn=1,
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        cache_path=work / "_api_cache_A_deepseek_t1.jsonl",
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
    )
    fails_a = _ingest_results(res_a, is_repair=False)

    # --- STAGE B: DeepSeek-V4.1-Flash Turn-2 Structured Repair on ALL Stage-A Failures ---
    jobs_b = [
        {
            "job_key": f"B|{f['task']['task_id']}",
            "task": f["task"],
            "user_prompt": _build_t2_user(f["task"], f["proof"], f["diagnostic"]),
            "failed_attempt": f["proof"],
            "lean_diagnostic": f["diagnostic"],
        }
        for f in fails_a
    ]
    res_b = _run_stage(
        stage_name="B_deepseek_t2_repair",
        model_id=DEEPSEEK_MODEL,
        jobs=jobs_b,
        system_prompt=TEACHER_SYSTEM_REPAIR,
        max_tokens=1024,
        temperature=0.0,
        turn=2,
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        cache_path=work / "_api_cache_B_deepseek_t2.jsonl",
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
    )
    fails_b = _ingest_results(res_b, is_repair=True)

    # --- STAGE C: GLM-5.4 Turn-1 Direct on ALL Unsolved Tasks + Stratified QRat / T2 / Riccati-T3 Cohort ---
    unsolved_tasks = [tk for tk in tasks if tk["task_id"] not in gold_by_task]
    # Also select a stratified slice of solved QRat, nonlinear T2, and Riccati/Matrix/Hadamard/Lattice T3 tasks
    # with bare prompt so GLM-5.4 contributes multi-teacher diversity AND natural Turn-1 Lean 4.36.0 errors for K=2!
    extra_glm_cohort: list[dict[str, Any]] = []
    subf_cap = Counter()
    priority_subfs = {
        "t2_qrat_field_order": 55,
        "t2_quad_product": 35,
        "t2_order_ineq": 25,
        "t2_div_mod_euclid": 20,
        "t2_inductive_struct": 20,
        "t2_finsum_telescope": 25,
        "t3_riccati_recurrence": 40,
        "t3_linear_matrix": 30,
        "t3_orthogonal_hadamard": 25,
        "t3_lattice_invariants": 25,
        "t3_inductive_list_tree_fsm": 20,
        "t3_exact_algebraic": 20,
    }
    unsolved_ids = {tk["task_id"] for tk in unsolved_tasks}
    for tk in tasks:
        if tk["task_id"] in unsolved_ids:
            continue
        sf = tk["subfamily"]
        if subf_cap[sf] < priority_subfs.get(sf, 0):
            subf_cap[sf] += 1
            extra_glm_cohort.append(tk)

    # Stage C1: GLM-5.4 with full Pure-Init prompt on unsolved tasks
    jobs_c1 = [
        {"job_key": f"C1|{tk['task_id']}", "task": tk, "user_prompt": _build_t1_user(tk)}
        for tk in unsolved_tasks
    ]
    res_c1 = _run_stage(
        stage_name="C1_glm54_unsolved_t1",
        model_id=GLM_MODEL,
        jobs=jobs_c1,
        system_prompt=TEACHER_SYSTEM_DIRECT,
        max_tokens=1024,
        temperature=0.0,
        turn=1,
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        cache_path=work / "_api_cache_C1_glm54_t1.jsonl",
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
    )
    fails_c1 = _ingest_results(res_c1, is_repair=False)

    # Stage C2: DeepSeek-V4.1-Flash Bare-Prompt Turn-1 on extra_glm_cohort (very cheap ~$0.10!) to harvest
    # authentic Turn-1 Lean 4.36.0 compiler errors across QRat, all 6 T2 subfamilies, and Riccati/T3!
    jobs_c2 = [
        {"job_key": f"C2|{tk['task_id']}", "task": tk, "user_prompt": _build_t1_user(tk)}
        for tk in extra_glm_cohort
    ]
    res_c2 = _run_stage(
        stage_name="C2_deepseek_bare_k2seed",
        model_id=DEEPSEEK_MODEL,
        jobs=jobs_c2,
        system_prompt=TEACHER_SYSTEM_BARE_K2_SEED,
        max_tokens=512,
        temperature=0.4,
        turn=1,
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        cache_path=work / "_api_cache_C2_deepseek_bare.jsonl",
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
    )
    fails_c2 = _ingest_results(res_c2, is_repair=False)

    # --- STAGE D1: GLM-5.4 Turn-2 Repair on ALL remaining unsolved Stage-C1 failures ---
    jobs_d1 = [
        {
            "job_key": f"D1|{f['task']['task_id']}",
            "task": f["task"],
            "user_prompt": _build_t2_user(f["task"], f["proof"], f["diagnostic"]),
            "failed_attempt": f["proof"],
            "lean_diagnostic": f["diagnostic"],
        }
        for f in fails_c1
    ]
    res_d1 = _run_stage(
        stage_name="D1_glm54_t2_repair",
        model_id=GLM_MODEL,
        jobs=jobs_d1,
        system_prompt=TEACHER_SYSTEM_REPAIR,
        max_tokens=1024,
        temperature=0.0,
        turn=2,
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        cache_path=work / "_api_cache_D1_glm54_t2.jsonl",
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
    )
    _ingest_results(res_d1, is_repair=True)

    # --- STAGE D2: DeepSeek-V4.1-Flash Structured Turn-2 Repair on Stage-C2 authentic errors ---
    jobs_d2 = [
        {
            "job_key": f"D2|{f['task']['task_id']}",
            "task": f["task"],
            "user_prompt": _build_t2_user(f["task"], f["proof"], f["diagnostic"]),
            "failed_attempt": f["proof"],
            "lean_diagnostic": f["diagnostic"],
        }
        for f in fails_c2
    ]
    res_d2 = _run_stage(
        stage_name="D2_deepseek_k2_repair",
        model_id=DEEPSEEK_MODEL,
        jobs=jobs_d2,
        system_prompt=TEACHER_SYSTEM_REPAIR,
        max_tokens=1024,
        temperature=0.0,
        turn=2,
        api_key=api_key,
        budget=budget,
        oracle=oracle,
        cache_path=work / "_api_cache_D2_deepseek_k2.jsonl",
        api_workers=args.api_workers,
        lean_workers=args.lean_workers,
    )
    _ingest_results(res_d2, is_repair=True)

    # --- STAGE E: If K=2 repairs < 280 or any unsolved T2/T3 remain and budget allows, run targeted GLM-5.4 repair on Stage-B failures! ---
    still_unsolved = [f for f in fails_b if f["task"]["task_id"] not in gold_by_task]
    if still_unsolved and budget.spend_usd < budget.hard_cap_usd - 0.35:
        jobs_e = [
            {
                "job_key": f"E|{f['task']['task_id']}",
                "task": f["task"],
                "user_prompt": _build_t2_user(f["task"], f["proof"], f["diagnostic"]),
                "failed_attempt": f["proof"],
                "lean_diagnostic": f["diagnostic"],
            }
            for f in still_unsolved[:220]
        ]
        res_e = _run_stage(
            stage_name="E_glm54_cross_repair",
            model_id=GLM_MODEL,
            jobs=jobs_e,
            system_prompt=TEACHER_SYSTEM_REPAIR,
            max_tokens=1024,
            temperature=0.2,
            turn=2,
            api_key=api_key,
            budget=budget,
            oracle=oracle,
            cache_path=work / "_api_cache_E_glm54_cross.jsonl",
            api_workers=args.api_workers,
            lean_workers=args.lean_workers,
        )
        _ingest_results(res_e, is_repair=True)

    # --- Write verified Gold T2, Gold T3, and K=2 Repair JSONLs ---
    t2_gold = sorted([r for r in gold_by_task.values() if r["tier"] == "T2"], key=lambda r: r["id"])
    t3_gold = sorted([r for r in gold_by_task.values() if r["tier"] == "T3"], key=lambda r: r["id"])
    k2_sorted = sorted(k2_pairs, key=lambda r: r["id"])

    # Final contamination sanity check vs 120 unseen eval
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
            "initial_probe_allowance_usd": budget.initial_probe_usd,
            "total_usd": round(budget.spend_usd, 6),
            "by_model": budget.usage_by_model,
            "by_stage": budget.usage_by_stage,
        },
        "elapsed_sec": round(time.perf_counter() - t0, 2),
    }
    (work / "nebius_stage4_stats.json").write_text(
        json.dumps(stats, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    print("\n=== STAGE-4 NEBIUS PIPELINE SUMMARY ===", flush=True)
    print(json.dumps(stats, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
