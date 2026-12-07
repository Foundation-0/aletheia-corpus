# Read-Only Pre-Spend R3B Diff Sanity Audit (`EXP-SGQ4-V1`)

You are performing a fast, strictly **READ-ONLY** pre-spend R3B verification audit on the isolated snapshot of `studies/siligoedel-qwen4/` in your current working directory.

## Strict Constraints
- **READ-ONLY:** Do NOT modify, create, or delete any files.
- **ZERO SPEND:** Do NOT run `modal`, network, cloud, or GPU commands.
- Keep your inspection fast, focused, and exact (use file reads / grep on the changed functions below).

## Scope: Verify R3 Blocker (`P1` Timeout Blowout) + R3 Live-Spend Fixes Are Cleanly Closed AND R2 Closures (`P0-1/2`, `P1-1..5`) Remain Intact

1. **`R3-P1` (Stage-0 Batched vLLM Throughput + Parallel Lean + Wall-Clock Deadline Guard):**
   - Inspect `_select_stratified_records`, `_extract_candidate_proof`, `_format_qwen4_chat_prompt_ids`, `_verify_candidates_batch`, `run_stage0_baseline_eval_loop`, `run_pass_at_k_eval_loop`, and `_remote_sgq4_h200_entrypoint` in `modal_sgq4_stage01.py`.
   - Verify:
     - `vllm` Stage-0 path runs batched `llm.generate` (`STAGE0_VLLM_BATCH_SIZE=256`, `enable_prefix_caching=True`, `tensor_parallel_size=1`, native Qwen4 chat template with `reasoning_effort="off"`, deterministic per-request `seed`), parallel `ThreadPoolExecutor` (`STAGE0_REMOTE_VERIFY_WORKERS=8`, `lean_threads=1` inside 16-CPU container) verification via unchanged `sgq4_lean_verifier.verify_proof(..., use_leanchecker_fresh=True)`, and explicit wall-clock `deadline_monotonic` (`timeout_seconds - 240s`) preventing Modal timeout kills with 0 artifacts.
     - `test_pass8` & `stage_repair` lengths stay aligned (`aligned_test_records`) so `build_stage0_rollout_receipt` cannot fail on partial deadline truncation.
     - Stage-0 self-validates the rollout receipt via `validate_stage0_rollout_receipt_doc` and records `stage0_rollout_receipt_validated` / `stage0_rollout_receipt_validation_error`, commits `/checkpoints`, AND `execute_live_modal_stage` persists `artifacts/stage0_verified_pass8_rollouts.json` + `artifacts/stage0_live_h200_result.json` locally.

2. **R3 Live-Spend Image, ABI, & Modal 1.7.0 Fixes (`build_modal_h200_app_spec`, `parse_modal_app_list_json`, `query_modal_zero_deployments`, `transformers` `dtype=`):**
   - Verify `leanchecker --version` (which segfaults `RC=139` on Lean 4.36.0) is removed and replaced with `lean --version && test -x /usr/local/bin/leanchecker && command -v prlimit` + `util-linux` installed.
   - Verify `vllm` image uses `modal.Image.from_registry("vllm/vllm-openai:qwen4").entrypoint([])` with ZERO `add_python="3.11"` and ZERO pip overwrite of `torch`/`transformers` (only `--no-deps nvidia-ml-py` if `pynvml` absent).
   - Verify `transformers` image uses `python_version="3.12"` and `dtype=` (with `torch_dtype=` fallback only on `TypeError`).
   - Verify `@app.function` uses `cpu=16`, `memory=131072` (`128 GiB`), `serialized=False` (resolving module-level `_remote_sgq4_h200_entrypoint` via `importlib.import_module("modal_sgq4_stage01")` when `__name__ == "__main__"` so Python 3.12 client -> Python 3.14 `vllm:qwen4` container has zero cloudpickle version crash).
   - Verify `parse_modal_app_list_json` & `query_modal_zero_deployments` accept Modal 1.7.0 lowercase `"state"` as well as `"State"` (still failing closed if missing/empty or non-stopped active app).

3. **Regression & R2 Parity Check:**
   - Verify `R5_28_LIVE_STAGE0_BATCHED_VLLM_AND_MODAL17_GUARDS` in `test_sgq4_stage0.py` exercises all fixes above (`28/28` R5 controls), `pass_at_1` in `run_pass_at_k_eval_loop` checks `leanchecker_fresh_ok`, and R2 closures (`P0-1/2`, `P1-1..5`) + untouched prereg/verifier/common/dataset/data digests remain intact.

## Output Format (Concise, <= 55 lines)
Provide:
1. Per-item closure table for `R3-P1` (batched Stage-0 + deadline + self-validation), `R3-Image-ABI` (`leanchecker`, `vllm:qwen4`, `serialized=False`, `128 GiB`/`16 CPU`, `dtype=`), `R3-Modal17` (lowercase `state`), and `R2 P0-1/2 + P1-1..5` (`CLOSED`/`INTACT`/`OPEN`) with exact `file:line` evidence.
2. Any remaining `P0`/`P1`/`P2`/`P3` blockers for live Modal H200 Stage-0 (`--stage stage0_baseline --model-id Qwen/Qwen4-35B-A3B --precision bf16_full_h200 --inference-backend vllm --hard-budget-usd 4.0 --timeout-seconds 2700`). Do NOT invent stylistic nits as `P0`/`P1`.
3. Final single verdict line:
   - `VERDICT: CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: <n> | P3: <n>)` if and only if 0 real P0/P1 blockers remain, OR
   - `VERDICT: HOLD (P0: <n> | P1: <n> | P2: <n> | P3: <n>)` if any real P0 or P1 blocker remains.
