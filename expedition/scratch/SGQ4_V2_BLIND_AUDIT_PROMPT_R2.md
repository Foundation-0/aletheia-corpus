# Blinded Pre-Spend Technical & Scientific Audit Request — Round 2 Final Clearance (`EXP-SGQ4-V2`)

You are performing a focused, independent, adversarial, read-only Round-2 pre-spend clearance audit on a **COMPLETE, SELF-CONTAINED** snapshot (including `sgq4_dataset.py`, full `data/`, `artifacts/stage0_verified_pass8_rollouts.json`, all 3 sealed `stage*_live_h200_result.json` baselines, `artifacts/modal_spend_ledger.json`, `artifacts/v2_test_report.json`, `artifacts/v2_dry_run_plan.json`, and full `SHA256SUMS`).
Do NOT modify any files. Inspect the files directly in the current working directory.

## Round-2 Closures To Verify (Fail-Closed)
1. **P1-1 — Measured `pi_{theta_0} == pi_0` Bit-Exactness & Real Non-`nn.Linear` TopKRouter Coverage:**
   - Verify `_V2MoELoRAGate.forward` (`sgq4_v2_base_rlvr.py`) delegates base logits directly to `self.base(hidden_states)`, preserves exact `top_k = base_indices.shape[-1]` and two-level `getattr(self.base, "norm_topk_prob", getattr(getattr(self.base, "config", None), "norm_topk_prob", False))`, and adds `lora_logits` in `base_logits.dtype`.
   - Verify `run_v2_dr_grpo_macro_iter_torch` ALWAYS computes `old_logps` via the real LoRA-enabled forward path (never cloning `ref_logps`), measures `old_ref_max_diff`, and fails closed (`ERR_V2_ZERO_INIT_MISMATCH`) if `old_ref_max_diff > 1e-5` at iter 0.
   - Verify `test_sgq4_v2_base_rlvr.py` tests a real non-`nn.Linear` `_MockTopKRouter` (`norm_topk_prob=True` direct attr, no `.config`), certifying `topk_router_zero_init_diff == 0.0` and non-zero `mlp.gate.lora_b` gradient update (`artifacts/v2_test_report.json`).
2. **P1-2 — Cryptographic Binding of Sealed A0/A2/A3B Comparators & `SEALED_BASELINES_N200`:**
   - Verify `PREREG_SGQ4_V2_BASE_RLVR.json` pins exact SHA-256s for `stage0_live_h200_result.json`, `stage1_live_h200_result.json`, and `stage1b_live_h200_result.json`.
   - Verify `_extract_aligned_baseline_vectors` checks all 3 file SHAs (`ERR_V2_BASELINE_SHA_MISMATCH`), asserts exact `SEALED_BASELINES_N200` counts (`A0: 60/64/92/116/121/tail=20`, `A2: 78/76/101/110/114`, `A3B: 78/80/94/106/110`), cross-checks against `stage0_verified_pass8_rollouts.json`, and folds all 3 SHAs into `compute_v2_config_fingerprint`, `v2_dry_run_plan.json`, and `verify_v2_h4_clearance_receipt`.
3. **P1-3 — Ledger-Aware Cumulative Pre-Spend Gate (`<= $15.00` V2 Cap & `<= $107.00` Global Ladder Cap):**
   - Verify `enforce_v2_cumulative_spend_guard` reads `artifacts/modal_spend_ledger.json` BEFORE any live Modal call (and inside `build_v2_dry_run_plan`) and fails closed (`ERR_V2_CUMULATIVE_CAP` / `ERR_V2_GLOBAL_LADDER_CAP`) if `prior + worst_case_all_in` breaches `$15.00` or `$107.00`.
4. **P1-4 — Wall-Clock Margin, Rollout Verification Deadline & Eval Reserve Protection:**
   - Verify `V2_MIN_ITER_MARGIN_SECONDS = 720.0` with adaptive `max(720.0, 1.15 * last_iter_wall_s)` gate, `deadline_monotonic=train_loop_deadline` passed into `_verify_candidates_batch_with_deadline` during rollout verification (aborting cleanly before touching the `1,260s` eval reserve), and explicit `FAIL_CLOSED_EVAL_TRUNCATED` kill-gate receipt if eval ever truncates.
5. **Complete H4 File Binding & P2/P3 Hardening Closures:**
   - Verify `verify_v2_h4_clearance_receipt` unconditionally requires & hashes ALL 8 runtime modules (`V2_H4_BOUND_CODE_FILES` including `sgq4_lean_verifier.py`, `sgq4_dataset.py`, `sgq4_stage1.py`, `modal_sgq4_stage01.py`, `reverify_v2_local.py`) plus all 3 sealed baseline artifacts.
   - Verify: all 5 `DEDUP_KEYS` required non-empty on every record (`ERR_V2_DEDUP_KEY_MISSING`), fail-closed `wait_for_gpu_vram_teardown(require_nvml=True)` across Step A/B/C, strict `pwr_fail == 0` (`pwr_valid_ratio == 1.0`) NVML across `rollout` (GPU-only) / `train` / `eval`, clean OOM step restart (`opt.zero_grad` + `pos=0`), dual KL stop guard (`kl_old` & `kl_base`), non-vacuous `tail_total == 20` & `multi_solved_ge2_count >= 1`, char literals + fallback header strip + inline `;` preservation in `norm_ast_lean_proof`, compact IPC JSON, `payload_sha256` check in `reverify_v2_local.py`, and complete self-contained `SHA256SUMS`.

## Required Output Format
Provide:
- Severity-graded findings list (`P0`, `P1`, `P2`, `P3`) with exact `file:line` citations.
- Exact summary counts line: `P0: <n> | P1: <n> | P2: <n> | P3: <n>`.
- Final explicit verdict line: EITHER `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if `P0 == 0` AND `P1 == 0`) OR `VERDICT: HOLD`.
