# Blinded Pre-Spend Technical & Scientific Audit Request — Round 3 Final Clearance (`EXP-SGQ4-V1B` / `PREREG-AMEND-003`)

You are performing a focused, independent, adversarial, read-only Round-3 pre-spend clearance audit on a COMPLETE, self-contained snapshot with an up-to-date `SHA256SUMS` manifest.
Do NOT modify any files. Inspect the files directly in the current working directory.

## Round-3 Closures To Verify (Fail-Closed)
1. **Hard All-In Settled `<= $8.00` Budget & Timeout Bound:**
   - Verify `H200_ALL_IN_SETTLED_RATE_USD_PER_HR = 6.90` (above Stage-1's observed `$6.7526/hr` all-in settled rate incl. 16 vCPU + 128 GiB RAM) and `timeout_seconds = 4080` (`68 min`), giving `worst_case_all_in_settled_usd = $7.82 <= $8.00` (impossible to breach `$8.00` in settled Modal dollars!).
   - Verify `ERR_STAGE1B_SETTLED_TIMEOUT_CAP` is enforced in BOTH `run_dry_run_plan` and `execute_live_modal_stage`, and `steps = 120`, `val_eval_every = 30`, `max_train_wall_s = 2600` (`43 min`), leaving `>= 23 min` (`1380s`) for `21s` merge + `~780s` eval.
2. **Protocol-Completion & Soundness Binding (`KG-1B-1` & `KG-SGQ4-3`):**
   - Verify `evaluate_kg_sgq4_3_lift` and `verify_stage1_lift_receipt` bind `steps_planned`, `steps_completed`, `stopped_on_wall_budget`, `stopped_on_oom`, `protocol_complete` (failing closed with `ERR_STAGE1_PROTOCOL_INCOMPLETE` on truncated/OOM runs), AND `evaluate_stage1b_kill_gates` enforces `protocol_complete` inside `KG-1B-1`.
   - Verify `accepted_axiom_violations` (soundness gate, `== 0`) is cleanly split from `rejected_disallowed_axiom_attempts` (fail-closed blocked attempts, reported separately) on `stage1b_lift_receipt` and `KG-1B-1`.
   - Verify `PREREG_AMENDMENT_003_STAGE1B_SOP25.json` explicitly includes machine-readable `"supersedes_parent_kg_sgq4_3_for_stage2_grpo": false` and `"kl_to_base_max": 10.0`.
3. **Two-Layer Defense-in-Depth Worker & Volume Protection:**
   - Verify `_stage1_train_subprocess_worker` independently pins `active_kl_mode == "forward_kl"`, `stage1b_*` filenames, AND re-hashes `/root/sgq4/PREREG_AMENDMENT_003_STAGE1B_SOP25.json` against `expected_amendment_003_sha256`.
   - Verify `execute_stage1_remote_h200` guards sealed `/checkpoints/stage1_lift_receipt.json` even on resumed `stage1_a3` runs (`ERR_STAGE1_SEALED_OVERWRITE`).
   - Verify `verify_h4_clearance_receipt` accepts `study_id in ("EXP-SGQ4-V1", "EXP-SGQ4-V1B")` when `expected_amendment_003_sha256` is bound and enforces `ERR_H4_AMEND3_SHA_MISMATCH`.
4. **Fresh `SHA256SUMS` & Complete Verification Suite:**
   - Verify `SHA256SUMS` covers all study files including `PREREG_AMENDMENT_003`, `test_sgq4_stage1b_sop25.py`, `artifacts/stage1b_test_report.json`, and `artifacts/stage1b_dry_run_plan.json`, and verify `test_sgq4_stage1b_sop25.py` exercises all new fail-closed guards and shrunk invariances.

## Required Output Format
Provide:
- Severity-graded findings list (`P0`, `P1`, `P2`, `P3`) with exact `file:line` citations.
- Exact summary counts: `P0: <n> | P1: <n> | P2: <n> | P3: <n>`.
- Final explicit verdict line: EITHER `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if `P0 == 0` AND `P1 == 0`) OR `VERDICT: HOLD`.
