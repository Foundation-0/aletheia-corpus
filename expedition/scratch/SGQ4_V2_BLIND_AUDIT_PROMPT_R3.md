# Blinded Pre-Spend Technical & Scientific Audit Request — Round 3 Final Clearance (`EXP-SGQ4-V2`)

You are performing a focused, independent, read-only Round-3 final pre-spend clearance check on a complete, self-contained 25-file snapshot with `SHA256SUMS`.
Do NOT modify any files. Inspect the exact targeted files/lines below and verify all closures cleanly and concisely.

## Targeted Round-3 Closures To Verify (Fail-Closed)
1. **Fail-Closed Missing Spend Ledger (`ERR_V2_LEDGER_MISSING`):**
   - Inspect `enforce_v2_cumulative_spend_guard` in `modal_sgq4_v2_base_rlvr.py`: confirm it calls `require_ok(ledger_path.is_file(), "ERR_V2_LEDGER_MISSING", ...)` before reading the ledger (no longer fail-open on missing ledger), and confirm `test_sgq4_v2_base_rlvr.py` exercises `ERR_V2_LEDGER_MISSING`.
2. **Identity Alignment Assertions (`record_id` + `theorem_name`) & Timeout Lower Bound:**
   - Inspect `_extract_aligned_baseline_vectors` and `execute_v2_rlvr_remote_h200` in `modal_sgq4_v2_base_rlvr.py`: confirm `ERR_V2_BASE_REPAIR_ALIGN_NAME`, `ERR_V2_A4_PASS8_ALIGN_ID`, and `ERR_V2_A4_REPAIR_ALIGN_NAME` check exact per-element identity alignment (not purely positional) on both baseline arms and candidate `A4`.
   - Inspect `validate_v2_budget_and_timeout` in `modal_sgq4_v2_base_rlvr.py`: confirm `1800 <= timeout_seconds <= 7800` so `train_loop_deadline < eval_deadline` always holds.
3. **Final Verification of Remaining R2 Checklist Items:**
   - Confirm `wait_for_gpu_vram_teardown(require_nvml=True)` is enforced fail-closed at ALL THREE GPU phase boundaries (Step A rollout, Step B train, Step C eval) in `modal_sgq4_v2_base_rlvr.py`.
   - Confirm `strip_lean_comments` handles Lean char literals (`'...'`) and `norm_ast_lean_proof` applies fallback header strip on `SGQ4Error` and preserves inline `;` / `<;>` in `sgq4_v2_base_rlvr.py`.
   - Confirm compact JSON (`separators=(",", ":")`) is used for `rollout_out_{k}.json` and `active_groups_{k}.json` IPC payloads in `modal_sgq4_v2_base_rlvr.py`.
   - Confirm `SHA256SUMS` covers all 25 snapshot files consistently with `PREREG_SGQ4_V2_BASE_RLVR.json`, `artifacts/v2_dry_run_plan.json`, and `artifacts/v2_test_report.json`.

## Required Output Format
Provide:
- Concise findings list (`P0`, `P1`, `P2`, `P3`) with `file:line` citations.
- Exact summary counts line: `P0: <n> | P1: <n> | P2: <n> | P3: <n>`.
- Final explicit verdict line: EITHER `VERDICT: CLEAR_FOR_LIVE_SPEND` (ONLY if `P0 == 0` AND `P1 == 0`) OR `VERDICT: HOLD`.
