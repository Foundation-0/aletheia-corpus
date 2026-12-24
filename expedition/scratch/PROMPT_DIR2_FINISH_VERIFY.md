# Task: Complete CPU Self-Test, `--smoke-e2e`, and `--dry-run-plan` Verification of `whitebox_specializer_transfer.py`

**STRICT `H4` COMPLIANCE:** Zero Claude. **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`) — do NOT touch the GPU!**

## Context
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/whitebox_specializer_transfer.py` (1,849 lines) already has the full GPU transfer path (`run_transfer`, `--smoke-e2e`, etc.) written, and just hit deadline before finishing its verification runs.

## Steps
1. Check AST for **0 bare `assert` statements** (fix if any exist).
2. Run `--self-test` under all **3× R4 flags** (`-I -B`, `-I -O -B`, `-I -B -W error`) using `CUDA_VISIBLE_DEVICES="" [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` and verify **byte-identical canonical SHA-256**.
3. Run `--smoke-e2e --out-dir [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/smoke_e2e_check` under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
   - If ANY bug, dtype error, gradient-checkpointing hook issue, tokenizer padding warning/error, or JSON serialization issue occurs, fix it cleanly in `whitebox_specializer_transfer.py` and re-run ALL checks (0 bare asserts + 3× R4 `--self-test` + `--smoke-e2e` + `--dry-run-plan`)!
   - Inspect `smoke_e2e_check/TRANSFER_VERDICT.json` and `smoke_e2e_check/FINDINGS_DIR2_TRANSFER.md` to confirm:
     * `0` base-weight drift across all arms & seeds
     * Exact parameter parity (`<= 0.5%`, ideally `0.000%`) across `Uniform_MS_LoRA`, `Inkling_Blueprint_WhiteBox`, `Inverted_Prior_Null`
     * Unfloored AND floored deltas present, paired stats computed cleanly, `FINDINGS_DIR2_TRANSFER.md` `<= 35L`
4. Run `--dry-run-plan` on real cached `Qwen2.5-0.5B` + GSM8K parquet and verify `0.000%` param parity & 0 group overlap.
5. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/TRANSFER_HARNESS_RECEIPT.md` (**STRICTLY `<= 30` lines**) with:
   - Updated script SHA-256, line count, `0` bare `assert`s
   - 3× R4 `--self-test` identical SHA-256
   - `--smoke-e2e` PASS receipt + `smoke_e2e_check/TRANSFER_VERDICT.json` SHA-256
   - `--dry-run-plan` exact `Qwen2.5-0.5B` param counts
   - Exact ready-to-execute GPU command (using `full_run/INKLING2_SPECIALIZATION_BLUEPRINT.json` and `--out-dir full_run_dir2`).
