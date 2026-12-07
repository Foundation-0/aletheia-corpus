Work strictly as ONE agent; NEVER invoke workflow/subagent tools.

# Task: Blinded R2 Re-Audit of M1-v2 (`aletheia-homing-cx`) — Verify All R1 P0/P1/P2 Fixes + C11 Kernel

Read the updated files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/`:
1. `STAGE_M1_REPORT.md`
2. `STAGE_M1_VERDICT.json`
3. `train_homing_cx.py`
4. `homing_infer.py`
5. `homing_cx_kernel.c`
6. `test_homing_cx.py`

## R2 Re-Audit Checklist
1. Confirm R1 P0 (`raw X_test` fed to standardized `B2_gru`/`CX_homing`) is 100% fixed across all horizons (`t=4/8/12/20`) and `STALL_TIMEOUT` slice, and verify `STAGE_M1_REPORT.md` matches `STAGE_M1_VERDICT.json` with zero cherry-picking (promoted winner = genuine `val` winner `B2_gru`, `STALL_TIMEOUT` weakness disclosed honestly).
2. Confirm R1 P1 (shuffled-label null uses same promoted architecture fit strictly on train, never test-fit) and R1 P2 (`test_13` tautology fixed, strict chronological `<` boundary) are 100% resolved.
3. Audit `homing_cx_kernel.c` + `homing_infer.py` (`ctypes` SHA-256 + `O_NOFOLLOW` load, zero UB/OOB, exact parity vs pure-Python fallback `2.22e-16` & FP32 `<= 0.015`, `python3 -I -S -B` zero-third-party-dep purity, zero ELF/weights inside track dir).
4. Confirm `test_homing_cx.py` independently re-derives verdict metrics from aligned predictions and has zero bare `assert`s or raw `/home/` paths.

## Required Output (<= 12 terse lines)
- `R2_AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Status of each R1 fix (`P0_raw_X`, `P1_null`, `P2_tautology`, `C11_safety`, `parity`, `KG-1..KG-3`)
- Remaining defects (P0/P1/P2 + file:line) or `DEFECTS: NONE`.
