# Independent Pre-GPU Final Confirmation (Round 6, Read-Only)

All core mathematical, causality, certified pruning, decode, sync, and exact-work components (`R2-1..7`, `R2-9`, `R3-1`, `B4..7`, `B9`, `B11`) were certified RESOLVED in Rounds 1–5.
This Round 6 confirmation checks ONLY the 4 remaining Round 5 wrapper items (`R2-8a`, `R2-8b`, `R2-10`, `R2-11`) listed in `PRIOR_R5_REVIEW.md`, plus zero regressions (`SHA256SUMS 5/5`, `3×` R4 CPU selftest reproducibility, `0` bare asserts).

Do NOT modify any files (the directory is read-only) and do NOT run GPU workloads (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).

## Round 6 Verification Checklist
1. **`R2-8a`:** Exact `seen_examples == max(eq_work_examples_actual, eq_time_examples_actual)` and exact stopping duration (`train_only_s == eq_time_train_s` when equal-time is final, `>` when equal-work is final).
2. **`R2-8b`:** Cluster pruning counts reconstructed from masks/cardinalities, verified against producer telemetry, cluster ceiling enforced, and zero-pruning/zero-delta enforced on `exact_eager` records.
3. **`R2-10`:** Monitor `stop()` checks `thr.is_alive()` after bounded join and fails closed (`shutdown_timed_out` + permanent `NaN` poison) if worker remains active.
4. **`R2-11`:** Finalizer preserves (`prior_kill_gates`) and validates existing per-seed `kill_gates` against recomputed `kg_pre_exit`, rejecting any recorded per-seed FAIL or discrepancy (`rc != 0`).
5. **Zero Regressions:** Verify `SHA256SUMS` (`5/5`), reproduce `3×` R4 CPU selftest byte-identically, and confirm zero bare `assert`s.

## Scope Rule
Distinguish genuine defects that can corrupt a real RTX 3080 (`sm_86`) execution (blocking) from theoretical post-hoc disk-tampering hypotheses outside real runner execution (non-blocking notes). Return `VERDICT: PASS` if all 4 items (`R2-8a`, `R2-8b`, `R2-10`, `R2-11`) are cleanly resolved and zero real runtime defects remain.

## Required Output Format
Line 1: `VERDICT: PASS` OR `VERDICT: FAIL`
1. **R5 Disposition Table (`R2-8a`, `R2-8b`, `R2-10`, `R2-11`):** 1 line each (`RESOLVED` or `STILL OPEN`).
2. **Blocking Defects:** `None` if `PASS`, else exact `file:line` and minimal fix.
3. **Non-Blocking Notes:** Concise observations (if any).
