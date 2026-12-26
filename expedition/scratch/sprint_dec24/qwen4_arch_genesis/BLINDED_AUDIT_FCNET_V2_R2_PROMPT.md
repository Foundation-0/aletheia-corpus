# Independent Pre-GPU Technical Re-Verification (Round 2, Read-Only)

You are conducting a strict, independent, read-only Round 2 mathematical and code-correctness verification of the revised neural sequence architecture and GPU benchmark harness in the current directory:
- `FC_NET_V2_DESIGN_AND_PREREG.md`
- `architecture_v2.py`
- `train_and_falsify_stage2.py`
- `run_stage2_gpu.sh`
- `cpu_selftest_receipt.json`
- `SHA256SUMS`
- `PRIOR_R1_REVIEW.md` (the Round 1 technical review listing 13 blocking defects `B1–B13` and non-blocking notes)

Do NOT modify any files (the directory is read-only) and do NOT run GPU workloads. You may inspect all files and run pure-CPU verification checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).

## Round 2 Verification Scope
1. **Verify every single Round 1 blocker (`B1–B13`) is genuinely fixed** — do not trust summaries; independently test the exact Round 1 counterexamples (FP64 `1e-200`, `v_max=0`, `±1e200`, BF16 `2^65` lower bound, live decode + compiler query certification, full causal pruning denominator including live tokens, `128/128` graph step validation, causal Qwen MoE aux loss, full archive rebuild reset, fail-closed `KG-V2-1..4` mutation checks, triangular solve exec MACs, partial-batch equal-work budget tolerance, full model+optimizer+RNG+grad equal-time rollback, identical decode timing protocol, and `6144 MiB` + post-exit VRAM enforcement).
2. **Search aggressively for ANY newly introduced regressions or remaining mathematical/engineering defects** across all 5 dimensions (causal integrity, certified pruning bounds, CUDA-Graph static decode soundness/fairness, equal-work/equal-time/kill-gate accounting, and host safety/determinism/`3×` R4 parity).
3. Verify `SHA256SUMS` matches all 5 preregistered files and `3×` R4 CPU selftest reproduces `cpu_selftest_receipt.json` with zero bare `assert`s.

## Required Output Format
Begin your final response with a single clear line:
`VERDICT: PASS` (ONLY if ALL `B1–B13` are cleanly resolved AND ZERO new blocking defects exist) OR `VERDICT: FAIL` (if ANY blocking defect remains or was newly introduced).

Then provide:
1. **R1 Disposition Table (`B1–B13`):** 1 line each (`RESOLVED` or `STILL OPEN` with exact verification note).
2. **Remaining / Newly Introduced Blocking Defects:** Exact `file:line`, counterexample/failure mode, and minimal fix. (Write `None` if `PASS`.)
3. **Non-Blocking Notes:** Concise observations (if any).
4. **Summary Checklist:** 1-line PASS/FAIL for each of the 5 verification dimensions.
