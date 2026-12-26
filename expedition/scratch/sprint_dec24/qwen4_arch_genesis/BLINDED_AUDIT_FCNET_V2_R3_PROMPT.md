# Independent Pre-GPU Technical Re-Verification (Round 3 Final Gate, Read-Only)

You are conducting a strict, independent, read-only Round 3 mathematical and code-correctness verification of the revised neural sequence architecture and GPU benchmark harness in the current directory:
- `FC_NET_V2_DESIGN_AND_PREREG.md`
- `architecture_v2.py`
- `train_and_falsify_stage2.py`
- `run_stage2_gpu.sh`
- `cpu_selftest_receipt.json`
- `SHA256SUMS`
- `PRIOR_R2_REVIEW.md` (the Round 2 technical review listing 11 remaining blocking defects `R2-1..R2-11` after `B4/B5/B6/B7/B9/B11` were resolved)

Do NOT modify any files (the directory is read-only) and do NOT run GPU workloads. You may inspect all files and run pure-CPU verification checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).

## Round 3 Verification Scope
1. **Verify every single Round 2 defect (`R2-1..R2-11`) is genuinely resolved** with independent CPU checks (do not trust summaries):
   - `R2-1`: Stored-center subnormal-safe ball enclosure
   - `R2-2`: `N`-scaled FP64 accumulation error allowance
   - `R2-3`: Log-domain upward dropped-mass bound immune to subnormal underflow
   - `R2-4`: Independent local verifier checks `ub`, `m_lb <= max(top, kept)`, and `log_drop`
   - `R2-5`: Qwen indexer auxiliary loss strictly causal (`0.0` complete-loss prefix gradient leak)
   - `R2-6`: All timed decode outputs verified (not discarded)
   - `R2-7`: Zero asymmetric host synchronization across all 6 decode paths (`TorchDispatchMode` / code inspection)
   - `R2-8`: Fail-closed `KG-V2-1..4` rejects incomplete and contradictory records
   - `R2-9`: `equal_work` fully decoupled from the `equal_time` wall-clock cap
   - `R2-10`: Physical GPU VRAM `<= 6144 MiB` enforcement
   - `R2-11`: `RUN_ID`-scoped post-exit finalizer refuses to certify incomplete or failed runs
2. **Confirm zero regressions** on previously resolved items (`B4/B5/B6/B7/B9/B11`), `SHA256SUMS` (`5/5`), `3×` R4 CPU selftest reproducibility, and zero bare `assert`s.
3. **Check for any remaining blocking defects** that would invalidate the GPU falsification experiment on RTX 3080 (`sm_86`, 8 GiB VRAM).

## Required Output Format
Begin your final response with a single clear line:
`VERDICT: PASS` (ONLY if ALL `R2-1..R2-11` are cleanly resolved AND ZERO blocking defects remain) OR `VERDICT: FAIL` (if ANY blocking defect remains or was newly introduced).

Then provide:
1. **R2 Disposition Table (`R2-1..R2-11`):** 1 line each (`RESOLVED` or `STILL OPEN` with exact verification note).
2. **Remaining / Newly Introduced Blocking Defects:** Exact `file:line`, concrete counterexample/failure mode, and minimal fix. (Write `None` if `PASS`.)
3. **Non-Blocking Notes:** Concise observations (if any).
4. **Summary Checklist:** 1-line PASS/FAIL for each of the 5 verification dimensions.
