# Independent Pre-GPU Technical Re-Verification (Round 5 Final Gate, Read-Only)

You are conducting a strict, independent, read-only Round 5 mathematical and code-correctness verification of the revised neural sequence architecture and GPU benchmark harness in the current directory:
- `FC_NET_V2_DESIGN_AND_PREREG.md`
- `architecture_v2.py`
- `train_and_falsify_stage2.py`
- `run_stage2_gpu.sh`
- `cpu_selftest_receipt.json`
- `SHA256SUMS`
- `PRIOR_R4_REVIEW.md` (the Round 4 technical review confirming `R2-1/2/3/5/6/7/9` & `B4/5/6/7/9/11` resolved and listing the final 5 items `R2-4`, `R3-1`, `R2-8`, `R2-10`, `R2-11`)

Do NOT modify any files (the directory is read-only) and do NOT run GPU workloads. You may inspect all files and run pure-CPU verification checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).

## Round 5 Verification Scope
1. **Independently verify all 5 final Round 4 items (`R2-4`, `R3-1`, `R2-8`, `R2-10`, `R2-11`) are cleanly resolved** (do not trust summaries):
   - `R2-4`: Cloned null `k/v`, independent verifier `head_idx` and Check-4 `_indep_*` helpers reject all R4 shared-helper corruption counterexamples.
   - `R3-1`: Explicit per-query mask validity, exact shapes, and NaN-initialized per-query pruned counts reject missing/empty masks on both sides.
   - `R2-8`: Fail-closed `KG-V2-1..4` rejects every contradictory training, graph, pruning, and monitoring record listed in `PRIOR_R4_REVIEW.md`.
   - `R2-10`: Idempotent `finally: stop()` preserves final boundary samples (e.g. `[1,1,7000]`, `[1,1,NaN]`) plus initial NVML probe without discarding boundary peaks.
   - `R2-11`: Transactional in-process + `fcntl.flock` + `fsync` one-shot finalizer rejects concurrent double-finalization and contradictory pending records.
2. **Confirm zero regressions** on previously resolved items (`R2-1/2/3/5/6/7/9`, `B4/5/6/7/9/11`), `SHA256SUMS` (`5/5`), `3×` R4 CPU selftest reproducibility, and zero bare `assert`s.
3. **Scientific Scope Distinction:** Distinguish genuine runtime/scientific validity defects (blocking) from non-blocking hypothetical observations or theoretical hardening ideas. Authorize the RTX 3080 (`sm_86`) Stage-2 GPU run (`VERDICT: PASS`) if all 5 items are resolved and no real blocking defect remains.

## Required Output Format
Begin your final response with a single clear line:
`VERDICT: PASS` (if ALL 5 items are cleanly resolved AND ZERO blocking defects remain) OR `VERDICT: FAIL` (if ANY real blocking defect remains).

Then provide:
1. **R4 Disposition Table (`R2-4`, `R3-1`, `R2-8`, `R2-10`, `R2-11`):** 1 line each (`RESOLVED` or `STILL OPEN` with exact verification note).
2. **Remaining / Newly Introduced Blocking Defects:** Exact `file:line`, counterexample/failure mode, and minimal fix. (Write `None` if `PASS`.)
3. **Non-Blocking Notes:** Concise observations (if any).
4. **Summary Checklist:** 1-line PASS/FAIL for each of the 5 verification dimensions.
