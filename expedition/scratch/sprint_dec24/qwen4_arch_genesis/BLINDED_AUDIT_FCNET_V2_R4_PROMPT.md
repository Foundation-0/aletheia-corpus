# Independent Pre-GPU Technical Re-Verification (Round 4 Final Gate, Read-Only)

You are conducting a strict, independent, read-only Round 4 mathematical and code-correctness verification of the revised neural sequence architecture and GPU benchmark harness in the current directory:
- `FC_NET_V2_DESIGN_AND_PREREG.md`
- `architecture_v2.py`
- `train_and_falsify_stage2.py`
- `run_stage2_gpu.sh`
- `cpu_selftest_receipt.json`
- `SHA256SUMS`
- `PRIOR_R3_REVIEW.md` (the Round 3 technical review confirming `R2-1/2/3/5/6/9` resolved and listing the 6 remaining defects `R2-4`, `R3-1`, `R2-7`, `R2-8`, `R2-10`, `R2-11`)

Do NOT modify any files (the directory is read-only) and do NOT run GPU workloads. You may inspect all files and run pure-CPU verification checks (`PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`).

## Round 4 Verification Scope
1. **Independently verify all 6 remaining Round 3 defects (`R2-4`, `R3-1`, `R2-7`, `R2-8`, `R2-10`, `R2-11`) are cleanly resolved** (do not trust summaries):
   - `R2-4`: Cloned archive storage + standalone independent certificate verifier rejects nonfinite dot bounds, tampered cardinalities, and tampered producer helper outputs.
   - `R3-1`: Timed sparse decode binds directly to exact per-query certified pruning masks and raw pruned counts.
   - `R2-7`: Zero scalar extractions, zero `nonzero`, and zero `lift_fresh` hidden host syncs across all 6 decode paths.
   - `R2-8`: Fail-closed `KG-V2-1..4` rejects incomplete and contradictory records across all 5 evals, `eqT` FLOPs, exact `<=140s`, raw pruned token cap, all 4 graphs, and raw-median speed.
   - `R2-10`: Separate `<=5632 MiB` allocator cap vs `<=6144 MiB` physical cap, NaN-propagating `_safe_vram_max`, and `50 Hz` NVML/CUDA monitor (with honest sampled scope).
   - `R2-11`: Immutable seeds `(370, 371)`, required `run_id`, one-shot no-promotion finalizer, and bounded `timeout -k 5` exit trap.
2. **Confirm zero regressions** on previously resolved core items (`R2-1/2/3/5/6/9`, `B4/5/6/7/9/11`), `SHA256SUMS` (`5/5`), `3×` R4 CPU selftest reproducibility, and zero bare `assert`s.
3. **Authorize or block the RTX 3080 (`sm_86`) Stage-2 GPU run.**

## Required Output Format
Begin your final response with a single clear line:
`VERDICT: PASS` (ONLY if ALL 6 items are cleanly resolved AND ZERO blocking defects remain) OR `VERDICT: FAIL` (if ANY blocking defect remains or was newly introduced).

Then provide:
1. **R3 Disposition Table (`R2-4`, `R3-1`, `R2-7`, `R2-8`, `R2-10`, `R2-11`):** 1 line each (`RESOLVED` or `STILL OPEN` with exact verification note).
2. **Remaining / Newly Introduced Blocking Defects:** Exact `file:line`, counterexample/failure mode, and minimal fix. (Write `None` if `PASS`.)
3. **Non-Blocking Notes:** Concise observations (if any).
4. **Summary Checklist:** 1-line PASS/FAIL for each of the 5 verification dimensions.
