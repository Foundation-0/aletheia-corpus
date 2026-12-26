# Step-0B Real Silicon Re-Gate (`sm_86` RTX 3080): Static-Immediate `cp.async.wait_group <K>` (ZERO `switch(k)`)
**STRICT H4=0 (NON-CLAUDE RTX 3080 HARDWARE BENCHMARK).**

## Context
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0_sm86_calibration/STEP0_FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/STEP0_SILICON_CONVERGENCE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/copy_engine_calibrator_spec.md`

In Step 0 (`STEP0_FINDINGS.md`), `STEP0_PCIE` PASSED all 186 blind probes (`0.026%` / `1.83%` / `4.57%`, `0/372` rev), while `STEP0_CP_ASYNC` FAILED (`8.27%` / `6.48%`, `0/0` and `5/164` rev) because:
1. Runtime-variable `k` dispatch (`switch(k)`) paid **`2.165x` overhead**, whereas compile-time immediate `cp.async.wait_group <K>` ran **`3.602x` faster** than `wait_group 0`;
2. A heavy synchronous SMEM checksum took `50.82%` of the clock window, tying all orders at `2N` ticks (`0/0` comparable pairs);
3. `B >= 9` crossed the `wait_group 7` PTX hardware ceiling (`26,106 -> 20,328` cycles).

## Objective (Unmodified Judge — ZERO Moving Goalposts!)
Write all files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0b_static_cp_async/` and run on the real local RTX 3080 (`sm_86`, wrapped via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300`):
1. **Static Template-Unrolled Immediate `cp.async.wait_group <K>` (`K <= 7`, ZERO `switch(k)`):**
   - Generate compile-time unrolled CUDA/PTX schedules emitting literal `cp.async.wait_group <K>` immediates (plus static `wait_group 0` full-fence baseline & naive sequential baseline) across the `222`-probe suite (`36` fit + `186` blind held-out, keeping `B <= 7` or documenting the `B=8` boundary explicitly!).
   - Use a **decoupled lightweight `2 KiB` consumer / asynchronous write-stage (or `2 KiB` global->SMEM->register-sink / global writeback)** with `a != b` / asymmetric stage work so the unmodified `dial_compiler.py` / `dial_verifier.hpp` model produces **`>150` strict comparable order pairs** (NOT `0/0` ties!).
   - Also measure the **real silicon speedup** of static-immediate issue-time linearized (`cp.async.wait_group <K>`) vs naive sequential (`wait_group 0` per tile) vs batched full-fence (`wait_group 0` per batch) at `N=16..64, B=2..7`!
2. **Score Against the EXACT UNMODIFIED Step-0 Judge:**
   - Fit `(P, a, b, L, tick, overhead)` strictly on the `36` fit probes ONLY.
   - Evaluate blind on ALL `186` held-out probes: **`median relative error <= 5.0%` AND `0` schedule-order reversals `> 3%`!**
   - **HONEST LAW 4 VERDICT:** Report `STEP0B_CP_ASYNC_STATIC=PASS` ONLY if BOTH conditions pass cleanly on the unmodified judge with `>150` strict comparable pairs; otherwise report `STEP0B_CP_ASYNC_STATIC=FAIL` honestly and isolate the remaining physical mechanism (e.g. L2/DRAM miss variance, dynamic boost clocks, MSHRs, or warp scheduler stalls)!
3. **Verification & Hygiene:**
   - `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, ZERO bare `assert`s, `3x` R4 byte-identical stdout on `score_step0b.py`, `EXIT_VRAM_MIB < 50`, `SHA256SUMS`.
   - Write `STEP0B_FINDINGS.md` (`<=35L`) with verdict, exact fit params, blind `median / p90 / p95 / max` error (%), reversal/pair counts, measured static-immediate linearized vs batched-fence vs naive speedups, `EXIT_VRAM_MIB`, and R4 stdout SHA-256.
