# Step-0 Real Silicon Kill Gate (`sm_86` RTX 3080): 222-Probe Bronze Dial Copy-Engine Calibrator
**STRICT H4=0 (NON-CLAUDE RTX 3080 HARDWARE BENCHMARK).**

## Objective
Execute the **Step-0 `<5%` First Kill Gate** from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/copy_engine_calibrator_spec.md` on the **REAL local NVIDIA RTX 3080 Laptop GPU (`sm_86`, 8 GiB VRAM)**!
Read verbatim:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/copy_engine_calibrator_spec.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/dial_compiler.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/dial_verifier.hpp`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/bank_stride_lint.py`

Write all files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/step0_sm86_calibration/`.

## Host Safety & Verification Constraints
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` and `nvcc` (check `which nvcc` / CUDA toolkit first; compile with `-arch=sm_86 -O3`).
- Wrap ALL GPU benchmark binaries with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300 -- <cmd>`
- ZERO bare `assert`s in Python; analysis/scoring script must pass `3x` R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout!
- Check final `nvidia-smi` memory `< 50 MiB` (`EXIT_VRAM_MIB < 50`).
- **HONEST LAW 4 VERDICT:** Do NOT fudge parameters or cherry-pick! Fit ONLY on the `36` fit probes defined in `copy_engine_calibrator_spec.md` (or exact equivalent if hardware granularity needs explicit documented scaling) and score blind on ALL `186` held-out probes! If real `sm_86` fails `<= 5.0%` median error OR has `> 0` schedule-order reversals `> 3%`, report **`KILL_GATE_TRIPPED` / `MODEL_MISMATCH`** honestly AND isolate the exact hardware mechanism (SOP-25)!

## Experiments to Measure on Real RTX 3080 (`sm_86`)
1. **Benchmark A — On-Chip Global->Shared `cp.async` Copy Engine (`clock64()` single-SM isolated benchmark):**
   - Measure real cycles for:
     - Naive sequential (`cp.async` + `wait_group 0` per tile),
     - Full-fence batched (`wait_group 0`),
     - Per-transfer linearized (`cp.async.wait_group k`, testing `B=1..8`, `N=16..64`, `tile_bytes`),
     - Both separate-direction / compute-overlap and shared-bus turnaround patterns.
   - Run the full `222`-probe suite (`36` fit + `186` held-out) against `dial_compiler.py` / `dial_verifier.hpp` predictions -> report exact median relative error (%), p90/p95 error (%), reversal count (`>3%`), and `PASS` / `FAIL` on the Step-0 `<5%` kill gate!
   - Also run the **Direct Hardware Validation of 2 Key Theorems:**
     - **Counter vs Fence separation:** measured speedup of `cp.async.wait_group k` vs `wait_group 0` full fence!
     - **SRAM Bank-Stride Trap (`M=32`):** real `clock64()` latency of `sm_86` SMEM walks at XOR-trapped strides `{31, 33, 62, 66}` vs conflict-free odd-padded strides (`+1` pad) vs unswizzled `32`!
2. **Benchmark B — PCIe H2D/D2H `cudaMemcpyAsync` Copy Engine (`cudaEvent` + pinned host memory):**
   - Measure separate-port (concurrent H2D + D2H across 2 streams, if 2 copy engines exist on RTX 3080 Laptop `asyncEngineCount`!) vs half-duplex shared-port turnaround (same-direction / single-CE) across the probe suite -> report `asyncEngineCount`, exact median prediction error (%), reversal count, and whether half-duplex `ceil(P(a+b)/2)` buffer savings materialize on real PCIe!

## Deliverables
1. `sm86_calibrator.cu` (clean, self-contained CUDA C++20 `sm_86` benchmark) + raw CSV/JSON measurements (`sm86_cp_async_probes.json`, `sm86_pcie_probes.json`, `sm86_bank_stride_probes.json`).
2. `score_step0_calibrator.py` (`0` bare `assert`s, `3x` R4 byte-identical) fitting strictly on the `36` fit probes and evaluating the `186` held-out probes + hardware theorem checks.
3. `STEP0_FINDINGS.md` (`<=40L`) with:
   - Exact verdict (`STEP0_CP_ASYNC=PASS|FAIL`, `STEP0_PCIE=PASS|FAIL`),
   - Exact `sm_86` hardware specs (`asyncEngineCount`, SM count, SMEM banks, clock),
   - Exact fit parameters `(P, a, b, L)` and blind held-out median / p90 / max error (%) & reversal count,
   - Measured `wait_group k` vs `wait_group 0` speedup, bank-stride `{31,33,62,66}` vs odd-pad measured ratio, and half-duplex PCIe turnaround speedup,
   - `EXIT_VRAM_MIB`, R4 stdout SHA-256, and `SHA256SUMS`.
