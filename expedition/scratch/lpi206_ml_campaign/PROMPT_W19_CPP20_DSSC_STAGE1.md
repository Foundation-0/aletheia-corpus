# W19-CPP20-DSSC-STAGE1: Build, Compile, Run, and Benchmark the Bare-Metal C++20 AVX-512 Stage-1 Laminar-PLC-Hone-Verge Diffusion Scan-Cycle Engine (LPI-230..235)

## Mission
Implement, compile, run, and verify the exact Stage-1 C++20 vs Eager Python benchmark and ablation suite specified in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md` (primary spec; follow the exact equations, parameters, seeds, baselines, negative controls/mutants, and kill gates verbatim!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_GRAND_BRAID_SPEC.md` (16-line executive summary)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_SILICON_MIRROR.md` (add `LPI-235` working-set SRAM footprint / cache-line bytes & active-tile compute-skip ratio telemetry cleanly!)

## Target Directory (New Self-Contained Directory; Do NOT Touch Other Files!)
Put ALL code, compiled binary, build logs, JSON results, and report under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/`

### Required Components
1. **`dssc_stage1.cpp` (Pure Zero-Dependency C++20 Bare-Metal Engine):**
   - Compiled with:
     `g++ -std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror dssc_stage1.cpp -o dssc_stage1`
     (Ensure zero warnings under `-Wall -Wextra -Werror`! Note `-ffp-contract=off` guarantees bit-clean IEEE-754 parity with Python `float64`!).
   - Implements the exact canonical scan cycle `Read-All -> Compute -> Relaminarize -> Project -> Latch/Reset -> Commit-All` with static flat contiguous memory arenas (zero heap allocation inside the scan loop!), explicit working-set byte counter (reporting L1 `48 KB` / L2 `1.25 MB` residency per `LPI-235`!), and OpenMP parallel seed/grid sweeps where clean.
   - Implements ALL required suites and ALL negative-control mutants verbatim from `ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md`:
     - **Suite A (Discrete Coupled-Constraint DSSC):** `N = 64, 128, 256`, seeds `0..31`, `24` scans, anchored 8-cycles; `Naive`, `remask`, `local`, `Full` (`hi/lo = +/- 1/2`, `dwell = 2`), plus valve compute-skip parity check and all Suite A mutants (e.g., aliased cache slot / shared blind verifier / unranked livelock).
     - **Suite B1 (Non-Normal Continuous Flow Relaminarization):** `16` ticks, `a = 1/2`, Euler vs `p = 1` vs shifted/comb `M3` Full `p = 2` (`beta = 3/4`, `nu = 1/32`), plus negative controls (symmetrization-only divergence, `nu >= 1` over-damping, floor-rounding 2-cycle).
     - **Suite B2 (`64x64` Potential & Vortical 2D Fields, 32 Seeds):** Full Laminar-DSSC (Helmholtz curl projection / physical curl protection, Honeycomb transverse damper, `p = 2` hyperviscosity, `M3` min-jerk, simultaneous KKT CBF + Farkas check) vs baselines & mutants!
     - **JSON Output:** Emits deterministic machine-readable `cpp20_results.json` containing every metric, every kill-gate boolean, every mutant-detection boolean, working-set SRAM residency bytes (`LPI-235`), and median/p95 wall-clock milliseconds per suite (measured cleanly over multiple repeats with warmup!).
2. **`dssc_stage1_pyref.py` (Matched Eager Python Reference Implementation):**
   - Pure Python stdlib (no NumPy cheating in the eager baseline unless spec explicitly calls for it; follow `ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md` Suite C exact definition of eager Python baseline!).
   - **0 bare `assert`s**, deterministic, runs the exact same equations/seeds/inputs as `dssc_stage1.cpp`, emits `pyref_results.json` with exact values and wall-clock timings.
3. **`verify_dssc_stage1.py` (Parity, Speedup, Kill-Gate & Mutant Auditor):**
   - Pure stdlib, **0 bare `assert`s** (explicit structured checks + non-zero exit if ANY kill gate fails; NEVER fake a pass!).
   - Compares `cpp20_results.json` vs `pyref_results.json`:
     - **Exact discrete parity** (`0` mismatches on Suite A across all `N` and all `32` seeds!).
     - **Continuous max absolute error `<= 1e-12`** across Suite B1 and Suite B2!
     - **Speedup ratio `t_py / t_cpp >= 20.0x`** independently on EACH of Suite A, Suite B1, and Suite B2!
     - **ALL Stage-1 scientific kill gates** from `ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md` PASS!
     - **ALL mutant / negative-control detections** PASS (each mutant MUST fail the guard it tests)!
   - Runs `3x` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on the audit script comparing outputs (saving deterministic audit output without volatile timestamps to `dssc_stage1_cpp20/r4_out_{A,B,C}.txt` and confirming identical SHA-256!).
4. **Honest Report & Compact Receipt:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE1.md` (full measured results table: Suite A/B1/B2 accuracy & dynamics numbers, exact parity errors, exact C++20 vs Python wall-clock ms & speedup factors, SRAM footprint vs L1/L2 cliff, mutant table, and honest discussion of any tight margin or surprise, ZERO em dashes!).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_CPP20_DSSC_STAGE1.md` (strictly `<= 16` lines: compiler flags, Suite A/B1/B2 pass/fail + key numbers, exact max parity diff, exact C++20 vs Python speedups per suite, mutant detection count, working-set SRAM bytes, 3x audit SHA-256, and exact file paths).

## Hard Constraints
- Zero em dashes (`\u2014`) in any file you write.
- Zero writes to `/tmp` (put everything inside `$HOME/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20/`).
- Zero bare `assert`s in any Python script.
- Report real measured wall-clock numbers honestly. If any kill gate fails, diagnose the exact root cause and report it faithfully (never lower a threshold!).
- Keep your final stdout reply concise (`<= 12` lines).
