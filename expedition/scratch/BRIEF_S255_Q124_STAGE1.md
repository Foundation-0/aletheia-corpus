# Task: Build & Verify Track S255 / EXP-Q124 Stage-1 (Innate Silicon Roofline & Computational Impedance Metrology)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
**CRITICAL HYGIENE (`WEIGHTS=0 / ELF=0` inside `expedition/`):**
- Put ALL source code, Python tests, JSON verdicts, and markdown reports in `$HOME/Projects/expedition/track-s255-silicon-impedance/`.
- Compile ALL binaries / `.so` files strictly into `$HOME/hf-releases/s255-silicon-impedance/` (mkdir -p). Verify ZERO ELF binaries or `.pyc` files exist inside `$HOME/Projects/expedition/track-s255-silicon-impedance/`!
- Do NOT edit `AUDIT_LOG.md` or `EXPERIMENTATION_QUEUE.md` or `track-s254*` or `track-s256*`.

## Reference Preregistration
Read `$HOME/Projects/expedition/track-s255-silicon-impedance/PREREG_Q124.md` (locked SHA-256 `ef002e166fec`) first so every metric, control, and kill-gate matches the preregistration verbatim.

## Deliverables to Build, Run, & Verify
1. **Zero-UB C11 Silicon Roofline & 5-Primitive Kernel Suite (`silicon_impedance.c` + `silicon_impedance_bench.py`):**
   - Compile TWO builds into `$HOME/hf-releases/s255-silicon-impedance/`:
     (a) Sanitizer build: `gcc -O1 -g -std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` -> run full parity + R5 smoke with `ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1` and assert `stderr == ""` and `rc == 0`!
     (b) Production shared library & bench binary: `gcc -O3 -std=c11 -march=native -Wall -Wextra -Werror -shared -fPIC` (`libsilicon_impedance.so`).
   - **Hardware Spec & Roofline Calibration (single-core pinned via `taskset -c 0` when available, recording `/proc/loadavg`, CPU model, L1d/L2/L3 sizes from `/sys/devices/system/cpu/cpu0/cache/`, ISA flags from `/proc/cpuinfo`, RAPL `/sys/class/powercap/intel-rapl*` readability w/ honest `RAPL_UNAVAILABLE` fallback if EACCES, and `nvidia-smi` RTX 3080 spec):**
     - Measure empirical single-core `L1d` (`16 KiB`), `L2` (`256 KiB`), `L3` (`8 MiB`), `DRAM` (`64 MiB`) streaming bandwidth (GB/s), pointer-chase latency (ns), and `AVX2/FMA` FP32 peak GFLOP/s & INT32/INT8 GIOP/s using anti-DCE volatile sinks + checksum verification.
   - **Measure All 5 Primitives (`P1..P5`) + Silicon Impedance `eta_hw = T_meas / T_roof`:**
     - `P1` (**L2/L3-resident INT8 matvec at exact `M1..M6` fleet shapes:** `86 KiB` [M1 `256x336`], `356 KiB` [M5 `512x696`], `660 KiB` [M2/M3 `768x860`]): compare `Python stdlib` vs `Scalar C11` vs `AVX2/SIMD C11` (exact integer accumulation + scale parity check!). Compute `eta_hw` for each!
     - `P2` (**Bit-packed SIMD formal logic:** evaluate `65,536` 3-SAT clause assignments across 128 clauses): compare `Python scalar` vs `uint64_t` bit-parallel C11 vs `AVX2 256-bit` (`__m256i`) C11. Verify bit-exact count parity (`diff == 0`) & compute clauses/ns and `eta_hw`!
     - `P3` (**Exact-Q rational arithmetic:** exact rational dot product over 256-element small-integer rational pairs repeated for timing): compare `Python fractions.Fraction` vs C11 `__int128` GCD-reduced exact rational kernel. Verify bit-exact numerator & denominator equality (`diff == 0`)!
     - `P4` (**Sparse `ReLU^2` top-2/8 micro-MoE vs dense matvec crossover `N*`:** Amazon-Ergo architecture at widths `d = 32, 64, 128, 256, 512`, `8` experts `top-2` active): measure exact dense vs sparse `ReLU^2` latency & `eta_hw`, and empirically report the exact crossover `N*` on this CPU!
     - `P5` (**Continuous-time `SOLG` bidirectional gate RK4 ODE step + *Physarum* edge erosion update** `dG/dt = |q| - gamma*G` at `N = 64, 256, 1024` gates/edges): compare `Python` vs `AVX2/FMA C11` (`max_abs_err <= 1e-12`), measuring ns/gate-step and gate-steps/sec to calibrate `EXP-Q123`!
   - **R5 Negative Controls (MUST run inside test suite!):**
     - `R5-A`: Anti-DCE checksum perturbation (flip 1 input element -> checksum MUST change on all 5 primitives).
     - `R5-B`: Cold-cache (`64 MiB` flush) vs warm L2 timing ratio (confirming memory hierarchy sensitivity).
     - `R5-C`: Unrolled/compute-bound vs memory-bound roofline regime switch (`eta_hw >= 0.85`, never impossible `< 0.5` super-roofline artifact!).
2. **Test Suite (`test_silicon_impedance.py`):**
   - Pure `unittest` (`0` bare `assert`s!), verifying ASan+UBSan `stderr == ""`, exact parity for `P1..P5`, all R5 controls, `STAGE1_VERDICT.json` schema & finite values, `ELF=0` inside `expedition/`, and `SHA256SUMS` under `$HOME/hf-releases/s255-silicon-impedance/`.
   - Pass **3x `-I`**: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
3. **Verdict, Publication Report, & Safety Scan:**
   - Write `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_VERDICT.json` and publication-grade `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_REPORT.md` (with full hardware specs, roofline table, P1..P5 speedup & `eta_hw` tables, exact `N*` MoE crossover, RAPL/energy disclosure, honest caveats on host loadavg, and `SHA256SUMS`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s255-silicon-impedance" --safety-scan` -> must PASS!
   - Write concise `<=18` line receipt `$HOME/Projects/expedition/scratch/S255_Q124_STAGE1_RECEIPT.md` with exact roofline numbers, P1..P5 speedups & `eta_hw`, `N*` crossover, ASan/UBSan + `3x -I` + `audit-check` results, and SHA-256 hashes.
