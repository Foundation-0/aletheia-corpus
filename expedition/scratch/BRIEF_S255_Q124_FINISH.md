# Task: Finish, Benchmark, & Verify Track S255 / EXP-Q124 Stage-1 (Innate Silicon Roofline & Impedance)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
**CRITICAL HYGIENE (`WEIGHTS=0 / ELF=0` inside `expedition/`):**
- Keep ALL `.c`, `.py`, `.json`, `.md` files in `$HOME/Projects/expedition/track-s255-silicon-impedance/`.
- Compile ALL binaries & `.so` files strictly into `$HOME/hf-releases/s255-silicon-impedance/` (`mkdir -p`). Verify ZERO ELF binaries or `.pyc` files inside `$HOME/Projects/expedition/track-s255-silicon-impedance/`!
- Do NOT touch `AUDIT_LOG.md`, `EXPERIMENTATION_QUEUE.md`, `track-s254*`, or `track-s256*`.

## Immediate Steps (Continue From Existing Files on Disk!)
1. First run ONE shell command listing `$HOME/Projects/expedition/track-s255-silicon-impedance/` and `$HOME/hf-releases/s255-silicon-impedance/` to see what the prior run already wrote. Build on existing files (do NOT throw away working code!).
2. Ensure `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance.c` + `silicon_impedance_bench.py` exist, compile cleanly with ZERO warnings (`-Wall -Wextra -Werror`):
   - **Sanitizer build** into `$HOME/hf-releases/s255-silicon-impedance/silicon_impedance_san`:
     `gcc -O1 -g -std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` -> run parity + R5 smoke with `ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1` and verify `rc == 0` AND `stderr == ""`!
   - **Production shared library** into `$HOME/hf-releases/s255-silicon-impedance/libsilicon_impedance.so`:
     `gcc -O3 -std=c11 -march=native -Wall -Wextra -Werror -shared -fPIC`.
3. Run the benchmark suite (pin to core 0 via `taskset -c 0` if available; record live `/proc/loadavg`, CPU model, L1d/L2/L3 sizes from `/sys/devices/system/cpu/cpu0/cache/`, ISA flags, RAPL `/sys/class/powercap/intel-rapl*` status w/ honest `RAPL_UNAVAILABLE` disclosure if unreadable, and `nvidia-smi` RTX 3080 spec) measuring:
   - Empirical single-core **L1d (`16 KiB`), L2 (`256 KiB`), L3 (`8 MiB`), DRAM (`64 MiB`)** streaming bandwidth (GB/s), pointer-chase latency (ns), and **AVX2/FMA FP32 peak GFLOP/s & INT32/INT8 GIOP/s** (anti-DCE volatile sinks + checksums).
   - **All 5 Primitives (`P1..P5`) + Silicon Impedance `eta_hw = T_meas / T_roof`:**
     - `P1`: L2/L3 INT8 matvec at `M1..M6` shapes (`86 KiB` `256x336`, `356 KiB` `512x696`, `660 KiB` `768x860`): `Python stdlib` vs `Scalar C11` vs `AVX2/SIMD C11` (exact integer parity `diff == 0`).
     - `P2`: Bit-packed SIMD formal logic (`65,536` 3-SAT clause evals across 128 clauses): `Python scalar` vs `uint64_t` C11 vs `AVX2 256-bit` (`__m256i`) C11 (exact count parity `diff == 0`, clauses/ns, `eta_hw`).
     - `P3`: Exact-Q rational dot product (256-element small-int rationals): `Python fractions.Fraction` vs C11 `__int128` GCD-reduced exact rational (exact num & den equality `diff == 0`).
     - `P4`: Sparse `ReLU^2` top-2/8 micro-MoE vs dense matvec crossover `N*` across widths `d = 32, 64, 128, 256, 512` (pinpoint exact crossover `N*` on this CPU!).
     - `P5`: Continuous-time `SOLG` RK4 ODE step + *Physarum* edge erosion (`dG/dt = |q| - gamma*G`) at `N = 64, 256, 1024`: `Python` vs `AVX2/FMA C11` (`max_abs_err <= 1e-12`, ns/gate-step & gate-steps/sec).
   - **R5 Negative Controls:** `R5-A` anti-DCE 1-bit input perturbation changes checksum on all 5 primitives; `R5-B` cold-cache (`64 MiB` flush) vs warm L2 timing sensitivity; `R5-C` roofline sanity (`eta_hw >= 0.85`).
4. Write/verify `test_silicon_impedance.py` (`unittest`, `0` bare `assert`s) passing **3x `-I`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), checking ASan+UBSan `stderr == ""`, exact parity, all R5 controls, `ELF=0` inside `expedition/`, and `SHA256SUMS` inside `$HOME/hf-releases/s255-silicon-impedance/`.
5. Write `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_VERDICT.json` and publication-grade `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_REPORT.md` (hardware specs, roofline table, P1..P5 speedups & `eta_hw`, exact `N*` MoE crossover, RAPL disclosure, honest caveats).
6. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s255-silicon-impedance" --safety-scan` -> PASS!
7. Write `<=18` line receipt `$HOME/Projects/expedition/scratch/S255_Q124_STAGE1_RECEIPT.md` with roofline specs, P1..P5 speedups & `eta_hw`, `N*` crossover, ASan/UBSan + `3x -I` + `audit-check` results, and SHA-256 hashes.
