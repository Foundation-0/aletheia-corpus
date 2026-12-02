# Task: Fast 5-Turn Build & Benchmark of Track S255 / EXP-Q124 (Silicon Roofline & Impedance)

Work strictly as ONE agent. Do NOT read `PREREG_Q124.md` or other docs — every exact requirement is right here!
Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
**STRICT HYGIENE (`ELF=0` inside `expedition/`):**
- Write source/tests/verdict/report ONLY in `$HOME/Projects/expedition/track-s255-silicon-impedance/`.
- Compile ALL binaries & `.so` ONLY into `$HOME/hf-releases/s255-silicon-impedance/` (`mkdir -p`).

## Exact 5-Turn Execution Plan (Start Writing Code on Turn 1!)
- **Turn 1 — Write `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance.c`:**
  Zero-UB C11 (`-std=c11 -Wall -Wextra -Werror`) implementing exported `extern` functions (compiled both as standalone sanitizer self-test binary with `#ifdef STANDALONE_SAN` and as `-shared -fPIC` `libsilicon_impedance.so` using `<immintrin.h>` `#ifdef __AVX2__`):
  1. `roofline_stream_bw(size_t n_bytes, int iters, uint64_t *checksum_out)` -> returns elapsed ns (`clock_gettime(CLOCK_MONOTONIC_RAW)`) over `n_bytes` (`16 KiB` L1d, `256 KiB` L2, `8 MiB` L3, `64 MiB` DRAM) with anti-DCE volatile sink + checksum.
  2. `roofline_ptr_chase(size_t n_bytes, int steps, uint64_t *sink_out)` -> random cyclic pointer-chase latency (ns/access) for L1d/L2/L3/DRAM.
  3. `roofline_avx2_fma_peak(int iters, double *checksum_out)` -> 8 independent `__m256` FMA chains measuring peak FP32 GFLOP/s + INT32 AVX2 throughput.
  4. `p1_matvec_i8_scalar` & `p1_matvec_i8_avx2(const int8_t *W, const int8_t *x, int32_t *y, int M, int K)` -> exact integer dot-product for `M1..M6` shapes (`256x336` [86 KiB], `512x696` [356 KiB], `768x860` [660 KiB]); returns checksum & ns.
  5. `p2_sat_eval_u64` & `p2_sat_eval_avx2(const uint64_t *vars, const int32_t *clauses, int n_clauses, int n_words, uint64_t *sat_count_out)` -> bit-packed parallel 3-SAT clause evaluation (`65,536` assignments = `1024` `uint64_t` words across `128` clauses); scalar `u64` vs `AVX2 256-bit` (`__m256i`), exact bit-count parity!
  6. `p3_exact_q_dot_i128(const int64_t *a_num, const int64_t *a_den, const int64_t *b_num, const int64_t *b_den, int n, int64_t *out_num, int64_t *out_den)` -> exact `__int128` GCD-reduced rational dot product (`n=32` small-int rationals repeated cleanly without overflow; exact parity vs Python `fractions.Fraction`).
  7. `p4_moe_dense_vs_sparse(int d, int n_experts, int top_k, int iters, double *dense_ns, double *sparse_ns, double *chk)` -> Amazon-Ergo `ReLU^2` `top-2/8` micro-MoE vs dense `8*d` FFN matvec across `d in {32, 64, 128, 256, 512}` (measuring router+gather overhead & finding exact crossover `N*`!).
  8. `p5_solg_physarum_step_avx2(double *v, double *xs, double *xl, double *G, const double *q, const double *L, int n_gates, int steps, double dt, double gamma, double *chk)` -> RK4 continuous `SOLG` ODE step + *Physarum* conductance erosion `dG/dt = |q|/L - gamma*G` for `N in {64, 256, 1024}`.
  9. `r5_cold_flush(size_t flush_bytes, uint64_t *sink)` -> thrash `64 MiB` buffer for R5 cold-vs-warm cache control.

- **Turn 2 — Compile BOTH builds + run ASan/UBSan (`stderr == ""`!) in ONE shell call:**
  - `mkdir -p "$HOME/hf-releases/s255-silicon-impedance"`
  - Sanitizer binary: `gcc -O1 -g -std=c11 -Wall -Wextra -Werror -DSTANDALONE_SAN -fsanitize=address,undefined -fno-sanitize-recover=all silicon_impedance.c -o "$HOME/hf-releases/s255-silicon-impedance/silicon_impedance_san" -lm`
  - Run with `ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1` -> assert `rc == 0` AND `stderr == ""`!
  - Production `.so`: `gcc -O3 -std=c11 -march=native -Wall -Wextra -Werror -shared -fPIC silicon_impedance.c -o "$HOME/hf-releases/s255-silicon-impedance/libsilicon_impedance.so" -lm`

- **Turn 3 — Write & run `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance_bench.py`:**
  - Pure stdlib `ctypes` benchmark (pinned via `taskset -c 0` when available) collecting: CPU model, `/sys/devices/system/cpu/cpu0/cache/` L1d/L2/L3 sizes, ISA flags, `/proc/loadavg`, RAPL `/sys/class/powercap/intel-rapl*` status (honestly logging `RAPL_UNAVAILABLE_EACCES` if unreadable), `nvidia-smi` RTX 3080 info.
  - Run roofline calibration + all 5 primitives (`P1..P5`, comparing Python stdlib reference vs Scalar C11 vs AVX2 C11, verifying exact parity `diff == 0` for P1/P2/P3 and `<= 1e-12` for P5) + silicon impedance `eta_hw = T_meas / T_roof` + all 3 R5 negative controls (`R5-A` 1-bit anti-DCE checksum flip on P1..P5, `R5-B` cold-cache flush vs warm L2 slowdown, `R5-C` `eta_hw >= 0.85`).
  - Write `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_VERDICT.json` and generate `$HOME/hf-releases/s255-silicon-impedance/SHA256SUMS`.

- **Turn 4 — Write `test_silicon_impedance.py` (`unittest`, `0` bare `assert`s) & `STAGE1_REPORT.md`:**
  - `test_silicon_impedance.py` verifies ASan+UBSan `stderr == ""`, exact P1..P5 parity, R5-A/B/C controls, `STAGE1_VERDICT.json` finite schema, `ELF=0` inside `track-s255-silicon-impedance/`, and `sha256sum -c SHA256SUMS`.
  - `STAGE1_REPORT.md` documents hardware specs, roofline table, P1..P5 speedups & `eta_hw` tables, exact `N*` MoE crossover, P5 ns/gate-step for `EXP-Q123`, RAPL disclosure, and honest caveats (`0` raw home paths!).

- **Turn 5 — Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) + `audit-check --safety-scan` + write `<=18L` receipt `$HOME/Projects/expedition/scratch/S255_Q124_STAGE1_RECEIPT.md`:**
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s255-silicon-impedance" --safety-scan` -> PASS!
  - Receipt includes roofline specs, P1..P5 speedups & `eta_hw`, `N*` crossover, P5 ns/gate-step, `3x -I` + ASan/UBSan + `audit-check` PASS, and SHA-256 hashes.
