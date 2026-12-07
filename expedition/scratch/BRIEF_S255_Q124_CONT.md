# Task: Continue & Seal Track S255 / EXP-Q124 (Silicon Roofline & Impedance) From Current Files

Work strictly as ONE agent. Do NOT read `PREREG_Q124.md` or `INTERPOSE_Q124.json` — every requirement is inline below!
Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
**STRICT HYGIENE (`ELF=0` inside `expedition/`):**
- Keep ALL `.c`, `.py`, `.json`, `.md` files ONLY in `$HOME/Projects/expedition/track-s255-silicon-impedance/`.
- Compile ALL binaries & `.so` ONLY into `$HOME/hf-releases/s255-silicon-impedance/` (`mkdir -p`).

## Immediate Continuation Plan
1. Run `ls -la "$HOME/Projects/expedition/track-s255-silicon-impedance/" "$HOME/hf-releases/s255-silicon-impedance/" 2>/dev/null` to reuse anything already written by the prior run!
2. Ensure `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance.c` exists and compiles with ZERO warnings (`-std=c11 -Wall -Wextra -Werror`) implementing:
   - Roofline calibration (`L1d 16 KiB`, `L2 256 KiB`, `L3 8 MiB`, `DRAM 64 MiB` streaming BW + pointer-chase latency + `AVX2/FMA` FP32 peak GFLOP/s & INT32 throughput, anti-DCE volatile sinks + checksums).
   - `P1`: L2/L3 `int8_t` matvec at shapes `256x336` (86 KiB), `512x696` (356 KiB), `768x860` (660 KiB) — `Python stdlib` vs `Scalar C11` vs `AVX2 C11` (exact integer parity `diff == 0`).
   - `P2`: Bit-packed parallel 3-SAT clause evaluation (`65,536` assignments = 1024 `uint64_t` words x 128 clauses) — `Python scalar` vs `uint64_t C11` vs `AVX2 __m256i C11` (exact bit-count parity `diff == 0`, clauses/ns).
   - `P3`: Exact-Q rational dot product (`__int128` GCD-reduced rational over `n=32` small-int rationals) vs Python `fractions.Fraction` (exact num & den equality `diff == 0`).
   - `P4`: Sparse `ReLU^2` `top-2/8` micro-MoE vs dense `8*d` FFN matvec across `d in {32, 64, 128, 256, 512}` — pinpoint exact L2/L3 crossover width `N*` on this CPU!
   - `P5`: Continuous-time `SOLG` RK4 ODE step + *Physarum* conductance erosion `dG/dt = |q|/L - gamma*G` at `N in {64, 256, 1024}` — `Python` vs `AVX2/FMA C11` (`max_abs_err <= 1e-12`, ns/gate-step).
   - `R5`: Cold-cache `64 MiB` thrash flush + 1-bit input flip anti-DCE checksum check on all 5 primitives + `eta_hw >= 0.85` sanity check.
3. Compile BOTH builds into `$HOME/hf-releases/s255-silicon-impedance/`:
   - Sanitizer binary (`-O1 -g -DSTANDALONE_SAN -fsanitize=address,undefined -fno-sanitize-recover=all`): run with `ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=print_stacktrace=1:halt_on_error=1` -> assert `rc == 0` AND `stderr == ""`!
   - Production `.so` (`-O3 -march=native -shared -fPIC`): `libsilicon_impedance.so`.
4. Write/run `silicon_impedance_bench.py` (`ctypes`, pinned via `taskset -c 0` if available, logging CPU model, `/sys/devices/system/cpu/cpu0/cache/` sizes, ISA flags, `/proc/loadavg`, RAPL `/sys/class/powercap/intel-rapl*` status w/ honest fallback if EACCES, `nvidia-smi` RTX 3080 info) -> write `STAGE1_VERDICT.json` and `$HOME/hf-releases/s255-silicon-impedance/SHA256SUMS`.
5. Write `test_silicon_impedance.py` (`unittest`, `0` bare `assert`s) verifying ASan+UBSan `stderr == ""`, exact P1..P5 parity, R5-A/B/C, finite verdict schema, `ELF=0` inside `expedition/`, and `sha256sum -c SHA256SUMS`. Pass **3x `-I`** (`-I -B`, `-I -O -B`, `-I -B -W error`).
6. Write concise publication-grade `$HOME/Projects/expedition/track-s255-silicon-impedance/STAGE1_REPORT.md` (`0` raw home paths), pass `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s255-silicon-impedance" --safety-scan`, and write `<=18L` receipt `$HOME/Projects/expedition/scratch/S255_Q124_STAGE1_RECEIPT.md`.
