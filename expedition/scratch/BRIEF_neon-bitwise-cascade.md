# Pioneer Brief: EXP-Q126 Arm 1 — Series–Parallel Bitwise 3.68 Tbit-ops/s Collapse & Dynamic L1d→L2→L3 Token Cascade

## Mission & Scientific Frontier
In Track S255 (EXP-Q124) we measured an extreme silicon impedance cliff on this Intel Core i9-11900H:
- Memory: `L1d` (`48 KiB`) `284.90 GB/s (1.28 ns)` → `L2` (`1.28 MiB`) `147.79 GB/s (3.15 ns)` → `L3` (`24 MiB`) `57.13 GB/s (13.21 ns)` → `DRAM` `22.33 GB/s (112.43 ns)`.
- Compute: `INT8-MAC` `128.94 GOP/s` vs **Bitwise AVX2 `3,676.97 Gbit-ops/s` (`28.5×` wider pipe!)**.
In Track S256 Arm A (pure-Init Lean 4) we proved `R_par = (sum R_k^-1)^-1` vs `R_ser = sum R_i`: parallel redundant branches cushion noise while serial spine layers compound it.

Your mission is to pioneer **Silicon as an Active Conductive Medium** on real AVX2 C11 silicon by testing TWO unified breakthroughs together:
1. **Series–Parallel Bitwise Kernel Collapse:** Keep the ~15% serial spine (`embed`/input proj, residual norms, classifier head) at crisp `INT8/FP32`, and collapse the ~85% parallel MLP/branch banks to real **1-bit XNOR-popcnt / 1.58-bit ternary / 2-bit `vpshufb` LUT AVX2 C11 kernels** pinned in `L1d`/`L2`!
2. **Dynamic Token-Level Silicon-Impedance Cascade:** Structure inference as an active physical impedance ladder (`Tier 0: L1d <= 44 KiB bitwise/ternary core` → `Tier 1: L2 <= 1 MiB 2-bit/3-bit specialist` → `Tier 2: L2/L3 INT8 full residual`). Easy tokens settle inside `L1d` in nanoseconds; **only when reflected residual back-pressure (margin/entropy/residual norm) exceeds a calibrated threshold** does flux spill across the `L1d → L2 → L3` barrier!

## Workspace & Strict Hygiene Rules
- Code & reports directory: `$HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade/`
- Compiled `.so` & sanitizer binaries ONLY under: `$HOME/hf-releases/s258-silicon-conductive-medium/arm1/` (**ZERO `.so`/ELF/weights/`.pyc`/`.npy`/`.npz`/`.pt` inside `$HOME/Projects/expedition/`!**)
- **CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `<400 MiB` RAM; core-pin with `taskset -c 0` or `os.sched_setaffinity(0, {0})` for stable `CLOCK_MONOTONIC_RAW` ns measurements).
- Inspect `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance.c` & `STAGE1_VERDICT.json`, and real held-out datasets under `$HOME/Projects/expedition/track-s254-aletheia-micromodels/` (e.g. `M5` Lean triage or `M6` harness oracle, read-only!).
- Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (first 80L if needed).

## Required Deliverables
1. **`bitwise_cascade.c`** (compiled to `$HOME/hf-releases/s258-silicon-conductive-medium/arm1/libbitwise_cascade.so` with `-O3 -mavx2 -mbmi2 -mfma -Wall -Wextra -Werror -fPIC -shared`, PLUS ASan+UBSan binary `bitwise_cascade_san` compiled with `-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all` and verified `rc=0`, `stderr=""`!):
   - Real AVX2 1-bit XNOR-`__builtin_popcountll` matvec kernel (bit-packed `uint64_t` weights + signs)
   - Real AVX2 2-bit `vpshufb` LUT-in-registers matvec kernel (4 weights/byte, 16-entry AVX2 nibble LUT)
   - Real AVX2 INT8 baseline matvec kernel (matched reference)
   - Exact C11 scalar reference implementations verifying `diff == 0` (bit-exact parity!) against every AVX2 kernel!
   - Full live C11 **Dynamic `L1d→L2→L3` Reflected-Back-Pressure Cascade runner** measuring real wall-clock `CLOCK_MONOTONIC_RAW` nanoseconds/token (`p50`/`p99`/`mean`) across `31` trials (with cache-flush control option!).
2. **`exact_q_cascade_oracle.py`** (pure `fractions.Fraction`/`int`, zero floats, zero bare `assert`s):
   - Exact rational proof/verification of Series–Parallel quantization variance dilution (`R_par < R_ser`), exact impedance-ladder expected latency inequality `E[T_cascade] < T_tier2` as a function of exit fraction `alpha` and tier impedances `Z_0 < Z_1 < Z_2`, and exact bit-packing lossless round-trip!
3. **`run_arm1_bitwise_cascade.py`**:
   - Train & evaluate a real multi-tier Series–Parallel classifier on a real held-out Track S254 benchmark (`3 seeds: [42, 137, 2026]`, train-only calibration of back-pressure exit thresholds — ZERO test-set leakage!):
     * `B0_uniform_int8`: All layers INT8 (baseline latency + F1)
     * `B1_uniform_2bit`: Uniform 2-bit everywhere including serial spine (shows spine collapse!)
     * `M_sp_bitwise`: Series–Parallel Collapse (`INT8` serial spine + real AVX2 `1-bit`/`2-bit` `vpshufb` parallel banks pinned inside `L1d`/`L2`)
     * `M_active_cascade`: Dynamic `L1d` bitwise core → `L2` 2-bit specialist → `INT8` full residual routed by live reflected back-pressure (sweep threshold Pareto frontier + report real measured `ns/tok`, real working-set bytes, tier exit fractions, F1/Acc, and `η` roofline efficiency!)
   - **Mandatory R5 Falsification Controls (domain-valid, real execution!):**
     * `R5_spine_1bit_collapse`: Quantize the serial spine to 1-bit while keeping parallel branches INT8 (exact inverse of Series–Parallel theorem!) → MUST degrade F1 severely vs `M_sp_bitwise`!
     * `R5_random_cascade_exit`: Exit tokens to `L1d` randomly at the EXACT SAME exit fraction as `M_active_cascade` (replacing back-pressure signal with random choice!) → MUST underperform `M_active_cascade` on held-out F1 at identical speed!
     * `R5_cold_cache_flush`: Flush LLC before measurement to verify `L1d`/`L2` residency speedup is genuinely physical cache residency!
   - Emit `ARM1_RESULTS.json`, `ARM1_VERDICT.json` (100% programmatically derived kill gates, ZERO hardcoded booleans!), and `ARM1_REPORT.md` (100% derived programmatically from `ARM1_RESULTS.json` — ZERO hardcoded stale numbers!).
4. **`test_arm1_bitwise_cascade.py`**:
   - Tests exact-$\mathbb{Q}$ oracle, C11 AVX2↔scalar `diff == 0` bit parity, ASan+UBSan `rc=0 stderr=""`, all 3 R5 controls, report↔JSON numerical parity, and schema checks (`0` bare `assert`s!).

## Verification & Mandatory Worker Handoff (SOP-17)
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_arm1_bitwise_cascade.py`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm1_bitwise_cascade --safety-scan --include-host-hygiene` (confirm PASS, 0 leaks, 0 `.pyc`/ELF inside `expedition/`).
- Write `SHA256SUMS` for binaries under `$HOME/hf-releases/s258-silicon-conductive-medium/arm1/`.
- **FINAL TURN MANDATORY:** Call `post_message` (`<=8` lines / `<=1,500 B`, starting with `[done] neon-bitwise-cascade`, reporting key measured `ns/tok`, speedup, F1, R5 margins, verdict, and SHA-256s) AND `swarm_wait` in the **SAME** final turn! Never end with `tool_calls=[]`.
