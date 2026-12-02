# Pioneer Brief: EXP-Q126 Arm 3 — Instantaneous Hardware Tile-Boundary Back-Pressure MoE on Live Silicon

## Mission & Scientific Frontier
In EXP-Q125 Arm 1 (`KG1=PARTIAL`), we uncovered a crucial physical diagnostic:
- Turbulent `p=3` back-pressure MoE routing beat `B0/B1/B2` on online train balance (`trCV = 0.0104` vs Ergo/DeepSeek-V3 `router_bias 0.0219`, `0` aux loss, `0` manual bias step), **BUT freezing the training wall resistances `R_e` at test time caused over-compensation under train→test distribution shift!**
- Meanwhile, in EXP-Q124 P4 we discovered the super-linear `L2/L3` cache-boundary MoE cliff (`6.47×` peak speedup at `N*=256`).

On real silicon, **fluid back-pressure NEVER freezes** — and hardware congestion is physically quantized into **SIMD/TensorCore tile waves**! Routing token `#17` onto an expert whose AVX2/TensorCore tile width is `B_tile = 16` forces a whole second tile wave (`+100%` instantaneous hardware latency wall for 1 straggler token!).

Your pioneer mission is to solve Arm 1's frozen-wall wall AND connect MoE routing directly to **real silicon tile-wave + cache-hotness physics**:
1. Build a REAL C11 AVX2 tiled `E=8` (and `E=16`) top-2 `ReLU²` MoE kernel (`d=256`, cache-optimal `N*=256`!) that executes expert GEMMs in real SIMD tile batches (`B_tile = 8` or `16`), measuring actual wall-clock `CLOCK_MONOTONIC_RAW` nanoseconds including real straggler tile-wave padding and `L2/L3` residency!
2. Design & benchmark **Instantaneous Hardware Tile-Boundary Turbulent Back-Pressure Routing (`M_inst_tile_p3`)**:
   - **ZERO frozen training wall resistances**, **ZERO auxiliary load-balancing loss**, **ZERO manual `router_bias` step-size**!
   - During BOTH training AND inference, each token sees ONLY **instantaneous live microbatch tile-fill pressure**:
     * Attractive conductance for filling an active partial tile up to `B_tile` (avoiding wasted SIMD lanes!), PLUS
     * Sharp **turbulent `p=3` reflected wall resistance** at tile-overflow boundaries (`count_e >= cap_tile`) so straggler waves are diverted to under-filled experts BEFORE paying an extra hardware wave!

## Workspace & Strict Hygiene Rules
- Code & reports directory: `$HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe/`
- Compiled `.so` & sanitizer binaries ONLY under: `$HOME/hf-releases/s258-silicon-conductive-medium/arm3/` (**ZERO `.so`/ELF/weights/`.pyc`/`.npy`/`.npz`/`.pt` inside `$HOME/Projects/expedition/`!**)
- **CPU-only** (`CUDA_VISIBLE_DEVICES=""`, `<400 MiB` RAM; core-pinned to core 2 via `os.sched_setaffinity(0, {2})`!).
- Inspect `$HOME/Projects/expedition/track-s257-resistance-model-opt/arm1_plaplacian_moe/plaplacian_moe_sim.py` and `$HOME/Projects/expedition/track-s255-silicon-impedance/silicon_impedance.c` (P4 MoE benchmark!) for exact matched splits & conventions.

## Required Deliverables
1. **`tile_moe_kernel.c`** (compiled to `$HOME/hf-releases/s258-silicon-conductive-medium/arm3/libtile_moe.so` with `-O3 -mavx2 -mbmi2 -mfma -Wall -Wextra -Werror -fPIC -shared`, PLUS ASan+UBSan binary `tile_moe_san` verified `rc=0, stderr=""`):
   - Real AVX2 tiled top-2 `ReLU²` MoE forward kernel (`E=8`, `d=256`, SIMD tile `B_tile=8/16`) measuring real wall-clock `ns/batch` & `ns/token` across arbitrary token→expert routing assignments (`31`-trial median).
   - Scalar reference verifying bit/numerical parity (`max_abs_err < 1e-5` FP32 / `diff == 0` INT8!).
   - Directly measures wasted tile-wave slots & total executed SIMD tiles per microbatch!
2. **`exact_q_tile_oracle.py`** (pure `fractions.Fraction`/`int`, zero floats, zero bare `assert`s):
   - Exact rational theorem & verification of **Tile-Wave Packing Energy**: given `B` tokens, `E` experts, top-`k`, and SIMD tile width `B_tile`, proves total tile waves `W = sum_e ceil(c_e / B_tile)` is minimized when `max_e c_e - min_e c_e <= B_tile` and strictly decreases under instantaneous tile-overflow turbulent redirection!
3. **`run_arm3_tile_moe.py`**:
   - Multi-seed (`3 seeds: [42, 137, 2026]`, matched param count, identical splits, ZERO test leakage) evaluation across **THREE shift regimes**:
     (a) Real `M6` dataset split (train→test natural shift!)
     (b) Skewed Zipf train → Uniform test (exact regime that broke frozen `p=3` in EXP-Q125 Arm 1!)
     (c) Uniform train → Skewed Burst test (reverse test-time congestion shift!)
   - Head-to-head matched routers (ALL benchmarked for BOTH held-out Test F1 AND **REAL measured C11 AVX2 `ns/token` & total SIMD tile waves**!):
     * `B0_softmax_naive` (no aux loss)
     * `B1_softmax_aux` (Switch/GShard aux loss)
     * `B2_router_bias` (Ergo/DeepSeek-V3 manual `router_bias`)
     * `B3_frozen_p3` (EXP-Q125 Arm 1 frozen-wall baseline — reproduces the shift over-compensation!)
     * `M_inst_tile_p3` (**Instantaneous Tile-Boundary Turbulent Back-Pressure Router** — live microbatch tile-wave pressure, ZERO frozen walls, ZERO aux loss!)
   - **Mandatory R5 Falsification Controls:**
     * `R5_inverted_tile_pressure`: Encourage overflowing tile boundaries (`+` instead of `-` wall) → MUST inflate executed tile waves, worsen real C11 `ns/token`, and collapse active experts!
     * `R5_shuffled_labels`: Shuffle training labels → test F1 MUST drop to chance!
   - Emit `ARM3_RESULTS.json`, `ARM3_VERDICT.json` (100% programmatically derived kill gates, ZERO hardcoded booleans!), and `ARM3_REPORT.md` (100% derived from JSON — ZERO hardcoded stale literals!).
4. **`test_arm3_tile_moe.py`**:
   - Tests exact-$\mathbb{Q}$ tile-wave oracle, C11 AVX2↔scalar parity, ASan+UBSan `rc=0 stderr=""`, R5 controls, and report↔JSON parity (`0` bare `assert`s!).

## Verification & Mandatory Worker Handoff (SOP-17)
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_arm3_tile_moe.py`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm3_tile_moe --safety-scan --include-host-hygiene` (PASS, 0 leaks, 0 `.pyc`/ELF).
- Write `SHA256SUMS` under `$HOME/hf-releases/s258-silicon-conductive-medium/arm3/`.
- **FINAL TURN MANDATORY:** Call `post_message` (`<=8` lines / `<=1,500 B`, starting with `[done] neon-tile-moe`, reporting real `ns/tok`, tile-wave reduction, test-shift `teCV` & F1 vs `B0..B3`, R5 margins, verdict, SHA-256s) AND `swarm_wait` in the **SAME** final turn! Never end with `tool_calls=[]`.
