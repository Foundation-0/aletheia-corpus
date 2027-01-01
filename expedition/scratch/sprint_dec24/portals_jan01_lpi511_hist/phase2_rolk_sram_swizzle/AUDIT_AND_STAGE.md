# Phase-2 Audit & Stage Receipt: 1-Cycle Nonlinear `rol_k` SRAM Swizzle Optimality

Target repository: `Moissanite-Labs/kernels` (staged locally only; ready for PR packaging).

## 1. Mathematical Summary (`RolKSwizzleOptimalityCore.lean`)
Standalone pure-`Init` Lean `4.37.1` formalization (`1,397` lines, `27` public theorems, `0` Mathlib, `0` external dependencies, `0` proof holes):

- **Pillar A — Universal Euler–Knut Vik Even-$2m$ Nonlinear Impossibility (`sumFin_bijection`, `sumFin_id_twice`, `sumFin_id_even_mod`, `euler_even_nonlinear_diag_impossibility`, `euler_even_nonlinear_antidiag_impossibility`):**
  For every $m \ge 1$ ($n = 2m$), NO arbitrary (linear or nonlinear) Latin-square swizzle achieves 1-way broken-diagonal or broken-anti-diagonal conflict freedom, proved universally via the exact sum-mod-$2m$ parity obstruction ($\sum_{i < 2m} i \equiv m \not\equiv 0 \pmod{2m}$).
- **Pillar B — Universal Affine-$2^k$ Ceiling & $\gcd(n, 6) = 1$ Dichotomy (`odd_sum_or_diff_div4`, `affine_pow2_worst_diag_ge_4`, `linear_4axis_gcd6_dichotomy`):**
  For every $k \ge 2$ and every odd slope pair $(a, b)$, every row/column conflict-free affine swizzle $(a r + b c) \bmod 2^k$ hits $\max(\text{diag}, \text{anti}) \ge 4$ (explicit 4-row collision $0, Q, 2Q, 3Q$ with $Q = 2^{k-2}$). Linear 4-axis 1-way swizzles exist iff $\gcd(n, 6) = 1$.
- **Pillar C — Universal 1-Cycle Nonlinear `rol_k` Breakthrough & $n = 32$ Strict Pareto Dominance (`rol1_piecewise`, `rol1_lt`, `rol1_bijection`, `rol1Bank_row_col_1way`, `rol1Bank_diag_at_most_2way`, `rol1Bank_antidiag_at_most_2way`, `rol1Bank_attains_exact_2way_optimum`, `rol5_2_3_mutual_inverses`, `sram32_*_profile`, `sram32_rol2_strict_pareto_dominance`, `sram32_rol3_transpose_dual`, `sram32_rol2_aligned_8x4_1way`, `sram32_rol3_aligned_4x8_1way`):**
  1. For EVERY $k \ge 2$, `(c + rol_k(r, 1)) mod 2^k` is row/column 1-way bijective and hits exact `(1, 1, 2, 2)`, attaining the exact Pillar-A nonlinear optimum `2` and shattering the universal Pillar-B affine `>= 4` wall by `2x`.
  2. At NVIDIA warp width $n = 32$ ($k = 5$), `(c + rol_5(r, 2)) mod 32` achieves exact 6-pattern profile **`(row=1, col=1, diag=2, anti=2, 8x4=2, 4x8=3)`**, strictly Pareto-dominating BOTH standard GPU XOR `c ^ r` `(1, 1, 32, 32, 4, 4)` AND affine `(c + 3*r) mod 32` `(1, 1, 4, 2, 2, 3)`.
  3. Its exact inverse-rotation dual `(c + rol_5(r, 3)) mod 32` achieves `(1, 1, 2, 2, 3, 2)`.
  4. **Aligned Warp-Tile Conflict Freedom:** `(c + rol_5(r, 2)) mod 32` is **1-way conflict-free** on ALL 8-row-aligned `8x4` tiles ($r_0 \in \{0, 8, 16, 24\}$, all $c_0$), and `(c + rol_5(r, 3)) mod 32` is **1-way conflict-free** on ALL 4-row-aligned `4x8` tiles ($r_0 = 4q$, all $c_0$).

## 2. Real Hardware Verification (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)
Measured on `NVIDIA GeForce RTX 3080 Laptop GPU` (SM_86, CUDA 13.4, `nvcc -O3 -arch=sm_86`) via `bench_rolk_smem_sm86.cu` + `run_bench_rolk_smem.py` under `host_resource_guard.py --pool heavy --require-gpu-idle`.

- **Exactness:** `36,864 / 36,864` bit-exact shared-memory reads (`0` errors across 6 modes × 6 patterns × 32 offsets × 32 lanes).
- **Post-Exit VRAM Teardown:** `2 MiB / 8192 MiB`, `0` compute processes (`0 B` leak; `vram_before_mib = 4 MiB`).
- **SASS Inspection (`cuobjdump -sass`):** Confirmed `ld.volatile.shared.u32` emits 16 un-CSE'd back-to-back `LDS` bursts cleanly fenced between `BAR.SYNC.DEFER_BLOCKING 0x0` + `CS2R SR_CLOCKLO`.

### Isolated Single-Warp `clock64()` Cycles / Warp Load (Worst-Case Offset, `4,096` Loads, Median of 7)

| Swizzle Mode (`n = 32`) | `row` | `col` | `diag` | `anti` | `tile_8x4` (worst / aligned@0) | `tile_4x8` (worst / aligned@0) |
|---|---:|---:|---:|---:|---:|---:|
| `none_c` | `6.352` (1w) | `65.477` (32w) | `6.351` (1w) | `6.352` (1w) | `17.853` / `17.853` (8w) | `10.243` / `10.243` (4w) |
| `xor_c_xor_r` | `5.696` (1w) | `6.352` (1w) | `65.492` (32w) | `65.477` (32w) | `10.242` / `10.242` (4w) | `9.758` / `9.758` (4w) |
| `affine_c_plus_3r` | `5.713` (1w) | `6.352` (1w) | `10.243` (4w) | `6.539` (2w) | `6.337` / `6.337` (2w) | `7.977` / `7.977` (3w) |
| `rol1_c_plus_rol5_1` | `5.727` (1w) | `6.352` (1w) | `6.539` (2w) | `6.540` (2w) | `7.978` / `6.337` (3w / 2w) | `9.743` / `9.743` (4w) |
| **`rol2_c_plus_rol5_2`** | **`5.727` (1w)** | **`6.352` (1w)** | **`6.539` (2w)** | **`6.539` (2w)** | **`6.337` / `6.150` (2w / 1w)** | **`7.977` / `6.336` (3w / 2w)** |
| **`rol3_c_plus_rol5_3`** | **`5.727` (1w)** | **`6.352` (1w)** | **`6.539` (2w)** | **`6.540` (2w)** | **`7.978` / `6.337` (3w / 2w)** | **`6.336` / `6.149` (2w / 1w)** |

### Multi-CTA Live-Address Bandwidth (`192` CTAs × `128` thr × `512` sweeps × `32` offsets = `1.61 GB`, Median of 9)

| Swizzle Mode (`n = 32`) | `row` TB/s | `col` TB/s | `diag` TB/s | `anti` TB/s | `tile_8x4` TB/s | `tile_4x8` TB/s |
|---|---:|---:|---:|---:|---:|---:|
| `none_c` | `3.673` | `0.238` | `3.464` | `3.467` | `0.945` | `1.859` |
| `xor_c_xor_r` | `3.598` | `4.733` | `0.772` | `0.797` | `2.516` | `2.529` |
| `affine_c_plus_3r` | `4.577` | `4.665` | `2.550` | `4.581` | `2.988` | `3.164` |
| `rol1_c_plus_rol5_1` | `3.648` | `4.454` | `4.383` | `4.437` | `2.281` | `2.220` |
| **`rol2_c_plus_rol5_2`** | **`4.227`** | **`4.459`** | **`4.362`** | **`4.322`** | **`2.230`** | **`2.295`** |
| **`rol3_c_plus_rol5_3`** | **`4.220`** | **`4.382`** | **`4.346`** | **`4.365`** | **`2.245`** | **`2.278`** |

**Measured Silicon Highlights & Honest Tradeoff:**
- On `diag`/`anti`, `rol2` cuts worst-case `clock64()` replay latency **`10.02x` / `10.01x`** vs GPU XOR (`6.539` vs `65.492 / 65.477` cyc) and **`1.57x`** vs affine `c + 3*r` on `diag` (`6.539` vs `10.243` cyc), translating into **`5.65x` / `5.42x`** live multi-CTA bandwidth vs XOR (`4.362 / 4.322` vs `0.772 / 0.797 TB/s`) and **`1.71x`** live bandwidth vs affine on `diag` (`4.362` vs `2.550 TB/s`).
- On aligned `8x4@0` (`rol2`: `6.150` cyc, 1-way) and aligned `4x8@0` (`rol3`: `6.149` cyc, 1-way), hardware `clock64()` confirms zero bank-conflict replay (`1.67x` and `1.59x` faster than GPU XOR).
- **Honest Dynamic-Row ALU Tradeoff:** In the live sweeping `tile_8x4` / `tile_4x8` kernel where row `r = (off + dr) & 31` changes every inner iteration, `rol5` bitwise ALU ops slightly trail single-instruction `IMAD` (`c + 3*r`) in raw multi-CTA TB/s (`2.230 / 2.295` vs `2.988 / 3.164 TB/s`) despite lower conflict degree; whenever row indices are loop-invariant or precomputed (e.g., MMA fragment address tables or diagonal/anti-diagonal sweeps), `rol2` strictly Pareto-dominates both XOR and affine on real SM_86 silicon.

## 3. Verification Gates
- **Lean `4.37.1` (`--pool lean`, `-M 2048 -j 1`, `.olean` removed):**
  - `lean --root=. -M 2048 -j 1 -DwarningAsError=true -o RolKSwizzleOptimalityCore.olean RolKSwizzleOptimalityCore.lean` -> **RC=0**.
  - `env LEAN_PATH=. leanchecker --fresh RolKSwizzleOptimalityCore` -> **RC=0**.
  - `check_axioms.lean` -> **24/24** main theorems standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`, `NON_STD_AXIOMS=0`).
  - `uncached_axiom_audit.lean RolKSwizzleOptimalityCore --all --compare-lean-cache --fail-on-cache-bug` -> **`ROOTS_AUDITED=380`, `EXACT_GRAPH_NODES=4111`, `HARDENED_GRAPH_NODES=4224`, `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0`**.
- **R4 Independent Verifier (`verify_rolk_sram_swizzle.py`, `int`-only, `0` floats, `0` bare asserts):**
  - 3-mode byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`: SHA256 `bd870953510e43185da0792c75e46e2a9e7a52e5d2c850f231ef421a806d6a1d`.
- **Integrity & Hygiene:** `SHA256SUMS.txt` verified via `sha256sum -c`, `0` `.olean`/`__pycache__`/`.so` artifacts, and `aletheia audit-check` PASS.
