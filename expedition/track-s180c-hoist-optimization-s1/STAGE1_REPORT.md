# Track S180c (EXP-Q74e): Universal Timescale-Hoisting Optimization — Stage-1 Report

- **Queue Item / Track:** `EXP-Q74e` / `TRACK-S180C` (`PREREG-W22-HOIST-OPT`)
- **Disposition:** **`PROMOTE_ALL_TO_STAGE2`** (`KG-H1`: `PROMOTE_TO_STAGE2`, `KG-H2`: `PROMOTE_TO_STAGE2`, `KG-H3`: `PROMOTE_TO_STAGE2`)
- **Hardware / Energy Disclosure:** Live NVIDIA GeForce RTX 3080 Laptop GPU (`sm_86`), CUDA `13.4` (`V13.4.92`), `-O3 -std=c++20 -arch=sm_86 --ptxas-options=-v --Werror all-warnings -Xcompiler -Wall,-Wextra,-Werror`. `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- **Stage-1 Verification Hashes:**
  - `PREREG_W22_HOIST_OPT.json` SHA-256: `0d767c8cc5dc081534b60965697c1564ed380dc3205b0b8f2d427acb3995d13c`
  - `s180c_hoist_bench.cu` SHA-256: `b08477c047d2efd91a8ee8741ecba6aaa21d5c980b3e81258cc47b9bf2fd8c41`
  - `STAGE1_VERDICT.json` file SHA-256: `e52b4aab65964b6dd739d6d8f16c0680b82ec6a78381541adabd7fe7a5557cad`
  - Deterministic payload SHA-256: `15a84af21eaad6cc8046562de8e53a8f1e0149592ab34a8b709cad08492e6ce4`
  - 3-mode `-I` stdout SHA-256 (`-I -B`, `-I -O -B`, `-I -B -W error` on `verify_s180c_hoist.py --require-verdict`): bit-identical `3a76c6d8fdf3e1aabdd3df879e34fc33649af4a16e194ee537c26029929b2b92`; `test_s180c_stage1.py` passed `5/5` tests in all 3 modes.

---

## 1. Kernel Compiler & Memory Hygiene Audit (`25/25` Zero-Spill)

Across all `25` compiled kernels (`5` unmodified S180 kernels + `1` unmodified S159 Monarch-2 head + `19` S180c hoisted/fused kernels):
- **Max stack / spill stores / spill loads:** `0 B` / `0 B` / `0 B` (`25/25` zero-spill kernels).
- **SASS local memory instructions:** `0` `LDL`, `0` `STL`.
- **Max shared memory:** `20,480 B` (S159 Monarch-2 FWHT head).
- **Hoisted `A_16` GEMV register drop (curing `S180` 100/107-reg saturation):**
  - `silinative_a16_h4_hoisted_u4_fp32_gemv_sm86`: **`48` registers** (`4,096 B` SMEM) vs S180's `100` regs.
  - `silinative_a16_h4_hoisted_u4_dp4a_gemv_sm86`: **`44` registers** (`1,152 B` SMEM) vs S180's `107` regs.
  - `silinative_cayley_woodbury_r4_hoisted_sm86` & `_6l_sm86`: **`56` registers** (`160 B` SMEM).
- **Workspace hygiene:** `0` ELFs (`temp /tmp/s180c_bench` deleted), `0` weights, `0` `__pycache__`, `0` symlinks, `0` bare `assert`s, `0` unseeded RNG calls; GPU left idle at `2 MiB` (`< 50 MiB`).

---

## 2. `KG-H1`: Hoisted `8x8` Woodbury (`256 B` Const) + Pre-Kernel `u[4]` `A_16` — `PROMOTE_TO_STAGE2`

### 2.1 Curing `S180b` `KG-CU2` (`+180%–309%` -> `<= 25%`)
By hoisting the `8x8` Woodbury inverse $M^{-1}$ ONCE per parameter update via `silinative_precompute_woodbury_inv8_sm86` (`17.44 us` at `D=512`, `19.46 us` at `D=1536`) into the `256 B` constant buffer `c_wb_inv_256b[64]`, and replacing the 8-warp scalar SMEM/shuffle solve with a 4-warp (`128`-thread) `float4` SMEM + `float4` constant-read kernel (`silinative_cayley_woodbury_r4_hoisted_sm86`), all per-token Gauss-Jordan eliminations and divisions are eliminated:

| Dimension `D` | Unhoisted (`S180b`, us) | Euclidean LoRA (Graph / Batch16, us) | Hoisted Woodbury (Graph / Batch16, us) | Hoisted Overhead (Event / Single-Graph / Batch16-Graph) |
|---:|---:|---:|---:|---:|
| `512` | `18.432` | `5.120` / `2.944` | `6.080` / **`2.368`** | `+2.13%` / `+18.75%` / **`-19.57%`** |
| `1536` | `20.480` | `5.120` / `3.243` | `5.296` / **`3.648`** | `+18.75%` / `+3.44%` / **`+12.49%`** |

- **`10,000` random unit vectors (`G-ALIGN-2`):** `woodbury_random_max_norm2_drift = 4.2495e-08` (`< 1e-5`), `woodbury_random_max_fp64_err = 1.1424e-08` (`< 1e-5`).
- **`4/4` singular corner cases:**
  - `top_left_4x4_zero`: `norm2_drift = 0.0`, `fp64_err = 0.0` (PASS)
  - `zero_a_b`: `norm2_drift = 0.0`, `fp64_err = 0.0` (PASS)
  - `collinear_a_eq_b`: `norm2_drift = 1.9095e-06`, `fp64_err = 1.4305e-06` (PASS)
  - `high_alpha_scale_4p0`: `norm2_drift = 4.8551e-10`, `fp64_err = 6.5305e-09` (PASS)

### 2.2 Pre-Kernel `u[4] = A_rot @ x_rot` + `<= 48`-Reg `A_16` (`7/7` `G-ALIGN-3` Shapes)
Precomputing `u[4]` once via `silinative_precompute_u4_h4_sm86` (`0` redundant `a_rot` L2 reads across rows, removing `S180b`'s `26.9 MB` L2 overhead at `8960`) passes FP32 parity across all `7` preregistered `(out_dim, in_dim)` shapes and delivers strong CUDA Graph speedups with `dp4a`:

| Shape `(out, in)` | Hoisted FP32 Max Err vs FP64 | Unfused `r=8` (us) | Hoisted `u4` FP32 (us) | Hoisted `u4` `dp4a` (us) | `dp4a` Speedup vs Unfused |
|---|---:|---:|---:|---:|---:|
| `(512, 512)` | `1.0054e-07` | `7.168` | `7.168` | `6.144` | `1.167x` |
| `(800, 512)` | `8.6777e-08` | `7.872` | `7.168` | `7.040` | `1.118x` |
| `(512, 800)` | `8.4178e-08` | `8.192` | `8.192` | `7.168` | `1.143x` |
| `(256, 1536)` | `7.9019e-08` | `9.216` | `9.216` | `8.192` | `1.125x` |
| `(1536, 1536)` | `1.2819e-07` | `15.360` | `14.336` | `10.080` | **`1.524x`** |
| `(8960, 1536)` | `1.0418e-07` | `60.416` | `58.080` | `30.720` | **`1.967x`** |
| `(1536, 8960)` | `1.0318e-07` | `63.328` | `62.464` | `37.888` | **`1.671x`** |

---

## 3. `KG-H2`: Hoisted `6L` `HoloSphere-V5` `dp4a` CUDA Graph Decode — `PROMOTE_TO_STAGE2`

Combining hoisted `c_wb_inv_6l[6][64]` 4-warp Woodbury, pre-quantized `x_rot` `dp4a`, and horizontal `QKC` + `Gate+Up+SwiGLU` graph fusion across `6L HoloSphere-V5` (`D=512, H=16, d_ff=800, vocab_out=256`, `936,960` `A_16` blocks):
- **Decode throughput (CUDA Graph, `100` warmup + `1,000` measured steps):** **`1,894.91 tok/s`** (`0.5277 ms/tok` median, `0.5381 ms/tok` p95), vs **`1,443.55 tok/s`** in `S180b` (**`1.3127x`** speedup; unfused hoisted `dp4a`: `1,735.64 tok/s`).
- **Boot & memory determinism:** Boot contract median `0.5110 ms` (`< 1.0 ms`, cold init `2.1596 ms`); exact static arena `1,240,064 B` and state snapshot `610,308 B`; `0 B` host heap delta and `0 B` device VRAM delta over `1,000` decode steps.
- **SECDED / PLC integrity:** `0` SEC / `0` DED during clean `1,000`-step decode; `plc_checks_ok = true` (live DED SafeHalt enforced).

---

## 4. `KG-H3`: Exact Frozen-Prefix `L0..L9` Mid-Stack `LoRA-ES` Hoisting — `PROMOTE_TO_STAGE2`

Hoisting frozen `L0..L9` prefix activations ONCE per batch across all `2P = 16` (`P = 8`) antithetic mid-stack `L10..L23` `LoRA-ES` perturbations (while running `L10..L27` per member):
- **Bare-metal CUDA `28L` `Qwen2.5-1.5B` graph (`D=1536, d_ff=8960, KV=256`):**
  - Max abs error across `2P = 16`: **`0.0`** (`<= 1e-5`).
  - CUDA Graph rollout: `65.3358 ms` vs `95.4516 ms` (**`1.4609x`**); Direct event rollout: `68.3786 ms` vs `99.9552 ms` (**`1.4618x`**).
- **Real `Qwen2.5-1.5B-Siliquant-A16-BlockH4` (`81,887,232` `A_16` blocks, `batch=16`, `seq=96`, `L0..L9` frozen prefix, `L10..L23` active):**
  - Pre/post SECDED syndrome count: **`0`**.
  - Max logit abs error across all `2P = 16` rollouts: **`0.0`** (`<= 1e-5`).
  - AB/BA median rollout time: **`1,735.55 ms`** hoisted vs `2,588.50 ms` unhoisted (**`1.4915x` >= `1.35x`**), peak VRAM `4,280.0 MiB`.

---

## 5. `SOP-22` Forward Impact & Next-Stage Unlocks

1. **`HoloSphere-V5` & Siliquant-Native Serving (`KG-H1` + `KG-H2`):** Hoisting $M^{-1}$ cleanly closes `S180b`'s lone failure mode (`KG-CU2`), bringing `G-ALIGN-2` orthogonal updates inside Euclidean overhead bounds while pushing full `6L` `dp4a` CUDA Graph decode from `1,443.55 tok/s` to `1,894.91 tok/s` (`0 B` spill, `<= 48` regs for `A_16`). Ready for `Stage-2` end-to-end training/serving validation.
2. **Immediate Rollout Acceleration for `Gemma-4` & `Inkling-2-Mini` (`KG-H3` + `KG-H1`):** Exact frozen-prefix activation hoisting (`L0..L9`) applies verbatim whenever ES perturbs a suffix or mid-stack band without gradient backprop through early layers, cutting `Qwen2.5-1.5B` `2P=16` ES rollout latency by `1.49x` with bit-exact (`0.0` diff) logits — directly unlocking higher effective `P` or `1.49x` faster wall-clock RL/ES sweeps on `Gemma-4` and `Inkling-2-Mini`.
