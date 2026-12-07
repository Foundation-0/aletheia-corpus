# Track S258 / EXP-Q126 Arm 1 Report: Series-Parallel Bitwise Collapse & Dynamic L1d->L2->L3 Silicon-Impedance Cascade

- **Verdict:** `ARM1_FAIL` (`8/9` kill gates passed, novelty tag `N0`)
- **Silicon Target:** `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` (CPU Core `0` pinned, `CUDA_VISIBLE_DEVICES=''`, `AVX2=True`, `FMA=True`, `BMI2=True`, `POPCNT=True`)
- **Held-Out Benchmark:** Track S254 M5 Lean Triage (`proof_tier`, `3` classes; `train_fit=8956`, `train_cal=1568`, `val=2882`, `test=3106`; `25` R5 leaks quarantined; `cal_test_overlap=0`; `train_only_calibration=True`; `3` seeds `[42, 137, 2026]`)
- **ASan + UBSan Verification:** `rc=0`, `stderr=""`, stdout: `BC_STANDALONE_SAN_PASS cpu="11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz" avx2=1 fma=1 sink=0xe7f02c1c6129fcce`

## 1. Exact-Q Rational Oracle (`exact_q_cascade_oracle.py`)
- **Zero-Float Exact-Q Status:** `all_passed=True`
- **Shared Exact `branch_scale` Parity:** `branch_gain=2/1`, `Tier0=1/2` (`runtime=1/2`), `Full=1/4` (`runtime=1/4`), `oracle_runtime_exact_parity=True`
- **Series-Parallel Hybrid Variance Ordering (`B=8`, `branch_scale=1/4`):** `B0_int8 (7/390150) < M_sp_2bit (7231/390150) < B1_u2bit (7/54) < M_sp_1bit (21677/130050) < R5_spine_1bit (390151/390150)`
- **Exact Variance Reduction (`M_sp_2bit`, deployed `branch_scale=1/4`):** `6.9942x` (`7225/1033`) vs `B1_uniform_2bit`, `53.9553x` (`390151/7231`) vs `R5_spine_1bit_collapse`
- **Silicon Impedance Ladder (`ns/byte`):** `Z0_L1d=10/2849 < Z1_L2=100/14779 < Z2_L3=100/5713`; critical `alpha0*` at `alpha1=0`: `0.125518`
- **Bit-Packing & Split-Byte LUT Proof:** 1-bit & 2-bit lossless round-trips exact; 32-pair `int16` flush bound `24576 < 32767` (overflow impossible).

## 2. C11 AVX2 Kernel Microbenchmarks & Bit-Exact Parity (`diff == 0`)

| Kernel | Shape (`M x K`) | Scalar `p50` (`ns`) | AVX2 `p50` (`ns`) | AVX2 Throughput | Speedup vs INT8 AVX2 | `diff` (AVX2 vs Scalar / Py) | Round-Trip Err | `eta_hw` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `int8` | `2048 x 384` | 281233.5 | 18519.4 | 84.9 GOP/s | 1.00x | `0 / 0` | `0` | 1.52 |
| `lut2_2bit` | `2048 x 384` | 277263.0 | 8401.6 | 187.2 GOP/s | 2.20x | `0 / 0` | `0` | 6.30 |
| `xnor_1bit` | `2048 x 384` | 6076.1 | 4162.6 | 377.9 Gbit-ops/s | 4.45x | `0 / 0` | `0` | 6.25 |

- **Runtime `-1` ISA Sentinel:** `passed=True`

### Net-Level PyTorch/QSim vs Live C11 AVX2 Parity (Seed 42, `n_probe=256`)

| Arm / Precision Mode | `max_abs_diff_vs_qsim` | `label_agree_vs_qsim` | `max_abs_diff_vs_fp32` | `label_agree_vs_fp32` |
|---|---:|---:|---:|---:|
| `B0_uniform_int8` (INT8 spine + INT8 par) | `0.000001` | `1.000000` | `0.050480` | `0.992188` |
| `M_sp_bitwise` (INT8 spine + LUT2 2-bit par) | `0.000001` | `1.000000` | `0.099427` | `0.984375` |
| `Tier0_L1d_core` (INT8 spine + XNOR 1-bit par) | `0.000001` | `1.000000` | `0.019978` | `1.000000` |

## 3. Held-Out Test Results (3-Seed Quality Mean +/- Std; Cross-Seed Median Timing & `eta_hw`; 31-Trial `CLOCK_MONOTONIC_RAW` on Core 0)

| Arm | Working Set (Bytes) | Cache Tier | `p50` med (`ns/tok`) | `p99/max31` med (`ns/tok`) | `mean` (`ns/tok`) | Speedup vs `B0` (`p50` med) | Held-Out Macro-F1 (mean +/- std) | Held-Out Acc (mean +/- std) | Held-Out NLL (mean +/- std) | `eta_hw` (med) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0_uniform_int8` | 1,851,032 | `L3` | 60427.8 | 73699.2 | 61270.3 | 1.00x | 0.4425 +/- 0.0230 | 0.5675 +/- 0.0140 | 0.9899 +/- 0.0072 | 1.87 |
| `B1_uniform_2bit` | 486,200 | `L2` | 32143.1 | 33227.7 | 32296.6 | 1.88x | 0.4107 +/- 0.0260 | 0.5385 +/- 0.0033 | 0.9771 +/- 0.0187 | 9.77 |
| `M_sp_bitwise` | 671,384 | `L2` | 34315.6 | 35137.1 | 34520.9 | 1.76x | 0.4385 +/- 0.0230 | 0.5657 +/- 0.0128 | 0.9865 +/- 0.0065 | 5.29 |
| `M_sp_bitwise_1bit` | 474,776 | `L2` | 21386.6 | 21788.8 | 21439.1 | 2.83x | 0.4381 +/- 0.0194 | 0.5660 +/- 0.0107 | 0.9809 +/- 0.0062 | 4.14 |
| `Tier0_L1d_core` | 26,840 | `L1d` | 2587.4 | 2608.3 | 2587.2 | 23.36x | 0.4271 +/- 0.0207 | 0.5855 +/- 0.0324 | 0.9237 +/- 0.0239 | 18.78 |
| `M_active_cascade` | 427,252 | `L1d->L2->L3` | 20332.1 | 23287.2 | 20624.7 | 2.97x | 0.4249 +/- 0.0084 | 0.5847 +/- 0.0208 | 0.9493 +/- 0.0105 | 3.76 |

- **Aggregation & Order-Statistic Note:** Latency `p50`, `p99/max31`, and `eta_hw` are cross-seed medians across seeds `[42, 137, 2026]`; `mean` latency and quality metrics (Macro-F1, Acc, NLL) are 3-seed means (+/- population std). For `n = 31` trials, the 99th-percentile order statistic (`ceil(0.99 * 31) = 31`) is identically the `31`-trial maximum.
- **Promoted Cascade (`q0=0.70`, `q1_cond=0.65`, routing=`normalized_entropy` selected strictly on `train_cal`/`val`):** Exit fractions `L1d=67.6%`, `L2=22.5%`, `L3=9.9%`.

## 4. Dynamic Cascade Threshold Pareto Frontier (Train-Calibrated `tau0`, Held-Out Test Eval, `M=32` Matched Random Perms/Seed)

| `q0` Target | Exit `(L1d / L2 / L3)` | `p50` med (`ns/tok`) | Speedup vs `B0` | Cascade F1 | `R5_rand` F1 (`M=32`) | Delta F1 | Cascade Acc | Delta Acc | Delta NLL | Seeds Win (F1 / Acc) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.25 | 23.4% / 48.6% / 28.0% | 45562.1 | 1.33x | 0.4409 | 0.4378 | +0.0031 | 0.5728 | +0.0015 | +0.0002 | `2/3` / `2/3` |
| 0.40 | 36.8% / 40.8% / 22.3% | 38458.1 | 1.57x | 0.4371 | 0.4365 | +0.0006 | 0.5782 | +0.0048 | +0.0035 | `1/3` / `2/3` |
| 0.55 | 51.6% / 32.4% / 16.0% | 29425.4 | 2.05x | 0.4304 | 0.4337 | -0.0033 | 0.5825 | +0.0070 | +0.0051 | `1/3` / `2/3` |
| 0.70 | 67.6% / 22.5% / 9.9% | 20332.1 | 2.97x | 0.4249 | 0.4327 | -0.0078 | 0.5847 | +0.0057 | +0.0054 | `1/3` / `2/3` |
| 0.85 | 84.1% / 10.9% / 5.0% | 11174.2 | 5.41x | 0.4214 | 0.4309 | -0.0095 | 0.5830 | +0.0004 | +0.0091 | `0/3` / `1/3` |

## 5. Mandatory R5 Falsification Controls

1. **`R5_spine_1bit_collapse` (1-bit Serial Spine + INT8 Parallel — Inverse of Series-Parallel Theorem):** Held-out Macro-F1 collapses to `0.2477` (Acc `0.5911`, NLL `1.0157`), a drop of `0.1909` F1 below `M_sp_bitwise` (`0.4385`) across all 3 seeds despite keeping `86.4%` of parameters at INT8 (`1,634,984` B in `L3`).
2. **`R5_random_cascade_exit` (Matched-Exit-Count Random Routing, `M=32` Live C11 Permutations/Seed):** At identical per-seed exit counts and matched live C11 latency (`20366.2` vs `20332.1` ns/tok, ratio `1.002x`), 3-seed mean deltas (`Cascade - Random_M32_Mean`) are `Delta F1 = -0.0078` (`1/3` seeds win), `Delta Acc = +0.0057` (`2/3` seeds win), `Delta NLL = +0.0054` (`1/3` seeds improve); `KG_6` status = `FAIL`.

| Seed | Cascade F1 | Rand F1 (`M=32` mean +/- std) | Delta F1 | F1 Wins | Cascade Acc | Rand Acc (`M=32` mean +/- std) | Delta Acc | Acc Wins | Cascade NLL | Rand NLL (`M=32` mean +/- std) | Delta NLL | NLL Wins |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `42` | 0.4210 | 0.4268 +/- 0.0054 | -0.0059 | `5/32` | 0.6130 | 0.6011 +/- 0.0046 | +0.0119 | `32/32` | 0.9451 | 0.9346 +/- 0.0062 | +0.0105 | `2/32` |
| `137` | 0.4171 | 0.4382 +/- 0.0046 | -0.0211 | `0/32` | 0.5773 | 0.5846 +/- 0.0037 | -0.0073 | `1/32` | 0.9390 | 0.9305 +/- 0.0034 | +0.0085 | `0/32` |
| `2026` | 0.4366 | 0.4330 +/- 0.0049 | +0.0037 | `28/32` | 0.5637 | 0.5512 +/- 0.0035 | +0.0125 | `32/32` | 0.9637 | 0.9664 +/- 0.0042 | -0.0027 | `26/32` |

3. **`R5_cold_cache_flush` (64 MiB LLC Eviction vs Warm Residency, 31 Single-Token Trials):**

| Probe Target | Warm `p50` (`ns/tok`) | Cold 64 MiB Flush `p50` (`ns/tok`) | Cold / Warm Slowdown |
|---|---:|---:|---:|
| `Tier0_L1d_core` | 2597.0 | 7391.0 | 2.85x |
| `M_sp_bitwise` | 31728.0 | 66369.0 | 2.09x |
| `B0_uniform_int8` | 58807.0 | 141748.0 | 2.41x |
| `M_active_cascade_l1d_token` | 3003.0 | 7765.0 | 2.59x |

## 6. Kill Gates & Release Artifact SHA-256

| Kill Gate | Status |
|---|---|
| `KG_1_exact_q_oracle_pass` | `PASS` |
| `KG_2_asan_ubsan_rc0_stderr_empty` | `PASS` |
| `KG_3_avx2_scalar_bit_exact_and_isa_sentinel` | `PASS` |
| `KG_4_cache_residency_and_roofline_eta_ge_1` | `PASS` |
| `KG_5_series_parallel_bitwise_collapse_win` | `PASS` |
| `KG_6_active_cascade_beats_b0_speed_and_r5_random` | `FAIL` |
| `KG_7_r5_spine_1bit_collapse_falsified` | `PASS` |
| `KG_8_r5_cold_cache_flush_proves_residency` | `PASS` |
| `KG_9_data_hygiene_pytorch_parity_and_sha256` | `PASS` |

- `$HOME/hf-releases/s258-silicon-conductive-medium/arm1/bitwise_cascade_san`: `1f9298b48cb3211ce18b5661b27f71620489effdeb66029217a702796737eaf9`
- `$HOME/hf-releases/s258-silicon-conductive-medium/arm1/libbitwise_cascade.so`: `638d2caf1e9e3a283b17875cbd6787340bdd728a2b3f7417e362073de0694356`
