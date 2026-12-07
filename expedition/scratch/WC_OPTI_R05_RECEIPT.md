# Completion Receipt: `Foundation-0/wc-opti` Round 05 (`[PRE-AUDIT / TEAM-OPEN]`)

- **Agent:** `opti-r5-cal-selector`
- **Date (UTC):** `2026-12-03`
- **Repository:** `Foundation-0/wc-opti` (`isPrivate = true`, `experiments/round_01..04/` untouched `DIFF_R14 = 0`)
- **Experiment Directory:** `experiments/round_05_sigma_quarter_selector/`
- **Plan Commit (Locked Preregistration):** `2c7a0dccd9e6c88aa1efdab3fb8d0bb328305c2f`
- **Data / Verification Commit (`main`):** `711ccc1eb5df1a42fbbcc0ab250fea5506d85036`
- **Issue `#2` Signpost (`@43therean`):** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7390267707`
- **Execution Envelope:** Live Modal `1x NVIDIA H200` (`sm_90`, `139.81 GiB` HBM3e, `wc-spec-scale-cache` RO `$0` pull, `HF_HUB_OFFLINE=1`), **`184.48 s`** GPU wall (**`$0.2326 <= $2.00`** cap), final GPU teardown **`32.00 MiB`** (`33,554,432 B < 50 MiB`), **`0` local GPU launches**, `SNAP_GONE = 1`.

## 1. Kill-Gate Scorecard (`4/7 PROMOTE` | `3/7` Honest `FALSIFIED`)
- **`G1_dstar_and_s12_overshoot`: `PROMOTE`** — `D^* = Σ^{1/4}|W|^{-1/2}` beats `Σ^{1/4}` on **`27/27`** `(model × quantizer × rotation)` cells across all `63` real `Qwen3-14B / Gemma-4-26B-A4B-it / Gemma-4-31B-it` projections (`-20.7%..-44.2%` L2 vs `Id`); `Σ^{1/2}` (`s12_u64`) overshoots `Σ^{1/4}` **`9/9`**; R5 wrong-inverse collapses **`9/9`** (`0.685–0.764` L2 / `2.52–3.40 dB`).
- **`G2_had163_vs_u64_block_split`: `FALSIFIED`** (honest) — `U_64` beats `Had.16.3` on **`3/3`** models on `NVFP4_g64` & `INT4_g64`, **and also on `3/3` models on `NVFP4_g16`** (`D^*+U_64 < D^*+Id < D^*+Had.16.3`), empirically confirming `EXP-SIGMA-QUARTER`'s inter-block scale-cancellation law (`PhiBlock16(sb, ub) = const`) on real LLM inter-block activation heterogeneity.
- **`G3_cal_frozen_selector`: `PROMOTE`** — Calibration-frozen per-projection selector (`cal_prompts` only, SHA-256 disjoint from `eval_prompts`) beats **both `Id` (`189/189` unanimous wins across all `3` quantizers)** and **fixed `S14+U_64` (`171/189` wins)** on `3/3` models × `NVFP4_g16` & `NVFP4_g64` (`6/6` cells).
- **`G4_l2_gate_dipole_and_controls`: `PROMOTE`** — On `@43therean`'s PR `#4` dipole (`Qwen3-14B L2_gate_proj NVFP4_g16`), selector autonomously picks **`s14_id`** (exact oracle match), reaching **`43.62 dB`** (`0.006589` L2: **`+5.77 dB`** vs `S14+U_64`, **`+5.91 dB`** vs `Id`, **`+12.02 dB`** vs Round 04's `31.60 dB` ZCA+U_64 collapse); `100`-permutation shuffled null degrades on **`8/8`** non-degenerate cells; oracle upper bound `<= cal_selected` on **`9/9`** cells (`174/189 = 92.1%` exact agreement, generalization gap `<= 0.000041`).
- **`G5_triton_fp32_exact_parity`: `FALSIFIED`** (honest edge clause) — All **`6/6`** FP32-exact (`input_precision="ieee"`) checks pass `<= 1e-5` (`Had.16.3` **`0.0` exact**, `U_64` **`1.91e-6`**, roundtrip `<= 1.97e-6`) with exact **`0.0` BF16 orthogonality**; `had163_bf16io_vs_f32_max_abs_err = 0.021408` misses `0.020000` by `0.001408` (`1` BF16 ULP on Gaussian tail).
- **`G6_thue_morse_fused_speedup`: `FALSIFIED`** (honest edge clause) — Under exact Thue-Morse `ABBABAAB` co-timing (`linear_diff = 0`, `quadratic_diff = 0`), all `4` geomean speedups clear `>= 1.25x` (`f32_dstar_u64` **`3.1712x`**, `f32_dstar_had163` **`3.1014x`**, `bf16_dstar_u64` **`1.3884x`**, `bf16_dstar_had163` **`1.3835x`**; `8192x14336` **`2,128.58 GB/s`** BF16 / **`2,393.98 GB/s`** FP32), while L2-resident `2048x5120` (`20.97 MB < 50 MB` H200 L2) BF16 hits `0.9758x < 1.0x`.
- **`G7_steady_nvml_and_budget`: `PROMOTE`** — **`32/32`** steady `20 Hz` NVML records pass (`n = 37..40`, `0` poll/throttle failures, `419–699 W`), fused `tok/J` ratio **`1.75x–2.09x`** (BF16) / **`3.55x–4.18x`** (FP32) (`1.9034x` / `4.1781x` on `8192x14336`), teardown `32.00 MiB < 50 MiB`, `$0.2326 <= $2.00`, `184.48 s <= 1,200 s`.

## 2. Verification, Mutation & Audit-Check Receipts
- **`aletheia mutate --max-mutants 0` (`verify.py`):** **`176/176` (`100.0%`) killed, `0` survived**, `null_mutant: passed`, `truncated: False`.
- **`3x -I -B` Bit-Identical Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, single-thread BLAS):**
  - `verify.py`: `e7ce248d8ca3f078eae92fbe431476c6198477fe7d316282d95125cc653518fa` (`3/3` identical, `max_rss_kb = 33,376`)
  - `verify.py --test` (`24/24` R5 negative controls): `479d96d4b6c2dd7794f739bccba3b7bd5479a85532113faa28b1fe791cb451b1` (`3/3` identical)
  - `test_round5.py` (`8/8` tests): `f64873743ec3a4718212c70a6ef3f5d1f4f1c51964fafecd698656f799b5c54d` (`3/3` identical)
- **`pytest -p no:cacheprovider -q test_round5.py`:** **`8/8 PASS`**, `PYCACHE = 0`, `WEIGHTS = 0`.
- **`modal_round5_h200.py --cpu-selftest`:** **`PASS`** (`local_gpu_used = False`, `2.141 s`).
- **`scripts/check_submission_readiness.py`:** **`PASS`** (`132` files, `0` errors).
- **`aletheia audit-check` (`--safety-scan --include-host-hygiene --prereg-check --plan-commit 2c7a0dcc... --data-commit 711ccc1e... --scripts verify.py test_round5.py`):** **`PASS`** (`0` findings, `r4 = 2/2`, `prereg_check = true`, `crlf = 0`, `pycache = 0`, `leaks = 0`, `bare_assert = 0`).

## 3. Artifact SHA-256 Manifest (`experiments/round_05_sigma_quarter_selector/`)
| File | SHA-256 |
|---|---|
| `PREREGISTRATION.md` | `11ca81691611acaa30969982c27b6897b28960924d1f631cbf149492c83289ad` |
| `modal_round5_h200.py` | `0ce1b3d28fdfd56ae626178cca58130203678d44e99d3b006846261a362c9656` |
| `round5_modal_raw.json` | `e7ecaba5daa11f507b2b15442508f7fb4d8a48907141f4aa29d38b2c31f93727` |
| `results.json` | `d3469142534fe8566585b20592aa2123a25ac730db3bbe752a908ee1e3ed9ba7` |
| `REPORT.md` | `6209afb9e183eb4dd6bf82a66ae895df96bae2b8563b9d01275daebbec5c351c` |
| `verify.py` | `fcee871b3006575bbe55f12d65806f3746708ae8e144b4910843974565172830` |
| `test_round5.py` | `5581b44e2dd847a93e793a354b8f0816b84d186dd227a994f51fdcc0bf593b93` |

## 4. Mandatory Energy Variance Disclaimer
> *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
