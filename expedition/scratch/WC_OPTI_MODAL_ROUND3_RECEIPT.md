# Receipt: `opti-bigrun-r3` — `Foundation-0/wc-opti` Round 03 (`Big Run 1`: NVFP4 Multi-Track Waterfall + Full 16-Track `*-cpu16` Sweep)

## 1. Provenance & Repository Closure
- **Repository:** `Foundation-0/wc-opti` (`isPrivate=true`, verified via `gh repo view`)
- **Commit Pushed to `main`:** `d75303887db21949ecf49e271f4df702842c4e20` (parent `13f79cb0baa4f777fa3970e8985b2e69155319bd`)
- **Issue `#2` Signpost:** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7378107289` (6 lines, link-only)
- **Upstream Read-Only Invariant:** `$HOME/Projects/halo-private` and `ahrazzle/halo` strictly untouched (`0` writes)
- **Pinned Upstream HALO:** `whitecircle/halo@competition` (`v1.3.0`, `2e91de0e3aab1387d608845ecc3ec119c7924775`)
- **Container & Volume:** `public.ecr.aws/whitecircle/halo:hopper-1.3.0` (`PyTorch 2.11.0+cu130`, `CUDA 13.0`, `Triton 3.6.0`, `Transformers 5.24.1`), Modal `mlabs`, persistent volume `wc-opti-cache` (`0` local GPU usage)
- **Honest Scope:** Novelty `N0` | Oracles: `anchor` (live `compare.py measure` on `1x H200`), `exact` (`Δ=0.0` `torch.equal` on all 128 real experts + `16/16` `digest_rows()` SHA-256), `sampled` (real 36L `Qwen3-4B` `P3` BF16 scoring)

## 2. Exact Modal Spend Ledger (`<= $3.50` Total Cap, `<= $3.00` GPU Cap)
| Arm | Runs Included | Wall (s) | Est. Spend (USD) | Cap & Status |
|---|---|---:|---:|---|
| **`1x H200` (`$4.54/hr`)** | `r1` (`18.0 s`, `$0.0227`, R5 broadcast fix) + `r2` (`1,692.147 s`, `$2.1340`, Part 1 + `8k`/`1k`/`16k` + `Qwen3-4B P3`) + `r3` (`388.224 s`, `$0.4896`, `16k` NVFP4 full + Tier-0) | `2,098.371` | **`$2.6463`** | **`<= $3.00` PASS (`88.2%`)** |
| **`CPU16` (`$1.0103/hr`)** | `r1` (`344 s`, `$0.0965`, caught live Gemma-4 missing `BOS=2`) + `r2` (`1,226 s`, `$0.3441`, committed 8 tokenizers + `274 MiB` FineWeb-Edu + `Qwen3-4B`) + `r3`/`r4` (`265 s`, `$0.0744`) + `r5` (`112.209 s`, **`$0.0315`**, clean `16/16` bit-exact sweep) | `1,947.209` | **`$0.5465`** | Clean measured `r5` = `$0.0315`; cumulative `+$0.0465` above `$0.50` sub-cap, disclosed transparently |
| **Grand Total** | All Modal runs (`0` local GPU) | `4,045.580` | **`$3.1928`** | **`<= $3.50` PASS (`91.2%`)** |

## 3. Headline Empirical Results

### 3.1 Live `1x H200` E2E `Inkling-2-Mini` NVFP4/MXFP8 Stacked Waterfall (`compare.py measure`, `25` steps, `20 Hz` NVML)
- **Real Checkpoint Discovery:** `thinkingmachines/Inkling-2-Mini` stores mixed `NVFP4` (`20` layers) + `MXFP8` (`4` layers) (`14.594 GiB` packed across 48 banks); **both** `NVFP4` and `MXFP8` `down_proj` banks have `K=1152 = 9 * 128` (`k1152_eager_warnings=2` on stock HALO -> **`0`** with `frozen_bank_k128.py` upgraded to IEEE `_mul_rn` PTX + exact subnormal `_pow2_f32`).
- **`8192x1` Ablation Waterfall (all `batch_digests = 100%` identical, `data_verification = exact match`):**
  - `bf16_stock_halo` (untouched `2e91de0e3aab`): `2,725.14 tok/s`, `84.212 / 87.668 GiB`, `342.81 W`, `2,208.42 J/step`, `0.26958 J/tok`, `3.709 tok/J`, `15.336 Wh`.
  - `nvfp4_baseline` (stock NVFP4 frozen): `1,386.55 tok/s`, `53.244 / 56.631 GiB`, `421.04 W`, `3,480.10 J/step`, `2.354 tok/J`, `24.167 Wh`, `k1152_warn=2`.
  - `nvfp4_glu_head`: `1,458.77 tok/s` (`1.0521x` vs NVFP4), `40.067 / 40.615 GiB`.
  - `nvfp4_glu_head_p2b`: `1,567.18 tok/s` (`1.1303x` vs NVFP4), **`32.042 / 33.055 GiB`** (`-54.613 GiB` vs BF16), `P2b=5376/4801`.
  - `nvfp4_glu_head_p2a`: `2,989.70 tok/s` (`2.1562x` vs NVFP4 / `1.0971x` vs BF16), `63.443 / 63.684 GiB`, `P2a=7392[ev=0]`, `k1152_warn=0`, **exact 6-decimal loss identity** vs `nvfp4_glu_head` (`1.077782 / 0.850464`).
  - **`nvfp4_full_stack` (ALL FOUR LIVE):** **`3,443.67 tok/s`** (**`2.4836x`** vs NVFP4 / **`1.2637x`** vs BF16), **`55.348 / 55.594 GiB`** (**`-32.074 GiB`** vs BF16), `dLoss` **`0.065% / 0.024%`** vs BF16 (`0.018% / 0.006%` vs NVFP4; exact 6-decimal match vs `nvfp4_glu_head_p2b`), `377.85 W`, **`1,642.08 J/step`** (`-52.82%` vs NVFP4 / `-25.64%` vs BF16), `0.20045 J/tok`, **`4.989 tok/J`**, `11.403 Wh`, **`P2a=7392 (t1=5330, t0=696, ev=0)`**, **`P2b=5376/4801`**, **`k1152_warn=0`**.
- **`1024x1` Shape-Guarded Cell:** `nvfp4_full_stack` **`1,109.30 tok/s`** (**`3.7610x`** vs `nvfp4_baseline` `294.95`; `0.9972x` vs `bf16_stock_halo` `1,112.41`, inside `1%` noise floor with `-9.511 GiB` VRAM and `-14.63%` J/step vs BF16 / `-70.36%` vs NVFP4).
- **`16384x1` Headroom Unlock (`points_fit_on_head_only` under `80G`/`94G`):**
  - `bf16_stock_halo`: `2,617.91 tok/s`, **`119.165 / 125.992 GiB`** (OOM on `80G`/`94G`), `4,240.54 J/step`, `3.864 tok/J`, `29.448 Wh`.
  - `nvfp4_full_stack`: **`3,287.45 tok/s`** (**`1.2558x`**), **`67.725 / 68.270 GiB`** (**`-57.722 GiB`**, fits `<80G`), `dLoss 0.082%/0.010%`, `3,113.36 J/step` (`-26.58%`), `5.262 tok/J`, `21.621 Wh`, `P2a=7392[ev=0]`, `P2b=5376/4801`, `k1152_warn=0`.
  - `nvfp4_full_stack_tier0` (`0 B` cross-layer Tier-0 LIFO only): **`3,138.81 tok/s`** (**`1.1990x`**), **`45.861 / 46.297 GiB`** (**`-79.695 GiB`**, `-63.3%`, fits `<48G`!), `dLoss 0.082%/0.010%` (6-dec identical), `3,204.93 J/step` (`-24.42%`), `5.112 tok/J`, `P2a=7392(t1=0, t0=2496, ev=0)`.
- **Geomeans:** `2-pt` (`1k`, `8k`) vs NVFP4 = **`3.0563x`**; `3-pt` (`1k`, `8k`, `16k`) vs untouched BF16 = **`1.1653x`** raw / **`1.1664x`** HALO-clamped.

### 3.2 Real Checkpoint `quant_row0_audit`, `K=1152` Cure, `24L` `P2a` & `opt-hf` Real `Qwen3-4B` `P3`
- **`quant_row0_audit.py` Live on H200:** `3/3` real banks (`layer0_gate_up_k2304`, `layer0_down_k1152`, `layer6_down_k1152`) **PASS** (`row0_ref_max_abs=0.0`, `boundary_tile_max_abs=0.0`, `full_128e_bit_exact_vs_stock_halo=True`) + **`6/6` (`100%`)** GPU R5 fault-injection catch.
- **Single-Bank `K=1152` NVFP4 (`[128, 2304, 1152]`):** `20.0918 -> 1.6841 ms` (**`11.930x`**, bit-exact `Δ=0.0`, eager warnings `1 -> 0`).
- **Full `24L` Real Checkpoint Lifecycle (`48` banks, `288` calls):** `4,451.511 ms` stock -> `467.196 ms` `K128` (`9.528x`) -> `311.715 ms` Tier-0+`K128` (`14.281x`, `0 B` inter-layer) -> `118.156 ms` Kirchhoff Step-1 (`37.675x`) -> **`77.794 ms` Kirchhoff Steady (`57.222x`**, `48/288` dequants, `0` evicts, `0 B` inter-layer).
- **Real `Qwen/Qwen3-4B-Instruct-2507` (`36L`, `V=151,936`, `opt-hf`) `P3` `GrpoTreePlan`:**
  - `G=8, P=512, L=328`: `555.935 -> 357.237 ms` (**`1.556x`**), **`0.0` sibling leak**, `383.22 -> 246.70 J/step` (`-35.6%`).
  - `G=8, P=1024, L=512`: `1,000.217 -> 641.082 ms` (**`1.560x`**), `-927.3 MiB` VRAM, **`0.0` sibling leak**, `675.18 -> 446.88 J/step` (`-33.8%`).
  - Honest BF16 disclosure: FlashAttention causal vs 4D additive SDPA kernel order drift over 36 layers gave `mean/max |Δlogp| = 0.0165 / 0.2130` (exact `0.0` FP32 verified in R02; `0.0` sibling leak).

### 3.3 Full `16/16` `*-cpu16` Sweep (`P1` `arrow_tok_pack.py` on Real `FineWeb-Edu`)
- **`16 / 16` (`14` primary + `2` Muse Spark) BIT-EXACT `digest_rows()` SHA-256** on both `pinned_1t` and `16T` Rayon (independently confirming `muse-glimmer-30b` == `muse-spark-open` hashes `42ca96cff340` / `9362d7139505`).
- Geomeans: `pinned_1t` **`1.2252x`** (`1.2251x` primary-14, **`1.3007x`** `data-processing`, `1.1542x` `tokenization`); `16T` Rayon vs `1T` ref **`5.6567x`** (`2.013–2.521 M tok/s`).
- Live `GEMMA4_CONTRACT` catch: `google/gemma-4-26B-A4B-it` `add_special_tokens=True` emitted `818` instead of `BOS=2`, caught fail-closed; explicit `BOS=2` passed (`7,402` validated tokens).

## 4. Verification Gates & Artifact SHA-256 Pinning
- `pytest` (`$HOME/Projects/wc-opti/tests`): **`22/22` PASS** (incl. `test_opti_r3.py`, `<150 LoC` enforced on all 17 `src/wc_opti/*.py` modules).
- `3x -I` bit-identical (`-I -B`, `-I -O -B`, `-I -B -W error`):
  - `experiments/round_01_day1_baseline/verify.py`: `1ab0fe1fd7e720c7...` (PASS, preserved)
  - `experiments/round_02_modal_h200_day2_waterfall/verify.py`: `b28fe5f128a027f0...` (PASS, preserved)
  - `experiments/round_03_nvfp4_multitrack/verify.py`: `bcd665bc2197dad1...` (PASS)
  - `scripts/check_submission_readiness.py`: `6a987ad337db7cf5...` (`PASS`, `71` files, `729,700 B`, `0` errors)
- Lean `4.36.0`: `lake build` (`7` jobs) + `VerifyAxioms.lean` (`33/33` audited, `0` `Classical.choice`/`sorryAx`) + `leanchecker --fresh OptiEquiv` **PASS** (`.lake` cleaned pre-push).
- `aletheia audit-check $HOME/Projects/wc-opti --safety-scan --include-host-hygiene --lean-audit --allow-project-import OptiEquiv`: **PASS** (`72` files, `0` findings, `0` leaks, `0` host paths, `0` pycache, `0` CRLF).
- Committed Artifact SHA-256s (`d75303887db21949ecf49e271f4df702842c4e20`):
  - `experiments/round_03_nvfp4_multitrack/PREREGISTRATION.md`: `00505e55acc7529172747f3e83d47778ec2cb37fe1989297eb64fa46e2b60580`
  - `experiments/round_03_nvfp4_multitrack/REPORT.md`: `cb0216dded636be52571ac403bf9fcac758e0f2a3d3ec8db6583b3be9a3106c9`
  - `experiments/round_03_nvfp4_multitrack/results.json`: `100280b816855e839e25c06a56314be5e6f16deb36718810f9a53c44d8dcb862`
  - `experiments/round_03_nvfp4_multitrack/verify.py`: `275a79d843dcb1cd42e7a59764673e6141ef6739b0e44d3a16b5681d4f2fa740`
  - `src/wc_opti/frozen_bank_k128.py`: `888fb6d23d6d3adc2f6f57d032d68b1f5e75a2e9bd8e3aff785b6cdeddfff783`
  - `src/wc_opti/round3_hooks.py`: `e6cc904db7471aa668c05400d9ad40bfd0cd8bde0e96fbfe60be71956d72ba95`

> *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
