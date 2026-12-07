# Receipt: `EXP-TI-SCALE-01` — `14B–31B` Transverse Interpretability Scale-Up (`ti-scale-h200`)

- **Preregistration:** `$HOME/Projects/expedition/verification/prereg/PREREG_EXP_TI_SCALE_01.json` (`sha256:17a7d806e72a7bdc290a636379aa83c46354a106a716fb5440374912587dda31`)
- **Repository & Local Branch:** `$HOME/Projects/transverse-interp` (`isPrivate=false`), local branch **`feat/exp-ti-scale-01`** @ `ad2120cc3c7b0bd9cb54760ce0f23253042b4f14` (`main` untouched @ `2f9a51f3cddbf4918257ec9f92c6beee84c6363c`; **NOT pushed**, **0 PRs opened**, **0 edits** to PR `#6`, Issue `#2`, or `wc-spec`).
- **Overall Verdict (`Law 4: N0`):** **`MIXED_PARTIAL_FALSIFICATION_AT_SCALE`** (`1/3` preregistered kill gates promoted, `2/3` honestly falsified at scale, `engineering_integrity_passed=True`, zero waivers/spin).
- **Verdict Payload SHA-256:** `sha256:27cfc9fc658ecc11015724eb1fe1d4dc6c9a31d39419b3c8562c70c12aa00468`
- **Compute & Spend (`<= $2.50` prereg / `<= $3.00` cap):**
  - Provider: Modal `mlabs` `1x NVIDIA H200 141GB` (`$4.54/hr`), mounting persistent volume **`wc-spec-scale-cache` READ-ONLY** (`HF_HUB_OFFLINE=1`, `TRANSFORMERS_OFFLINE=1`, **`$0` weight re-download**).
  - Live Completed Run (`ap-2ydn6jI1Z0HobriyHhyRdm`): `839.2s` GPU container wall (`850.6s` client wall) = **`$1.0584`**.
  - Prior Aborted Attempt (`ap-ZM3yjfCIMDuIousLd5lI4h`, hit `AmbiguousGlobalPerLayerAttributeError` on heterogeneous `Gemma4TextConfig.num_key_value_heads` after `Qwen3-14B`): `~215s` GPU wall = **`~$0.2711`**.
  - **Total Cumulative Modal Spend:** **`~$1.33`** (well below both `$2.50` prereg cap and `$3.00` hard cap). Local GPU usage: `0` (`CUDA_VISIBLE_DEVICES=""`).
- **Real 20 Hz NVML Telemetry (`telemetry_complete=True`):**
  - `gpu_name = NVIDIA H200`, `nvml_avg_power_w = 284.42 W`, `energy_wh_run = 66.3008 Wh` (`238,682.8 J`), `peak_temp_c = 59.0 C`, `max_mem_used_gib = 106.25 GiB`, `poll_fail = 0`, `thr_fail = 0`.
  - *Disclaimer:* Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

---

## 1. Preregistered Kill-Gate Table (Zero Waivers, Zero Spin)

| Kill Gate | Status | Preregistered Criterion | Measured Evidence (`14B / 26B-A4B / 31B`) |
| :--- | :---: | :--- | :--- |
| **Kill Gate 1 (`W_white` Alignment)** | **`PROMOTE`** | `W_white` closes `>= 50%` of `sR -> W_lin` NMSE gap across `14B <-> 26B/31B`, shuffled null `<= 5%`, beats random-orth nulls | **4-pair cross-family mean closure = `90.85%`** (`min = 88.34%`: `88.34% / 93.53% / 88.43% / 93.08%`; unit `s_w=1`: `91.02%–93.98%`); shuffled-token null `<= -58.90%` (`<= 5%`); `W_white` beats `RandOrth` & `RandWhite` `4/4` |
| **Kill Gate 2 (Gemma-4 Henrici KV Cliff)** | **`FALSIFIED_AT_SCALE`** | `Gemma-4-26B-A4B-it` & `Gemma-4-31B-it` show `>= 2.0x` Henrici non-normality drop across KV-sharing boundary | **Both models have `0` KV-shared layers (`num_kv_shared_layers=0`, `PLE=0`)** — architecturally falsifying E2B `L15` KV-sharing extrapolation! Even on E2B-equivalent fractional split (`15/35`), early/late ratios are `0.95x` (`p=0.5957`, `26B-A4B`) and `0.89x` (`p=0.7486`, `31B`) |
| **Kill Gate 3 (`PolymerLean` `Had.16.3` vs `Block-H4`)** | **`FALSIFIED_AT_SCALE`** | `Had.16.3` beats `Block-H4` `cr_peak_rel_drop` on `14B–31B` (`>= 2/3` models + lower mean) | **`1/3` strict wins** on clipped `cr_peak_rel_drop` (`mean 0.0361 vs 0.0403`; `14B` `0.0000` tie, `26B-A4B` `0.0000` tie, `31B` `0.1083 < 0.1208`, `RandOrth16` `0.0000`). Secondary diagnostics: `Had.16.3` beats `Block-H4` **`3/3`** on covariance spectral-norm drift (`-14% / -35% / -31%`), **`3/3`** on weight SQNR (`20.27–20.28 vs 20.21–20.22 dB`), **`3/3`** on unclipped `abs_err`, and **`3/3`** on `r_subspace_overlap`, while `Block-H4` beats `Had.16.3` on active hex warp at `31B` (`0.0416 vs 0.1631` over `78` active harmonics) |

---

## 2. Key Quantitative Results (`Train=6952`, `Val=1721`, `Test=3381` 3-Way Aligned Tokens, `0` Leaks)

### 2.1 Architecture, Spectrum (`PR`, `kappa_64`), & Exact Single-Layer Autograd Henrici

| Model | Layers | Hidden | MoE | KV-Shared | Mean `PR` | Median `kappa_64` | Mean Henrici (IOI / Prose) | E2B-Frac Ratio (`p`) | Sliding vs Full Henrici (`p`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Qwen/Qwen3-14B` | `40` | `5120` | `False` | `0` | `12.59` | `87,197.0` | `0.1320` / `0.1343` | `0.44x` (`0.9525`) | `N/A` (all full) |
| `google/gemma-4-26B-A4B-it` | `30` | `2816` | `True` (`128` exp) | `0` | `33.90` | `54.8` | `0.3481` / `0.3463` | `0.95x` (`0.5957`) | `0.84x` (`0.6982`, `25` vs `5`) |
| `google/gemma-4-31B-it` | `60` | `5376` | `False` | `0` | `49.34` | `49.6` | `0.3404` / `0.3407` | `0.89x` (`0.7486`) | **`1.59x`** (`0.0365`, `50` vs `10`) |

### 2.2 Cross-Family & Intra-Family Alignment (`12` Matched Depths, Exact FP64)

| Ordered Pair | `sR` $R^2$ | `W_white` $R^2$ | `W_lin` $R^2$ | `RandOrth` $R^2$ | `RandWhite` $R^2$ | `W_white` Closure | `Unit` Closure | `Shuffled` Null | Von Neumann Ceil |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `qwen3_14b_to_gemma4_26b` | `0.0139` | `0.3369` | `0.3795` | `-0.0867` | `-0.2719` | **`88.34%`** | `91.02%` | `-71.92%` | `0.3689` |
| `gemma4_26b_to_qwen3_14b` | `0.0021` | `0.6728` | `0.7192` | `-0.1380` | `-0.4515` | **`93.53%`** | `93.98%` | `-58.90%` | `0.3689` |
| `qwen3_14b_to_gemma4_31b` | `-0.0011` | `0.3407` | `0.3854` | `-0.1506` | `-0.2818` | **`88.43%`** | `93.91%` | `-82.62%` | `0.3428` |
| `gemma4_31b_to_qwen3_14b` | `0.0063` | `0.7072` | `0.7593` | `-0.1405` | `-0.7617` | **`93.08%`** | `93.38%` | `-88.55%` | `0.3428` |
| `gemma4_26b_to_gemma4_31b` | `0.1052` | `0.2809` | `0.3852` | `-0.5816` | `-0.2427` | **`62.75%`** | `65.43%` | `-159.02%` | `0.9712` |
| `gemma4_31b_to_gemma4_26b` | `0.1501` | `0.2264` | `0.3964` | `-0.3148` | `-0.5517` | **`31.01%`** | `32.12%` | `-291.19%` | `0.9712` |

### 2.3 `PolymerLean` (`4.50 bpw`, `g=32`), BF16 Cast-Error Probe, & Gemma-4 `512.0` RoPE

- **`PolymerLean` (`c -> r` + Spectral Drift + Hex Harmonics):**
  - `Qwen3-14B` (`BF16 V_r max=0.5015@L39`): `Had.16.3` (`peak_drop=0.0000`, `abs_err=0.0265`, `r=0.9992`, `cov_spec=0.5301`, `SQNR=20.28 dB`, `hex_warp=0.0881` over `14` active) vs `Block-H4` (`0.0000`, `0.0594`, `0.9978`, `0.6179`, `20.22 dB`, `0.0436`) vs `RandOrth16` (`0.0000`, `0.0535`, `0.9982`, `0.5119`, `20.23 dB`, `0.0942`).
  - `Gemma-4-26B-A4B-it` (`BF16 V_r max=0.2566@L9`): `Had.16.3` (`0.0000`, `abs_err=0.0128`, `r=0.9834`, `cov_spec=0.5972`, `SQNR=20.27 dB`, `hex_warp=0.0387` over `16` active) vs `Block-H4` (`0.0000`, `0.0340`, `0.8957`, `0.9148`, `20.22 dB`, `0.1456`) vs `RandOrth16` (`0.0000`, `0.0048`, `0.9141`, `0.4951`, `20.24 dB`, `0.0800`).
  - `Gemma-4-31B-it` (`BF16 V_r max=0.3043@L59`): `Had.16.3` (`peak_drop=0.1083`, `r=0.9952`, `cov_spec=0.3480`, `SQNR=20.28 dB`, `hex_warp=0.1631` over `78` active) vs `Block-H4` (`0.1208`, `0.9971`, `0.5048`, `20.21 dB`, `0.0416`) vs `RandOrth16` (`0.0000`, `abs_err=0.0903`, `0.9895`, `0.4380`, `20.23 dB`, `0.0672`).
- **Cheap `<1s` Unnormalized `H_4`/`H_16`/`Had.16.3` vs Normalized `H_8` BF16 Cast-Error Probe:**
  - Matrix orthogonality error `||Q Q^T - I||_F` in BF16: **`0.00000000`** for `H4_unnorm`, `H4_norm`, `H16_unnorm`, `H16_norm`, `Had163_unnorm`, `Had163_norm`, `H8_unnorm` vs **`0.00060422`** (`max_entry=0.00003777`) for `H8_norm` (`H_8 / sqrt(8)`).
  - On real `gemma4_26b_L15_act` BF16 tensors: `H8_norm` incurs `2.14e-4` pure representation-cast relative L2 bias (`0.000000` for `H4`/`H16`/`Had163`/`H8_unnorm`), raising full BF16 round-trip error from `0.001497` (`H8_unnorm`) / `0.001534` (`Had163_norm`) to `0.001688` (`+12.8%`).
- **Gemma-4 `512.0` Proportional RoPE Parity:** Verified exact (`head_dim_full=512`, `partial_rotary_factor=0.25`, `rope_theta=1e6`, `max_abs_err=4.300e-08 <= 1e-6`, `parity_ok=True`) on both `26B-A4B-it` and `31B-it`.

---

## 3. Artifacts, SHA-256 Digests, & Verification Gates

| File (`$HOME/Projects/transverse-interp/scale-14b-31b/`) | SHA-256 |
| :--- | :--- |
| `run_modal_scale.py` | `5563c018bca70eb5e47502ec1171540ba9a1b63dc3d55c913ea3fa7841d8c225` |
| `verify_scale.py` | `9a4b5676a873e708b1ceafd2b1b3390a92dd15d5f4ac56bee3c1c53fc775475e` |
| `results.json` | `c3271f8c056ddc84effa47a8d961987fbf0b76643b6c84c900e3d7f2e9a69c65` |
| `REPORT.md` | `6cc80138e3a1fee07cdd76c8b8c9ef36867cbcb84bab981b92dcc25b5c738461` |
| `SHA256SUMS` | `0f09e7e17d0cfd2f316f5d0b4eeac4c36b39e0cfae38db7792f8388eb870a758` |

- **Verification Gates Passed:**
  - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) pure-stdlib `verify_scale.py --check --test`: **PASS (bit-identical, `16/16` R5 negative controls, `4/4` `SHA256SUMS`, exact `render_report` parity)**.
  - `3x -I` venv `verify_scale.py --check --test --cpu-preflight --with-torch`: **PASS (bit-identical)**.
  - `tests/test_repo_hygiene.py`: **PASS (`0` failures across `116` files)**.
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/transverse-interp --safety-scan`: **PASS (`0` findings, `0` leaks, `0` internal IDs, `0` host paths, `0` bare asserts, `0` pycache across `116` files)**.
- **Forward Unlocks (`Law 4: N0`):**
  1. `W_white` holds powerfully at `14B–31B` (`90.85%` cross-family closure vs `sR ~ 0.005`) specifically because `Qwen3-14B` (`kappa_64=87,197`) vs `Gemma-4-26B/31B` (`kappa_64~50`) has `~1,600x` conditioning asymmetry — motivating `W_white` cross-architecture SAE / adapter transfer (`EXP-P387-TI-SAE-GAUGE`).
  2. Falsification of E2B's KV-sharing cliff at `26B-A4B`/`31B` (`0` KV-shared layers) surfaces a clean architectural boundary: layer-conditioning policies derived from edge KV-shared models (`E2B`/`E4B`) MUST NOT be extrapolated blindly to `26B-A4B`/`31B`, whereas `31B` reveals a `1.59x` (`p=0.0365`) `sliding_attention > full_attention` Henrici gap worth probing.
  3. Ready for independent external audit on local branch `feat/exp-ti-scale-01` before any push to `main` or PR.
