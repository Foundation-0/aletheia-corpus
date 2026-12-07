# Track S195 (`EXP-Q91`, PI `SOP-12`) Stage-1 Report: Mathematical Invariants of Natural Biosonar & Bioacoustic Waveforms

- **Overall Stage-1 Disposition**: `STAGE1_COMPLETE_VERIFIED`
- **Deterministic Verdict SHA-256**: `d6f7eee3de2b89358db2fd3ffb879614118bc45899e4c3941d1559e673cf4cf5`
- **PREREG SHA-256**: `4bdf526848c9f9618e2f6d03c42e29000a569ebee7fa7f3fcaee179a91fa9fab`
- **Execution & Resource Hygiene**: CPU-only (`CUDA_VISIBLE_DEVICES=""`), `0` PyTorch, `0` Claude, `VmHWM=1050.43 MiB < 1536.0 MiB`, `elapsed=225.79 s`, `syndrome_errors=0`, `oob_groups=0`

## 1. Public Empirical Dataset & Honest Licensing (`DBD-research-group/beans_watkins`)

- **Dataset**: `DBD-research-group/beans_watkins` (`private=False`, `gated=False`, DOI `10.1121/2.0000358`, metadata cross-check `ivangtorre/watkins-marine-mammal-full-cuts` `private=false`).
- **License / Provenance**: Original Watkins Marine Mammal Sound Database recordings and metadata remain intellectual property of respective authors and Woods Hole Oceanographic Institution (WHOI-92-31, Sayigh et al. 2016); redistributed on Hugging Face under BEANS split protocol for non-commercial/research benchmarking.
- **Disjoint Splits**: `cal` (`valid`, `339` clips, SHA-256 `cee89108115c87b3...`) vs `held_out_eval` (`test`, `339` clips: `248` odontocete across `20` species + `54` mysticete + `37` pinniped, SHA-256 `c9b59fa28194a22e...`).
- **WAV Header Sample Rates (`held_out_eval`)**: `600..166600 Hz` (`28` distinct rates).

## 2. Kill-Gate Summary

| Kill Gate | Scope / Criterion | Key Measurement | Verdict |
|---|---|---|---|
| **`KG-SONAR-1`** | `>= 3/5` dimensionless invariants beat `M=20` matched `IAAFT` (`p < 0.01`, `N=248` held-out odontocetes) | `4/5` beat `IAAFT` at `p < 0.01` (`I1_slepian_2wt_conc, I2_hfm_cqt_vs_stft, I3_ici_burst_B, I5_cross_pac_mod`) | **`PASS`** |
| **`KG-SONAR-2`** | Exact `4.0 bpw` `A_16` (`d=16,64`) crossover + localized `Op C` `>= +1.5 dB` over `Op B` (`H_64`/`Had.16.3`) + `U-1 ActGram-EF` | KV-trajectory `Op C` gain `+2.959 dB` over `H_64` (`0` syn, `0` OOB) | **`PASS`** |
| **`KG-SONAR-3`** | Closed-loop `ICI` Echo-Lock vs Uniform & Single-Threshold at `K~2.0` (both wins & obstructions) | Partial-probe clustered burst MSE cut **`2.38x`** vs SingleThresh; clean/blind-skip obstructions documented | **`PASS`** |
| **`KG-SONAR-4`** | Pure-`Z/Q` (`0` floats) `SOP-16` al-Fārābī / Ibn al-Haytham / `Kozyrev-Haar` / `Had.16.3` + R5 controls | `2,048` codewords (`A_4=140`), `6/6` al-Fārābī ratios outside `12-TET`, GRIN drift `0` vs spherical `3/8`, `4` R5 kills | **`PASS`** |

## 3. `KG-SONAR-1`: Held-Out Odontocete Waveforms vs `M=20` Matched `IAAFT` & Cross-Clade Controls

| Invariant | Obs Mean | IAAFT Mean | Paired Diff | Cohen `d` | Pos / N | Perm `p` (vs IAAFT) | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| `I1_slepian_2wt_conc` | `0.71476` | `0.63487` | `+0.07989` | `+0.848` | `217/248` | `0.000100` | `BEAT_IAAFT` |
| `I2_hfm_cqt_vs_stft` | `1.66868` | `1.33739` | `+0.33129` | `+0.220` | `145/248` | `0.000100` | `BEAT_IAAFT` |
| `I3_ici_burst_B` | `0.19967` | `0.08783` | `+0.11184` | `+0.505` | `172/248` | `0.000100` | `BEAT_IAAFT` |
| `I4_delta2_tau_raw` | `0.09584` | `0.10355` | `-0.00771` | `-0.233` | `115/248` | `0.000500` | `NO_ADV_OVER_IAAFT` |
| `I5_cross_pac_mod` | `0.14480` | `0.06050` | `+0.08429` | `+0.911` | `207/248` | `0.000100` | `BEAT_IAAFT` |

- **Additional Exact Diagnostics (Odontocete `held_out_eval`):**
  - `I3_ici_burst_B` vs **Poisson refractory null**: `obs=0.24189` vs `poisson=-0.07368` (`diff=+0.31557`, `p=0.000100`).
  - `I3_ici_lag1_autocorr` vs **shuffled ICI**: `obs=0.10486` vs `shuf=-0.02660` (`p=0.000100`).
  - `I5_bicoherence` vs **IAAFT**: `obs=0.35573` vs `iaaft=0.17957` (`p=0.000100`).
  - **Cross-Clade Comparison (`p_perm` vs `IAAFT`):** Mysticetes (`N=54`): `I1 diff=+0.06623` (`p=0.00010`), `I5 diff=+0.16064` (`p=0.00010`); Pinnipeds (`N=37`): `I1 diff=+0.11640` (`p=0.00010`), `I5 diff=+0.09359` (`p=0.00010`).
  - **Secondary Stationary Nulls (`AR(16)` / `Pink 1/f` / `White`):** `I1_slepian_2wt_conc` null means: AR16=`0.62992`, Pink=`0.69625`, White=`0.09745` (vs real odontocete `0.71476`).
  - **Honest Structural Obstruction (`I4_delta2_tau_raw`)**: `Track S188` multifractal box concavity `Delta2_tau` on 1D waveforms (`0.09584`) is matched by `IAAFT` (`0.10355`, `p=0.0005`), demonstrating that 1D `Delta2_tau` stems from marginal amplitude kurtosis + PSD (`IAAFT` preserves both!) rather than nonlinear phase coherence.

## 4. `KG-SONAR-2`: Exact `4.0 bpw` `A_16` Operator Crossover & `U-1 ActGram-EF` Composition

### 4.1 Real Held-Out Odontocete Waveforms (`4.0 bpw`, `d=16` & `d=64`, Uniform vs 50/50 Adaptive)

| Operator | `d=16` Unif (dB) | `d=16` Adapt 50/50 (dB) | `d=64` Unif (dB) | `d=64` Adapt 50/50 (dB) |
|---|---:|---:|---:|---:|
| `OpA_Identity` | `17.664` | `19.060` | `17.664` | `19.060` |
| `OpB_Global_Had16_3_and_H64` | `18.307` | `19.342` | `18.550` | `20.440` |
| `OpC_Haar` | `18.286` | `19.353` | `18.212` | `20.590` |
| `OpC_Kozyrev_Haar` | `18.276` | `19.343` | `18.462` | `20.312` |
| `OpC_Daubechies4` | `18.079` | `19.311` | `18.026` | `20.806` |
| `OpC_Slepian_Packet_4x16` | `18.210` | `19.285` | `18.644` | `19.700` |
| `OpC_Slepian_Global_DPSS` | `18.311` | `19.513` | `17.993` | `20.909` |

### 4.2 Controlled Crossover Benchmarks (`SAMPLED`, `d=64`, `4.0 bpw`) & Duty-Cycle Crossover

| Benchmark / Regime | `OpA_Id` (dB) | `OpB_H64` (dB) | `OpC_Haar` (dB) | `OpC_Koz` (dB) | `OpC_DB4` (dB) | `OpC_SlpPkt` (dB) | `OpC_SlpGlb` (dB) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Stationary_HeavyTail_Uniform4bpw_SAMPLED` | `18.605` | `17.918` | `18.042` | `18.130` | `18.088` | `17.849` | `17.917` |
| `Localized_Burst_16of64_Adapt4bpw_SAMPLED` | `20.940` | `17.719` | `20.600` | `18.289` | `19.967` | `20.967` | `18.861` |
| `Narrowband_Whistle_Chirp_Adapt4bpw_SAMPLED` | `16.805` | `20.310` | `19.966` | `20.027` | `20.629` | `18.493` | `21.679` |
| `KV_Sink_SlidingWindow_Echo_Adapt4bpw_SAMPLED` | `21.884` | `17.681` | `18.916` | `18.158` | `19.805` | `20.640` | `19.786` |

| Duty Cycle `alpha` | Active Cols | `OpB_H64` (dB) | `OpC_Haar` (dB) | `OpC_SlpPkt` (dB) | Best `OpC - OpB` (dB) |
|---:|---:|---:|---:|---:|---:|
| `0.0625` | `4` | `18.573` | `21.301` | `20.866` | `+2.728` |
| `0.1250` | `8` | `18.038` | `20.855` | `20.972` | `+2.934` |
| `0.2500` | `16` | `17.675` | `20.690` | `20.970` | `+3.294` |
| `0.5000` | `32` | `17.642` | `19.929` | `21.011` | `+3.368` |
| `1.0000` | `64` | `17.667` | `17.680` | `17.646` | `+0.013` |

- **ActGram-EF (`U-1`) Weighted Output SQNR (`d=64`, `4.0 bpw`):**
  - `Real_Odontocete_Slabs_H_eval`: `OpA_Identity=26.735 dB`, `OpB_Global_Had16_3_and_H64=26.797 dB`, `OpC_Haar=26.241 dB`, `OpC_Kozyrev_Haar=27.268 dB`, `OpC_Slepian_Packet_4x16=26.820 dB`, `OpC_Slepian_Global_DPSS=23.712 dB`
  - `KV_Proj_Weight_on_H_kv_eval_SAMPLED`: `OpA_Identity=17.838 dB`, `OpB_Global_Had16_3_and_H64=23.027 dB`, `OpC_Haar=18.878 dB`, `OpC_Kozyrev_Haar=20.933 dB`, `OpC_Slepian_Packet_4x16=18.006 dB`, `OpC_Slepian_Global_DPSS=22.025 dB`
- **Provable Crossover Condition (`KG-SONAR-2`):**
  1. On **i.i.d. Student-t heavy-tailed slabs** (`Stationary_HeavyTail_Uniform4bpw_SAMPLED`, `alpha=1.0`), `Op A` (`18.605 dB`) slightly exceeds `Op B` (`17.918 dB`), whereas on **real odontocete waveforms** (`+0.64..+0.89 dB` uniform, `+1.38 dB` adaptive `d=64`), **narrowband harmonic contours** (`20.310` vs `16.805 dB`), and **rank-1 sink `ActGram-EF`**, global `Had.16.3`/`H_64` (`Op B`) decisively beats `Op A`.
  2. Under **localized non-stationary bursts (`alpha <= 0.50`) or KV-sink+window trajectories** with 2-regime 50/50 allocation at matched `4.0 bpw`, localized `Op C` (`Slepian-Packet` / `Haar`) beats global `H_64` (`Op B`) by `+2.73..+3.37 dB` (`>= +1.5 dB`; KV-trajectory `+2.959 dB`), collapsing to `+0.013 dB` at stationary `alpha = 1.00`.
  3. Under **rank-1 sink `ActGram-EF` (`U-1`)**, global mixing (`H_64` `23.027 dB`, `Slepian-Global` `22.025 dB`) is required to diffuse sink error (`Op A` `17.838 dB`), whereas block-diagonal `Slepian-Packet` (`18.006 dB`) hits a block-Cholesky obstruction; on real acoustic autocovariance `H_odont`, `Kozyrev-Haar + ActGram-EF` achieves `27.268 dB` vs `H_64` `26.797 dB`.

## 5. `KG-SONAR-3`: Closed-Loop `ICI` Echo-Lock Adaptive Allocation vs Single-Threshold & Uniform

| Regime | `Uniform` Cost / Err (or SQNR) | `SingleThresh` Cost / Err | `EchoLock ICI` Cost / Err | Outcome |
|---|---|---|---|---|
| `Regime_3A_Clean_Isotropic_Obstruction_SAMPLED` | `2.000` / `0.000342` (`P99=0.00293`) | `2.161` / `0.000010` (`P99=0.00003`) | `1.643` / `0.000033` (`P99=0.00007`) | Obstruction verified |
| `Regime_3B_Blind_Skip_Obstruction_SAMPLED` | `2.000` / `0.008634` (`P99=0.07805`) | `1.981` / `0.001246` (`P99=0.00931`) | `1.922` / `0.002422` (`P99=0.07697`) | Obstruction verified |
| `Regime_3B_Partial_Probe_Clustered_Burst_SAMPLED` | `2.000` / `0.008485` (`P99=0.07766`) | `2.155` / `0.001494` (`P99=0.02027`) | `2.021` / `0.000627` (`P99=0.00554`) | EchoLock wins (`2.3x`+ cut) |
| `Regime_3C_Real_Watkins_Odontocete_Predictive_Pursuit` | `2.000` / `5.792 dB` | `1.833` / `6.499 dB` | `1.756` / `5.984 dB` | Exact residual probe optimal (`SingleThresh` leads) |

## 6. `KG-SONAR-4`: `SOP-16` Pure-`Q` Exact Witnesses & R5 Controls

- **Al-Fārābī (*Kitāb al-Mūsīqā al-Kabīr*):** `9/8 * 12/11 = 27/22`, tetrachord `= 4/3`, Pythagorean comma `= 531441/524288 > 1`, `6/6` intervals outside `2^(k/12)` `12-TET` grid (`True`).
- **Ibn al-Haytham (*Kitāb al-Manāẓir*) vs Acoustic Melon GRIN Lens:** Homogeneous spherical focal shift `Delta_f = 3/8` (`> 0` aberration) vs discrete symplectic GRIN propagator (`det=1`, `16`-step quadratic drift `= 0`).
- **Exact-`Q` Transforms & `2`-adic Kozyrev-Haar:** `7/7` exact orthogonal/Parseval bases verified in `Fraction`; `Had.16.3` `t=6` minimax `-3/7` `< -1/3`; `78` discrete Vladimirov/Kozyrev-Haar eigenfunctions verified; `4/4` R5 must-fail tamper controls killed.
