# Track S196 (`EXP-Q92`): Universal Natural Waveform Operator Atlas (Stage-1 CPU Probe)

- **Overall Verdict:** `PARTIAL` | **Prereg SHA-256:** `215d4e672561fd6db699f342508d729930ed2e4deaed690ab0b1435fbde1f3af` | **Verdict SHA-256:** `4f3fbd7750a999e9303ace75a8d17177f8854b76042c14c350461eb14808ec64`
- **Resource Audit:** CPU-only (`pytorch_imported=False`), peak RSS `0.5508 GiB < 1.5 GiB`
- **Corpus:** `245` real clips (`cal=132`, `held_out_eval=113`) across `7` physical/biological domains spanning `7.23` frequency decades (`7.3242e-03 Hz` to `125000.0 Hz`).
- **Excluded Hoaxes:** Kola Superdeep Borehole viral audio (1972 Baron Blood splice)

## 1. Source Provenance Table (Zero Hoaxes, Zero CAPTCHA Bypass)
| Portal / Archive | Clips | License | Provenance & Speedup Notes |
|---|---:|---|---|
| NOAA PMEL Acoustics + USCG DVIDS 951839 | 21 | US Government Public Domain (17 USC 105) | Explicit speedup factors preserved (20x Upsweep, 16x Bloop/SlowDown/Julia/Train/Whistle/Tremor, 10x ChallengerDeep/Blue/52Hz/Airguns, 3x Calving/IceTremor); DVIDS 951839 fetched cleanly from public unauthenticated embed URL (zero CAPTCHA bypass). |
| EarthScope/IRIS + NCEDC FDSN Open APIs | 16 | Open FDSN Public Scientific Telemetry | Real 145-284m deep boreholes (IU.ANMO, PB.B073, PB.B003, BP.CCRB, BP.FROB), Kilauea/Yellowstone/Katmai volcanic, and M7.8-M9.1 teleseismic dispersive trains. Viral Kola Superdeep Borehole hoax explicitly excluded. |
| DBD-research-group/beans_watkins | 42 | Watkins Marine Mammal Public Research | cal(valid)=21, eval(test)=21 |
| DBD-research-group/beans_hiceas | 12 | NOAA PIFSC / BEANS | Annotated cetacean detections |
| DBD-research-group/beans_bats | 24 | BEANS Public Bioacoustics | IEEE float32 ultrasonic bat calls |
| DBD-research-group/beans_humbugdb | 16 | HumBugDB / BEANS | Mosquito wingbeat harmonics >= 4096 samples |
| DBD-research-group/beans_enabirds | 16 | ENA Dawn Chorus / BEANS | 32 kHz dawn chorus birds |
| DBD-research-group/beans_gibbons | 16 | BEANS Hainan Gibbons | Annotated gibbon harmonic vocalizations |
| DBD-research-group/beans_rfcx | 16 | RFCx / BEANS | Annotated tropical frog/bird soundscapes |
| ashraq/esc50 | 66 | CC BY-NC 3.0 (ESC-50) | 11 natural/environmental categories across folds 1..3 (cal) vs 4..5 (held_out_eval) |

## 2. `KG-WAVE-1` — 4-Regime Scale-Invariant Atlas vs Matched `IAAFT` Nulls
- **Status:** `FAIL`
- **Held-Out Macro-F1:** Real `0.4219` vs IAAFT `0.3491` (`p_acc=0.0160`)
- **Held-Out Silhouette:** Real `0.0023` vs IAAFT `-0.0007` (`p_sil=0.3686`)

| Invariant (Dimensionless) | Eval Real Mean | Eval IAAFT Mean | Cohen d | Two-Sided Perm p |
|---|---:|---:|---:|---:|
| `spectral_slope_beta` | 0.3927 | 0.5475 | -0.267 | 0.0030 |
| `slepian_2wt_concentration` | 0.3526 | 0.3339 | +0.389 | 0.0010 |
| `harmonic_comb_ratio` | 0.2675 | 0.2520 | +0.310 | 0.0010 |
| `dispersive_chirp_curvature` | 0.0582 | 0.0590 | -0.021 | 0.8771 |
| `kurtosis_hoyer_sparsity` | 0.5260 | 0.5260 | +0.000 | 0.5455 |
| `multifractal_delta2_tau` | 0.0772 | 0.0878 | -0.363 | 0.0010 |

### Unexplained Abyssal / Ocean / Borehole Placement in Exact Operator Atlas
| Clip ID | Physical SR (Hz) | Expected Regime | Atlas Predicted Regime | Top Posterior |
|---|---:|---|---|---:|
| `pmel_upsweep_cal` | 400.00 | `I_Dispersive_Waveguide` | `III_Nonlinear_Harmonic_Stridulation` | 0.417 |
| `pmel_upsweep_eval` | 400.00 | `I_Dispersive_Waveguide` | `II_Impulsive_Shock_Click` | 0.458 |
| `pmel_slowdown_jd139` | 500.00 | `I_Dispersive_Waveguide` | `IV_Turbulent_Cascade` | 0.500 |
| `pmel_whistle_cal` | 500.00 | `I_Dispersive_Waveguide` | `I_Dispersive_Waveguide` | 0.638 |
| `pmel_whistle_eval` | 500.00 | `I_Dispersive_Waveguide` | `I_Dispersive_Waveguide` | 0.617 |
| `pmel_bloop` | 500.00 | `II_Impulsive_Shock_Click` | `II_Impulsive_Shock_Click` | 0.855 |
| `pmel_calving_cal` | 2666.67 | `II_Impulsive_Shock_Click` | `IV_Turbulent_Cascade` | 0.563 |
| `pmel_calving_eval` | 2666.67 | `II_Impulsive_Shock_Click` | `IV_Turbulent_Cascade` | 0.509 |
| `pmel_airguns_cal` | 800.00 | `II_Impulsive_Shock_Click` | `II_Impulsive_Shock_Click` | 0.825 |
| `pmel_airguns_eval` | 800.00 | `II_Impulsive_Shock_Click` | `II_Impulsive_Shock_Click` | 0.899 |
| `pmel_pioneer_eq` | 8000.00 | `II_Impulsive_Shock_Click` | `II_Impulsive_Shock_Click` | 0.445 |
| `pmel_tremor_cal` | 500.00 | `III_Nonlinear_Harmonic_Stridulation` | `III_Nonlinear_Harmonic_Stridulation` | 0.456 |
| `pmel_tremor_eval` | 500.00 | `III_Nonlinear_Harmonic_Stridulation` | `III_Nonlinear_Harmonic_Stridulation` | 0.444 |
| `pmel_ice_tremor_3x` | 333.00 | `III_Nonlinear_Harmonic_Stridulation` | `III_Nonlinear_Harmonic_Stridulation` | 0.481 |
| `pmel_train_ross` | 500.00 | `III_Nonlinear_Harmonic_Stridulation` | `I_Dispersive_Waveguide` | 0.855 |
| `pmel_julia_1999` | 500.00 | `IV_Turbulent_Cascade` | `III_Nonlinear_Harmonic_Stridulation` | 0.439 |
| `pmel_challenger_deep` | 32000.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.516 |
| `pmel_nep_blue_whale` | 800.00 | `I_Dispersive_Waveguide` | `I_Dispersive_Waveguide` | 0.657 |
| `pmel_ak_52hz_whale` | 800.00 | `I_Dispersive_Waveguide` | `I_Dispersive_Waveguide` | 0.858 |
| `pmel_ak_humpback` | 8000.00 | `III_Nonlinear_Harmonic_Stridulation` | `I_Dispersive_Waveguide` | 0.870 |
| `uscg_titan_implosion` | 48000.00 | `II_Impulsive_Shock_Click` | `II_Impulsive_Shock_Click` | 0.875 |
| `seis_anmo_quiet_cal` | 40.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.374 |
| `seis_anmo_quiet_eval` | 40.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.399 |
| `seis_anmo_tohoku_cal` | 20.00 | `I_Dispersive_Waveguide` | `II_Impulsive_Shock_Click` | 0.578 |
| `seis_anmo_turkey_eval` | 40.00 | `I_Dispersive_Waveguide` | `II_Impulsive_Shock_Click` | 0.749 |
| `seis_anmo_alaska_eval` | 40.00 | `I_Dispersive_Waveguide` | `II_Impulsive_Shock_Click` | 0.925 |
| `seis_pb_b073_cal` | 100.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.598 |
| `seis_pb_b073_eval` | 100.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.588 |
| `seis_pb_b003_eval` | 100.00 | `IV_Turbulent_Cascade` | `III_Nonlinear_Harmonic_Stridulation` | 0.273 |
| `seis_hv_uwe_kilauea_cal` | 100.00 | `III_Nonlinear_Harmonic_Stridulation` | `II_Impulsive_Shock_Click` | 0.546 |
| `seis_hv_uwe_kilauea_eval` | 100.00 | `III_Nonlinear_Harmonic_Stridulation` | `II_Impulsive_Shock_Click` | 0.353 |
| `seis_wy_yhh_yellowstone` | 100.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.526 |
| `seis_av_ach_katmai` | 50.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.604 |
| `seis_bp_ccrb_2004_cal` | 20.00 | `II_Impulsive_Shock_Click` | `II_Impulsive_Shock_Click` | 0.497 |
| `seis_bp_frob_2004_eval` | 20.00 | `II_Impulsive_Shock_Click` | `II_Impulsive_Shock_Click` | 0.713 |
| `seis_bp_ccrb_quiet_cal` | 20.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.555 |
| `seis_bp_frob_quiet_eval` | 20.00 | `IV_Turbulent_Cascade` | `IV_Turbulent_Cascade` | 0.645 |

## 3. `KG-WAVE-2` — Equal-Budget `4.0 bpw` Orthogonal Transform Router + `U-1 ActGram-EF`
- **Status:** `FAIL` (`max_router_gain=+0.3877 dB >= +1.0 dB`)
- **`d=16` Standalone (`4.0 bpw`):** Best Fixed `T2_DCT_II` (`28.784 dB`) vs **2-Feat Router `29.172 dB` (`+0.388 dB`)**, Oracle `29.805 dB`
- **`d=64` Standalone (`4.0 bpw`):** Best Fixed `T2_DCT_II` (`29.935 dB`) vs **2-Feat Router `30.175 dB` (`+0.240 dB`)**, Oracle `30.491 dB`
- **Router Gain vs Hadamard (`T1_Walsh_Hadamard`):** `d=16`: `+4.513 dB`; `d=64`: `+8.374 dB`.
- **`U-1 Zero-Perm ActGram-EF` Gram Router:** `d=16` U-1 2-Feat Router `34.886 dB` (**`+1.195 dB`** vs best fixed U-1; spread `4.631` -> `3.967 dB`); `d=64` U-1 2-Feat Router `35.473 dB` (`+0.537 dB`; spread `6.947` -> `6.482 dB`, gap change `+0.465 dB`).

| Transform | d=16 Stand (dB) | d=64 Stand (dB) | d=64 Gram Stand (dB) | d=64 Gram + U-1 (dB) | U-1 Lift (dB) |
|---|---:|---:|---:|---:|---:|
| `T0_Identity` | 26.764 | 24.925 | 30.026 | 32.308 | +2.282 |
| `T1_Walsh_Hadamard` | 24.659 | 21.801 | 28.285 | 28.454 | +0.169 |
| `T2_DCT_II` | 28.784 | 29.935 | 35.233 | 34.937 | -0.296 |
| `T3a_Haar` | 25.839 | 24.948 | 30.674 | 31.052 | +0.378 |
| `T3b_Kozyrev_Haar` | 25.065 | 23.450 | 29.071 | 30.834 | +1.763 |
| `T4_Slepian_DPSS` | 28.604 | 28.784 | 34.654 | 34.641 | -0.013 |

## 4. `KG-WAVE-3` — Pure-Q (`0`-Float) Parseval, `SOP-16` al-Farabi & Dispersion Checks
- **Status:** `PASS` | `pure_q_zero_float=True` | Kozyrev-Haar Vladimirov Eigenfunctions: `15/15` | R5 Controls Caught: `4/4`
- **al-Fārābī Exact $\mathbb{Q}$:** Fifth `3/2`, Fourth `4/3`, Tone `9/8`, Limma `256/243`, Comma `531441/524288`
