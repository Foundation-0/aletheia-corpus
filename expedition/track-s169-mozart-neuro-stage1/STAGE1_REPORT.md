# Track S169 — Stage-1 Rapid Kill-Gate Report (`EXP-Q58a..c`, `OpenNeuro ds002725`)

- **Track / Preregistration:** `TRACK-S169` / `PREREG-W22-MOZART-NEURO-DERIVATIVE` (`EXP-Q58a`, `EXP-Q58b`, `EXP-Q58c`)
- **Dataset (Zero Synthetic Proxies):** Real human simultaneous scalp EEG (`30` ch, `1000 Hz` -> `125 Hz`), synchronized `ECG` (`1000 Hz`), continuous `FEELTRACE` (`valence`/`arousal`), and embedded classical piano stimuli (`p1..p7.mp3`, `123.9–160.3 s` full pieces) from **`OpenNeuro ds002725`** (`v1.0.0`, `doi:10.18112/openneuro.ds002725.v1.0.0`, `CC0`, Daly et al. 2019/2020).
- **External Data Provenance (`LARGE_RAW_DATA=0` inside `expedition/`):** `76` files (`1,146.19 MB`) stored externally at `$XDG_CACHE_HOME/aletheia-data/ds002725`, pinned by SHA-256 in `stage1_data_manifest.json` (`SHA-256: 7f8112f1fc3d691b3cb9da1e4af3e1c00dcd607c382159b34697a7d62dfe654d`).
- **Execution Discipline:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), deterministic (`seed=20261126`), `B = 200` permutations/surrogates per null family, total probe wall-clock **`386.69 s` (`6.45 min`, `< 15 min` Velocity Engine budget)**.
- **Cohort Analyzed:** `N = 5` human subjects (`sub-01..sub-05`), `40` classical music trials (`38` audio-aligned to `p1..p7.mp3`, `2` `sub-03` trials carrying unlisted piece ID `8` excluded from audio-aligned tests), `20` within-run `ft_ghost` zero-music joystick motor-control trials (`trialType == 0`), `5` paired `washout` runs, `357` McFee–Ellis (2014) graph-Laplacian + chroma structural phrase boundaries, `110` active `FEELTRACE` affective transitions vs. `15` `ft_ghost` motor transitions, plus `sub-01` `genMusic01..03` control runs.

---

## 1. Stage-1 Kill-Gate Verdicts (Strict Law-4 Honest Adjudication)

| Arm | Operator / Hypothesis | Primary Statistic & Effect Size | Null / Control $p$-Values (`B=200`, Holm) | Subject Consistency (`k/5`) | Stage-1 Verdict |
|---|---|---|---|---|---|
| **`EXP-Q58a`** | `Continuum` 4-patch Čech 1-Cocycle Gluing Collapse `⧇` (`1–8 Hz`, `357` boundaries) | $\Delta\text{⧇} = +0.00741$ ($d = +0.0365$; wrong sign vs. collapse $<0$); `classical` `0.5383` vs. `ft_ghost` `0.5388` ($d=-0.032$) vs. `washout` `0.5595` ($d=-0.516$) | $p_{\mathrm{IAAFT}} = 0.736$, $p_{\mathrm{jitter}} = 0.463$, $p_{\mathrm{wsh}} = 0.156$; `p_Holm = [0.925, 0.925, 0.469]` | `3/5` neg ($\Delta\text{⧇}$); `2/5` `< ft_ghost`; `3/5` `< washout` | **`KILL_FALSIFIED`** |
| **`EXP-Q58b`** | `Cave-Expedition` $\mathcal{G}_{\mathrm{obs}}$ (`⧄` Schur, `⧅` Dark-Mode Shadow, `⦺` Krein, TRF-residual `1–8 -> 30–60 Hz` PAC) | `MI_res = 0.00794` vs. matched `2 s` `0.00791` ($d=+0.004$) & circ null `0.00815`; `ΔDark` res−matched `= -0.00207`; `ΔSchur` res−matched `= +0.00176` | $p_{\mathrm{PAC,circ}} = 0.886$, $p_{\mathrm{PAC,match}} = 0.469$, $p_{\mathrm{dark,circ}} = 0.886$, $p_{\mathrm{dark,match}} = 0.902$; `p_Holm = [1.0, 1.0, 1.0, 1.0]` | `0/5` `ΔSchur>0`; `5/5` naive `ΔDark>0` & `ΔPAC>0` exposed as `2s`-vs-`3s` window bias | **`KILL_FALSIFIED`** |
| **`EXP-Q58c`** | `SOP-16` Ibn Sīnā Pulse $\Phi_{\mathrm{asym}}$ on Synchronized Human ECG (`R-R` tachogram, `50 Hz` waveform, cardiac-acoustic coupling) | `R-R` $\Phi_{\mathrm{asym}}$: `cls=0.603` vs. `wsh=0.597` ($d=+0.023$); `50 Hz` wave: `cls=0.648` vs. `wsh=0.791` ($d=-1.264$, wrong sign); `r(IBI, env) = -0.0115`; $\Delta\mathrm{IBI}_{\mathrm{bound}} = +9.0\text{ ms}$ | `p_IBI_cw = 0.962`, `p_wave_cw = 0.0475`, `p_ca_circ = 0.507`, `p_bound_jit = 0.348`; `p_Holm = [1.0, 0.190, 1.0, 1.0]` | `3/5` `IBI cls>wsh`; `0/5` `wave cls>wsh` (`5/5` lower in classical, non-sig after Holm) | **`KILL_FALSIFIED`** |

---

## 2. Positive Controls & Exact Mathematical Parity Verified (Pipeline Integrity)

The `3/3` kills are **genuine empirical falsifications**, not broken I/O, misaligned timestamps, or faulty operators:

1. **Out-of-Sample Acoustic-to-EEG Linear TRF Positive Control (`5/5` subjects PASS):**
   - Leave-one-trial-out ridge TRF predicting cortical `1–8 Hz` EEG from the `4`-feature classical piano acoustic envelope (`log_env`, `d_env`, `spec_flux`, `chroma_nov` at `0/96/200/296 ms` lags) achieved mean $r = +0.02657$ vs. circular-shift null $+0.000075$, **$p_{\mathrm{circ}} = 0.00498$ (`1/201`)**, positive in **`5/5` subjects** (`+0.0377, +0.0363, +0.0300, +0.0220, +0.0077`).
   - This proves millisecond-accurate audio-to-EEG alignment between `stimuli/classical/p1..p7.mp3` and `event == 768` across all `5` subjects.
2. **Exact Pure-$\mathbb{Q}$ `aletheia.calculus` Parity (`OP-01`, `OP-02`, `OP-05`, `OP-06`):**
   - `⧇` (`op_cohom_obstruction`) vectorized vs. exact `Fraction` `Q16.16` parity error `= 2.22e-16`.
   - `⧄` (`op_schur_pushforward`) & `⧅` (`op_dark_mode_shadow`) verified via exact rational `8x8` block elimination on `5/5` subjects (`dim_dark_exact = 1, r_cross_exact = 1`).
   - **Gate-5 Sylvester Law-5 Separation (`⦺` `op_krein_inertia`):** `100%` of unsigned EEG covariance/coherence matrices had $n_- = 0$ (`[4, 0, 0]`), whereas **`93.84%` (`335/357`)** of directed lag-coupled boundary transitions $D_{\mathrm{res}} - D_{\mathrm{tens}}$ had indefinite Krein signature ($n_+ > 0 \land n_- > 0$), confirming Sylvester non-congruence empirically on real human brain data.

---

## 3. Critical Instrumentation & Anti-Cave Forensics (`CS-04`, `CS-08`, `CS-11`)

Three concrete empirical discoveries from inspecting raw `ds002725` telemetry directly inform any future follow-up:

1. **3T MRI `18.5 / 37.0 Hz` Slice Harmonics & `-40 dB` Low-Pass Ceiling in `ds002725`:**
   - Raw PSD inspection across all `5/5` subjects revealed massive 3T MRI slice-acquisition lines (`37 slices / TR=2.0 s = 18.5 Hz` fundamental: `63–7,410 uV²/Hz`; `37.0 Hz` 2nd harmonic: `1.7–209 uV²/Hz`) AND a steep **`~40 Hz` preprocessing low-pass cutoff** (`45–70 Hz / 1–8 Hz` PSD ratio = **`1.01 × 10⁻⁴`** across subjects, hitting the quantization noise floor `0.0009–0.158 uV²/Hz`).
   - Notching `18.5 / 37.0 / 50.0 / 55.5 Hz` and regressing multi-lag ECG/BCG (`2.6%–45.8%` BCG variance removed) prevented false-positive "gamma" leakage. Even in the **clean unattenuated diagnostic beta band (`1–8 -> 12–30 Hz`)**, residual boundary PAC did not exceed acoustic-matched non-boundary windows (`MI_res = 0.00840` vs. `MI_match = 0.00850`, $d = -0.019$, $p = 0.638$; $p_{\mathrm{circ}} = 0.0995$).
2. **Matched-Duration Nulls Prevented a `5/5`-Subject Window-Length False Positive:**
   - Following the preregistered asymmetric windows (`tens = 3 s` vs. `res = 2 s`), finite-sample bias produced an apparent `5/5`-subject positive shift in raw `ΔPAC_gamma` (`+0.0026`) and `ΔDark_rel` (`+0.0053`), and a `+0.0082` baseline drift in `Δ⧇`. Equal-duration (`2 s`) circular-shift, jitter, and acoustic-energy-matched non-boundary controls immediately exposed 100% of those shifts as finite-sample window-length estimator bias (`p = 0.463..0.902`).
3. **Reference-Montage Sensitivity (`CS-11`) & `FEELTRACE` Motor Control:**
   - Under `CAR`, `Δ⧇ = +0.0074` vs. `-0.0177` under raw `FCz` reference, confirming reference-montage sign fragility.
   - Active `FEELTRACE` affective transitions (`110` clicks) showed `Δ⧇ = +0.0350` vs. `ft_ghost` zero-music joystick control `-0.0374` ($p_{\mathrm{jitter}} = 0.945$, $p_{\mathrm{lt\_ghost}} = 0.886$).
   - Exploratory ECG `50 Hz` waveform $\Phi_{\mathrm{asym}}$ was lower during classical music (`0.648`) than washout (`0.791`) in `5/5` subjects (uncorrected $p = 0.0475$, `p_Holm = 0.190`, `ft_ghost = 0.698`), with `IAAFT` Fisher $p = 0.974$ (indicating linear autocorrelation/heart-rate dominance rather than music-specific nonlinear irreversibility).

---

## 4. Per-Subject Summary (`sub-01..sub-05`, Exact `STAGE1_VERDICT.json` Readout)

| Subject | Aligned Trials / Bounds | `TRF r` (Pos. Ctrl) | `Δ⧇ (1–8 Hz)` | `⧇` (`cls / gho / wsh`) | `ΔSchur / ΔDark` (naive `2s−3s`) | `ΔPAC_γ` (naive `2s−3s`) | `ECG Φ_IBI` (`cls / wsh`) | `ECG Φ_w50` (`cls / wsh`) | `γ45/θ` PSD Ratio |
|---|---:|---:|---:|---|---|---|---|---|---:|
| `sub-01` | `8 / 76` | `+0.0377` | `-0.0137` | `0.660 / 0.678 / 0.632` | `-0.0126 / +0.0046` | `+0.00196` | `0.616 / 0.564` | `0.628 / 0.855` | `1.40e-4` |
| `sub-02` | `8 / 75` | `+0.0363` | `+0.0335` | `0.497 / 0.507 / 0.547` | `-0.0172 / +0.0079` | `+0.00327` | `0.732 / 0.435` | `0.693 / 0.703` | `1.29e-5` |
| `sub-03` | `6 / 57` | `+0.0300` | `-0.0023` | `0.506 / 0.504 / 0.548` | `-0.0282 / +0.0035` | `+0.00348` | `0.555 / 0.759` | `0.542 / 0.816` | `2.62e-4` |
| `sub-04` | `8 / 73` | `+0.0220` | `-0.0024` | `0.519 / 0.500 / 0.501` | `-0.0134 / +0.0065` | `+0.00229` | `0.501 / 0.767` | `0.671 / 0.827` | `7.16e-5` |
| `sub-05` | `8 / 76` | `+0.0077` | `+0.0195` | `0.509 / 0.505 / 0.569` | `-0.0138 / +0.0039` | `+0.00230` | `0.610 / 0.462` | `0.707 / 0.754` | `1.64e-5` |

*(Every cell matches `STAGE1_VERDICT.json` verbatim. As shown in §3, the naive `2 s` vs. `3 s` shifts in `ΔSchur`, `ΔDark`, and `ΔPAC_γ` vanish completely against equal-duration `2 s` circular-shift and acoustic-matched non-boundary controls: `p = 0.469..0.902`.)*

---

## 5. Stage-2 Recommendation

- **DO NOT promote `EXP-Q58a`, `EXP-Q58b`, or `EXP-Q58c` to Stage-2 fortress / Lean-4 builds on `ds002725`.** All three preregistered Stage-1 kill-gates cleanly returned **`KILL_FALSIFIED`**, saving weeks of wasted formalization and mutant sweeps (`EXP-Q56` discipline working as designed).
- **Only justified future follow-up (if PI elects a clean non-MRI Stage-1b check):** True broadband (`> 45 Hz`) gamma PAC (`EXP-Q58b`) and syntactic pitch/time expectation (`EXP-Q58a`) cannot be fairly tested inside `ds002725`'s `~40 Hz` MRI-filtered EDFs; any future retry must use **clean non-MRI scalp EEG with explicit syntactic controls** (`OpenNeuro ds006735` original vs. chimeric music with precomputed IDyOM surprisal, or `Stanford SDR NMED-H` original vs. phase-scrambled/measure-shuffled/time-reversed `125 Hz` EEG) and **strictly equal-length (`2 s` vs. `2 s`)** pre-/post-boundary windows.
