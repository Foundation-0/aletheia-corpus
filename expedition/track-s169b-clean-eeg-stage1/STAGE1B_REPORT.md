# Track S169b — Stage-1b Clean-EEG Rapid Kill-Gate Report (`EXP-Q58-CLEAN`, `OpenNeuro ds006735`)

- **Track / Experiment:** `TRACK-S169B` / `EXP-Q58-CLEAN` (Clean non-MRI steelman of `Track S169`'s 3T-MRI hardware confound on `ds002725`)
- **Dataset (Zero Synthetic Proxies):** Real clean sound-booth non-MRI human scalp EEG (`32` cortical channels, `10,000 Hz` raw BrainVision `.eeg` -> `250 Hz` Nyquist `125 Hz`) from **`OpenNeuro ds006735`** (`v2.0.0`, `doi:10.18112/openneuro.ds006735.v2.0.0`, `CC0`, Shan et al. *J. Neurosci.* 2026) paired with exact precomputed **IDyOM** melodic surprisal/entropy (`music_exp_reg.pkl`: `sp`, `hp`, `so`, `ho`) and downbeat (`downbeat_reg.pkl`: `onset`, `downbeat_both`) regressors from `maddoxlab/Chimeric_music`.
- **External Data Provenance (`LARGE_RAW_DATA=0`, `WEIGHTS=0` inside `expedition/`):** `24` exact byte-range trial slices (`N = 4` subjects, `sub-001..sub-004`, `6` strictly unique-duration IDyOM-aligned trials per subject: `3` Original classical vs. `3` duration-matched Pitch-Time Chimeric controls, including `2` literal same-piece counterparts `suisse23` <-> `chimera_deut305_suisse23` and `deut303` <-> `chimera_deut1687_deut303`, duration alignment precision `std = 0.1 ms`) + `24` BIDS metadata/regressor files (`1,324.57 MB <= 1.5 GB`) stored externally at `$XDG_CACHE_HOME/aletheia-data/ds006735`, pinned by SHA-256 in `stage1b_data_manifest.json` (`SHA-256: b497f048d38712adb4ba51ab07d0fdb65b33cdd03c1a36ac46138112f34ed251`).
- **Execution Discipline:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), deterministic (`seed = 20261126`), `B = 200` permutations/surrogates per null family, **strictly equal-duration `2.0 s vs. 2.0 s` matched windows** throughout (eliminating `S169`'s `2 s`-vs-`3 s` finite-sample length bias), exact `.vhdr` per-channel microvolt calibration (`1.0 uV` for `sub-001`, `0.0488281 uV` for `sub-002..sub-004`). Probe wall-clock: **`21.68 s`** (total end-to-end download + probe `< 4 min`, well under the `15 min` Velocity Engine budget).

---

## 1. Clean Non-MRI Broadband & `30–70 Hz` Gamma Spectrum Verification

Before running any operator test, raw `10,000 Hz` calibrated microvolt Welch PSDs (`nperseg = 16384`) verified that **`ds006735` completely eliminates `ds002725`'s 3T-MRI hardware confound**:

| Spectral Diagnostic (Calibrated `32`-ch CAR) | `Track S169` (`ds002725`, 3T MRI) | `Track S169b` (`ds006735`, Clean Booth) | Verification Status |
|---|---:|---:|---|
| `18.5 Hz` MRI slice fundamental (`peak / flank`) | `63–7,410 uV²/Hz` (massive spike) | `0.472 uV²/Hz` (**`1.054x`** flat) | **NO MRI line (`PASS`)** |
| `37.0 Hz` MRI 2nd harmonic (`peak / flank`) | `1.7–209 uV²/Hz` (massive spike) | `0.250 uV²/Hz` (**`1.012x`** flat) | **NO MRI line (`PASS`)** |
| `60.0 Hz` US AC mains (raw -> post-notch) | `50 Hz` EU mains notched | `1.219 -> 0.000250 uV²/Hz` (**`-36.9 dB`**) | **Notch clean (`PASS`)** |
| Intact `30–70 Hz` excl. `60 Hz` gamma power | Steep `~40 Hz` `-40 dB` low-pass cutoff | **`0.208 uV²/Hz`** (`45–70 Hz`: `0.205` raw / `0.194` @ `250 Hz`) | **Unattenuated (`PASS`)** |
| `45–70 Hz / 1–8 Hz` PSD ratio (`γ45 / θ`) | `1.01 × 10⁻⁴` (quantization floor) | **`0.0721`** (`0.0825` post-HP; **`713.8x`** gain!) | **Intact gamma (`PASS`)** |

---

## 2. Stage-1b Kill-Gate Verdicts (Strict Equal `2s/2s` Windows, Law-4 Honest Adjudication)

| Arm | Operator / Hypothesis | IDyOM High-Surprisal -> Low-Surprisal (`56` Orig `2s/2s`) | Original vs. Chimeric (`196` vs. `200` `2s` windows) | `p_Holm` (`B=200`) & Subject Consistency (`k/4`) | Stage-1b Verdict |
|---|---|---|---|---|---|
| **`EXP-Q58a-CLEAN`** | `Continuum` 4-patch Čech 1-Cocycle Gluing `⧇` (`1–8 Hz`, CAR) | $\Delta\text{⧇}_{\mathrm{orig}} = +0.0136$ ($d = +0.046$, wrong sign vs. $<0$); `p_iaaft = 0.632`, `p_jitter = 0.682`, `p_o<c = 0.666` | `orig = 0.5376` vs. `chim = 0.5236` ($\Delta = +0.0140$, $d = +0.080$, wrong sign); `p_perm = 0.806` | `p_Holm = [1.0, 1.0, 1.0]`; `2/4` neg ($\Delta\text{⧇}$); `2/4` `orig < chim` | **`KILL_FALSIFIED`** |
| **`EXP-Q58b-CLEAN`** | `Cave-Expedition` $\mathcal{G}_{\mathrm{obs}}$ (`⧄` Schur, `⧅` Dark-Mode, `⦺` Krein, Clean-Gamma `1–8 -> 30–70 Hz` TRF-Residual PAC) | `MI_res = 0.00707` vs. `tens = 0.00745` ($d = -0.122$, `p = 0.818`), `match = 0.00858` ($d = -0.400$, `p = 0.998`), `circ = 0.00704` (`p = 0.443`); `ΔSchur = +0.0062` (`p_circ = 0.562`); `ΔDark = -0.0051` (`p_circ = 0.209`, `p_mat = 0.147`) | `PAC_γ`: `orig = 0.00769` vs. `chim = 0.00754` ($d = +0.047$, `p_perm = 0.284`); `Schur`: `0.9377` vs. `0.9315` (`p_perm = 0.174`); `Dark`: `0.0301` vs. `0.0399` (`p_perm = 1.0`, wrong sign `4/4`) | `p_Holm = [1.0, 1.0, 1.0, 1.0, 0.880, 1.0]`; `0/4` `PAC res > tens`; `1/4` `PAC orig > chim` | **`KILL_FALSIFIED`** |

---

## 3. Positive Controls, Exact Pure-$\mathbb{Q}$ Parity & Replicated Gate-5 Separation

Both `KILL_FALSIFIED` verdicts are **decisive empirical falsifications on verified, artifact-free cortical EEG**, not pipeline failures:

1. **Out-of-Sample IDyOM+Onset-to-EEG LOTO TRF Positive Control (`4/4` subjects PASS):**
   - Leave-one-trial-out ridge TRF (`6` features: `onset`, `sp`, `hp`, `so`, `ho`, `downbeat_both`, lags `0–480 ms`) predicting `1–8 Hz` cortical EEG achieved mean $r = +0.01540$ vs. circular-shift null $+0.000084$, **`p_circ = 0.00498` (`1/201`)**, positive in **`4/4` subjects** (`+0.0321, +0.0070, +0.0070, +0.0155`), with `3/4` subjects showing higher TRF fit on Original than Chimeric trials. This independently certifies exact millisecond stimulus-to-EEG alignment across all `24` downloaded slices.
2. **Exact Pure-$\mathbb{Q}$ `aletheia.calculus` Parity (`OP-01`, `OP-02`, `OP-05`, `OP-06`):**
   - `⧇` (`op_cohom_obstruction`) vectorized vs. exact `Fraction` `Q16.16` parity max error = **`2.22 × 10⁻¹⁶`**.
   - `⧄` (`op_schur_pushforward`) & `⧅` (`op_dark_mode_shadow`) exact rational `8×8` block elimination verified across `4/4` subjects (`dim_dark_exact = 1`, `r_cross_exact = 1`, calibrated `tr_schur_q = 7.65–672.45 uV²`).
3. **Gate-5 Sylvester Law-5 Separation (`⦺` `op_krein_inertia`) REPLICATED on Clean EEG:**
   - `100%` of unsigned EEG covariance matrices had $n_- = 0$, whereas **`98.21%` (`55/56`)** of Original IDyOM-resolution directed lag shifts (`D_res - D_tens`, equal `2s/2s`) and **`91.18%` (`62/68`)** of Chimeric shifts (**`94.35%` (`117/124`)** overall) had indefinite Krein signature ($n_+ > 0 \land n_- > 0$), replicating `Track S169`'s `93.84%` Gate-5 non-congruence result on clean non-MRI human brain data.
4. **Additional Diagnostic & Anti-Cave Checks (`CS-04`, `CS-08`, `CS-11`):**
   - **Reference-montage fragility (`CS-11`) replicated:** Under `CAR`, $\Delta\text{⧇}_{\mathrm{orig}} = +0.0136$, whereas under `TP9/TP10` linked-mastoid reference (the `maddoxlab` montage) $\Delta\text{⧇}_{\mathrm{orig}} = -0.0394$ (`orig = 0.1496` vs. `chim = 0.1286`, still wrong sign `orig > chim`).
   - **Diagnostic PAC bands also null:** Low-gamma `1–8 -> 30–55 Hz` (`MI_res = 0.00788`, `tens = 0.00804`, `match = 0.00920`, `p_circ = 0.443`) and Beta `1–8 -> 12–30 Hz` (`MI_res = 0.00862`, `tens = 0.00927`, `match = 0.01078`, `p_circ = 0.269`) confirm zero hidden cross-frequency burst across the full `12–70 Hz` spectrum.
   - **Strictly equal `2s/2s` window discipline worked:** Unlike `S169`'s asymmetric `2s`-vs-`3s` windows (which produced fake `5/5`-subject positive `ΔPAC` and `ΔDark` biases), equal `2s/2s` windows yielded zero artificial positive drift (`0/4` subjects `PAC res > tens`).

---

## 4. Per-Subject Summary (`sub-001..sub-004`, Exact `STAGE1B_VERDICT.json` Readout)

| Subject | Orig / Chim Bounds (`2s/2s`) | `γ45 / θ` Ratio (`18.5/37` Flank) | `TRF r` (`all` / `orig` / `chim`) | `⧇` `2s` (`orig / chim`) | `Δ⧇_orig` (`CAR / mast`) | `PAC_γ` `30–70 Hz` (`res / tens / match`) | `PAC_γ` `2s` (`orig / chim`) | `ΔSchur / ΔDark` (`orig 2s/2s`) |
|---|---:|---|---|---|---|---|---|---|
| `sub-001` | `14 / 17` | `0.2538` (`1.09 / 1.04`) | `+0.0321` (`+0.0228 / +0.0414`) | `0.4668 / 0.4853` | `+0.1074 / -0.0237` | `0.00458 / 0.00475 / 0.00566` | `0.00488 / 0.00490` | `+0.0202 / -0.0013` |
| `sub-002` | `14 / 17` | `0.0073` (`0.96 / 0.96`) | `+0.0070` (`+0.0082 / +0.0059`) | `0.5855 / 0.5345` | `+0.0764 / +0.0240` | `0.00922 / 0.00973 / 0.01202` | `0.01018 / 0.00909` | `-0.0089 / -0.0027` |
| `sub-003` | `14 / 17` | `0.0248` (`1.09 / 1.02`) | `+0.0070` (`+0.0074 / +0.0066`) | `0.5093 / 0.4746` | `-0.0344 / +0.0973` | `0.00678 / 0.00703 / 0.00649` | `0.00666 / 0.00685` | `-0.0044 / -0.0154` |
| `sub-004` | `14 / 17` | `0.0025` (`1.08 / 1.02`) | `+0.0155` (`+0.0186 / +0.0124`) | `0.5890 / 0.6001` | `-0.0951 / -0.2551` | `0.00769 / 0.00830 / 0.01016` | `0.00905 / 0.00932` | `+0.0180 / -0.0010` |

---

## 5. Final Stage-1b Adjudication & Recommendation

- **CLOSE `EXP-Q58-CLEAN` WITH DOUBLE HONEST `KILL_FALSIFIED` (`EXP-Q58a-CLEAN = KILL_FALSIFIED`, `EXP-Q58b-CLEAN = KILL_FALSIFIED`).**
- **Steelman Conclusion:** Removing `ds002725`'s 3T-MRI gradient harmonics (`18.5/37 Hz`) and `-40 dB` low-pass cutoff (restoring **`713.8x`** higher `45–70 Hz` gamma power on clean `10 kHz` sound-booth EEG with verified `4/4` IDyOM TRF alignment and explicit pitch-time chimeric controls) does **NOT** rescue either Arm 1 (Čech 1-cocycle gluing collapse `⧇`) or Arm 2 (Schur `⧄`, Dark-Mode `⧅`, or clean-gamma `1–8 -> 30–70 Hz` TRF-residual PAC). Only the mathematical Gate-5 Sylvester Law-5 separation (`⦺` indefinite inertia on `94.35%` of directed boundary shifts vs. `0%` of unsigned covariances) holds robustly across both MRI and clean-booth EEG cohorts — which is a general algebraic/dynamical property of directed state shifts, not a music-syntax-specific "click" signature. **DO NOT promote to Stage-2 fortress / Lean-4 builds.**
