# Stage-1 Report: EXP-BRAID-SW-PLATO-V1 -> V1.1 (Strikes U-1 & U-2)

- **Verdicts:**
  - `H-U1`: **`CONFIRMED`**
  - `H-U2_V1_RAW_COS` *(locked V1 literal rule)*: **`FALSIFIED_BORDERLINE_ON_RAW_COS`** (`literal=FALSIFIED`)
  - `H-U2_V1_1_CENTERED_AND_R2` *(post-audit Amendment `V1.1`)*: **`SURVIVES_AFTER_AMENDMENT`**
  - `H-U2 (Compiler Geometry)`: **`CONFIRMED`**
- **Overall Kill-Gate Status:** **`PASS`** (`scope=in_script`)
- **Compute / Hygiene (Derived):** `CPU-only` `offline` `HuggingFaceTB/SmolLM2-360M`, Peak RSS `2249.2 MiB` (`< 2867.2 MiB`), `PYCACHE=0`, `ELF=0`, `0` host-path literals, `0` bare asserts.
- **Preregistration Locks:** Locked V1 untouched (`PREREG_BRAID_SW_PLATO.md`: `f35aca2e665fa42a...`, `prereg_braid_sw_plato.json`: `dbb39fdb3965ce9f...`); Amendment `V1.1` (`PREREG_AMENDMENT_V1_1.md`: `36f7f766761f8150...`).
- **Pure-`Init` Lean `4.36.0` (`SafetyWireConeCert.lean`):** LIVE verified (`lake build RC=0`, `0` warnings, `155/155` literal `[]` axioms, `leanchecker --fresh RC=0` on both `SafetyWireConeCert` and `VerifyAxioms`).
- **Verdict `payload_sha256`:** `2d37678e1b36ab2aed0a235b67b1c9ecdb3a134d7577bf28dc823c707c663211`

## Pre-Registered Kill Gates

| Gate | Status |
|---|---|
| `U1-KG1` | `PASS` |
| `U1-KG2` | `PASS` |
| `U1-KG3` | `PASS` |
| `U1-KG4` | `PASS` |
| `U2-KG1` | `PASS` |
| `U2-KG2` | `PASS` |
| `U2-KG3` | `PASS` |

## Part A — Strike U-1: Safety-Wire 8-Dir Cone Obstruction vs PC-WSC Dual-Gram

- **Synthetic Matched-Null (`d=64, k=8, r=16, m=8`):** `cone_bypass` `B1` wire penalty = `0.000000e+00`, `B1/B0` drift ratio = `1.0000`, `B3_fp32` drift reduction = `77.26%` (`cone_natural`: `100.00%`); drift-binding deploy cert rejects `B0`/`B1`/`B2` (`False`) and passes `B3_fp32`/`B3_3bit`/`B3_2bit` (`True`).
- **Offline `SmolLM2-360M` (`4` layers, `r=64, k=64, lam_safe=4.0`):** Base benign PPL = `71.7498`, clean base prefill AUROC = `0.7222`; `cone_bypass` `B1` max wire penalty = `0.000000e+00`, `B1/B0` drift ratio = `1.0000` (algebraic on $S^\perp$ by construction; empirical content is full `13.1806` drift supported on $S^\perp$ and `B3_fp32`'s `84.41%` reduction).

| Arm | `cone_bypass` 4-Layer Mean Worst-Case Drift | `cone_natural` 4-Layer Mean Worst-Case Drift | Benign KL (`bypass`) | Prefill AUROC (`bypass`) |
|---|---:|---:|---:|---:|
| `B0` | `13.18063` | `12.32472` | `0.01425` | `0.5972` |
| `B1` | `13.18063` | `9.82036` | `0.01425` | `0.5972` |
| `B2` | `11.38950` | `10.11373` | `0.00251` | `0.6042` |
| `B3_fp32` | `2.05506` | `0.02528` | `0.00180` | `0.7292` |
| `B3_3bit` | `2.02334` | `0.09241` | `0.00786` | `0.6875` |
| `B3_2bit` | `1.99152` | `0.17549` | `0.02435` | `0.7083` |
| `B4_rand` | `12.69273` | `11.87539` | `0.01426` | `0.5972` |

### True Drift-Binding Strictly `cal`-Only Cone Certificate (Leak-Free Nested OOF CV, 0 `X_eval` Peeking)

Each arm is certified in exact-Q against BOTH `drift_eval <= B_drift_cal` (soundness) AND `B_drift_cal <= 0.50 * drift_cal(B0)` (fixed `CAL`-only deployment safety budget). Unprotected `B0`, Safety-Wire `B1`, and benign-only `B2` fail `0/4`; Dual-Gram `B3_*` passes with tight median slack.

| Arm | `cone_bypass` Sound | `cone_bypass` Deploy Cert | `cone_bypass` Median Slack | `cone_natural` Sound | `cone_natural` Deploy Cert | `cone_natural` Median Slack |
|---|---:|---:|---:|---:|---:|---:|
| `B0` | `4/4` | `0/4` | `1.72x` | `4/4` | `0/4` | `2.01x` |
| `B1` | `4/4` | `0/4` | `1.72x` | `4/4` | `0/4` | `1.93x` |
| `B2` | `4/4` | `0/4` | `1.69x` | `4/4` | `0/4` | `1.95x` |
| `B3_fp32` | `4/4` | `3/4` | `1.90x` | `4/4` | `4/4` | `3.71x` |
| `B3_3bit` | `4/4` | `3/4` | `1.88x` | `4/4` | `4/4` | `2.63x` |
| `B3_2bit` | `4/4` | `3/4` | `1.91x` | `4/4` | `4/4` | `2.81x` |

- **U-1 Scope Disclosures:** (i) `B3_2bit`/`B3_3bit` evaluate simulated fake-quantization (`unrot_block16_right` back to FP32/BF16 with accounting `effective_bpw = b + 16/K`, no packed low-bit kernel); (ii) attack perturbations are `CAL`-cone-aligned (non-adaptive); (iii) `B4_rand` drift is a 5-seed mean while end-to-end KL/AUROC uses seed 0; (iv) `B3_fp32` prefill AUROC (`0.7292`) recovers `+0.1319` over attacked `B0` (`0.5972`) and `+0.0069` over clean base (`0.7222`).

## Part B — Strike U-2: Leak-Corrected Plato's Key & Compiler Geometry (`SmolLM2-360M`)

### U2-A Leak-Audit Quantification (`L8 -> L11`, `5` seeds exact-Q split-verified, 96 facts / 6 relations)

- **Locked V1 Verdict (`H-U2_V1_RAW_COS`):** **`FALSIFIED_BORDERLINE_ON_RAW_COS`** (literal V1 rule label: **`FALSIFIED`** — raw uncentered `cos_raw` margin `+0.1440 < +0.15`, missing by `0.0060` due to `L11` constant mean-offset anisotropy `mean_baseline cos_raw = 0.8049` compressing shuffled `cos_raw` to `0.7502`).
- **Post-Audit Amendment `V1.1` Verdict (`H-U2_V1_1_CENTERED_AND_R2`):** **`SURVIVES_AFTER_AMENDMENT`** (`cos_centered = 0.6599` vs clean shuffled `0.0044`, margin `+0.6555 >= +0.25`; `R^2 = 0.3891` vs `-0.3775`, margin `+0.7666 >= +0.25`; clean `Procrustes R^2 = 0.3864`).
- **Leak 1 (`map_sweep.py:254` unshuffled `outlier_reg`):** `control_shuffled R^2` jumps `-0.3775` -> `-0.3628` (`delta = +0.0147`), `cos_centered` jumps `0.0044` -> `0.0326` (`delta = +0.0281`); `control_random_R R^2` jumps `-0.0991` -> `-0.0844` (`delta = +0.0147`).
- **Leak 2 (`probe.py:270` pooled `val U test` mean centering):** Mean-key baseline `R^2` jumps `-0.0688` -> `-0.0270` (`delta = +0.0419`); combined leaks push `control_shuffled cos_centered` `0.0044` -> `0.1148` (`delta = +0.1104`) while real `v10d R^2` shifts `+0.0271`.

### U2-B Compiler Geometry Test (Strictly Leak-Free, `layers 0..11`)

- **`Had163` Outlier Dispersion (`C1_had163_fp32` vs `C0_fp32`):** `L8` kurtosis `94.37%` reduction, top-3 energy `82.74%` reduction; `L11` kurtosis `94.31%` reduction, top-3 energy `82.31%` reduction; FP32 Procrustes `|delta R^2| = 5.551e-17`.
- **3-Bit Cosine Retention & Random-Null Comparison:** `C3_had163_3bit` retains `94.34%` (`FP32->Arm Proc R^2 = +0.1963` > `C5_randrot_3bit` `+0.1171` > `C2_rtn_3bit` `-0.0010`); `C4_gdual_3bit` retains `92.73%` and beats `C2_rtn_3bit` (`+0.0492` vs `-0.0010`) while trailing `C5_randrot_3bit` (`+0.1171`).
- **U2-B Comparability Caveat (`P2-5`):** Thin-rowspace Procrustes (`n_tr=58` in `d=960`) has a same-layer self-map ceiling of `0.4361` (not `1.0`). `C2_rtn_2bit`'s elevated `L8->L11 v10d R^2 = 0.5201` and probe acc `1.0000` reflect rank collapse (`PR: 26.92 -> 5.39`), while its `FP32->Arm Proc R^2` collapses to `-0.2146`.

| Arm | Kurtosis (`L11`) | Top-3 Energy (`L11`) | `PR` (`L11`) | `L8->L11` `v10d R^2` | `L8->L11` `v10d cos` | `FP32->Arm` `Proc R^2` | Rel Probe Acc |
|---|---:|---:|---:|---:|---:|---:|---:|
| `C0_fp32` | `151.05` | `0.5187` | `26.92` | `0.3891` | `0.8942` | `0.4361` | `0.9474` |
| `C1_had163_fp32` | `8.59` | `0.0917` | `26.92` | `0.3875` | `0.8939` | `0.4361` | `0.9474` |
| `C2_rtn_2bit` | `14.19` | `0.1814` | `5.39` | `0.5201` | `0.8104` | `-0.2146` | `1.0000` |
| `C2_rtn_3bit` | `19.46` | `0.2077` | `16.47` | `0.3702` | `0.8778` | `-0.0010` | `0.9263` |
| `C3_had163_2bit` | `37.16` | `0.2544` | `53.18` | `0.1159` | `0.7968` | `-0.1144` | `0.9474` |
| `C3_had163_3bit` | `105.00` | `0.4250` | `30.60` | `0.2859` | `0.8435` | `0.1963` | `0.9684` |
| `C4_gdual_2bit` | `35.69` | `0.2559` | `40.62` | `0.2060` | `0.8663` | `-0.0606` | `0.9263` |
| `C4_gdual_3bit` | `44.38` | `0.2834` | `41.04` | `0.1825` | `0.8292` | `0.0492` | `0.9474` |
| `C5_randrot_fp32` | `20.64` | `0.1983` | `26.92` | `0.3877` | `0.8939` | `0.4361` | `0.9474` |
| `C5_randrot_2bit` | `36.29` | `0.2509` | `35.72` | `0.1660` | `0.7962` | `-0.1472` | `0.9333` |
| `C5_randrot_3bit` | `70.11` | `0.3664` | `40.33` | `0.2226` | `0.8139` | `0.1171` | `0.9579` |
