# Stage-1 Verification Report: `EXP-PC-WSC-V1` (V1 + Amendment `V1.1`)

- **Study ID:** `EXP-PC-WSC-V1`
- **Overall Verdict:** **`STAGE1_PARTIAL_FRAGILE`**
- **Verification Mode:** `live_lean_fresh` | **Law-4 Novelty Tag:** `N0`
- **Preregistration Lock (`studies/pc-wsc-v1/prereg_pcwsc_v1.json`, unmodified):** `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19`
- **Repo-Sanitized Lock (`Moissanite-Labs/pc-wsc` stripped of internal IDs):** `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312`
- **Amendment `V1.1` Lock (`prereg_amendment_v1_1.json`):** `1ed54bd8dabece74ee151de8b616a5e19f1686a0f1386db4d7e874121dae4cad`
- **Verdict Payload SHA-256:** `a88fb21995f4c619d25b8db3935b125db93d3114cf8f44151c81bc14f40d782d`
- **Tier-2a Peak CPU RSS:** `2403.0 MiB` (`< 2560 MiB = 2.5 GiB`: `True`)

## 1. Honest Hypotheses & Kill-Gate Outcomes (`V1` + `V1.1 A8_dual`)

| Hypothesis | Verdict | Evidence Summary |
|---|---|---|
| **`H1` (`V1 A8`)** | **`H1_V1_FALSIFIED_ON_TARGET_GAIN`** | **Target-Cannibalization Obstruction:** `G_benign`-only `ActGram-EF` pushes quantization residuals into `ker(G_benign)`, cannibalizing `P_null(M_g * delta_W)`. Tier 1 `A8 target_gain = 0.4048` (2b) / `0.5471` (3b) `< A4` `0.6176` / `0.6339` (`0/12` seeds); Tier 2a 2-bit `A8 = +0.1055 < A4 = +0.2784` (at collapsed `A4 PPL = 179.754`). |
| **`H1_V1_1` (`A8_dual`)** | **`PARTIAL_FRAGILE`** | **Dual-Gram `G_benign + 1.0*G_target` (`0` extra bits):** Cures cannibalization (`T1 2b target_gain 0.4048 -> 0.5928`, `p=0.000244`, `93.7%` of `A3=0.6327`). Dominates `A4_feistel` on all 3 axes (`12/12`), beats `A4` on Tier 1 `target_cosine` (`0.9557 > 0.8416`) & `target_sqnr` (`+15.50 > +6.16 dB`, `12/12`), and dominates `A4` on all 3 axes at Tier-2a 3-bit (`PPL 77.003 < 92.251`, `tgt +0.0374 > -0.00005`). Honest boundary: raw unnormalized linear `target_gain` trails unshrunk noisy `A4_rtn` by MMSE shrinkage (`0.5928 < 0.6176`) and T2a 2-bit collapsed `A4` artifact (`A8_dual=+0.0816` tracking `A3=+0.0651` vs `A4=+0.2784`). |
| **`H2` (`V1 DI-1`)** | **`VERIFIED_VS_A4_RTN_PARTIAL_VS_A4_FEISTEL`** | Tier 1 benign whitening penalty: `6.92 dB` (RTN) / `7.65 dB` (Feistel). `A8` rescues `+6.00` / `+3.27 dB` vs `A4_rtn`, but `-0.20` / `+1.01 dB` vs `A4_feistel` (`< +2.0 dB`). Tier 2a PPL recovery: `A8` `+56.36%` / `+16.95%` vs `A4` (`+19.12%` / `+17.60%` vs `A4_feistel`). |
| **`H2_V1_1` (`A8_dual DI-1`)** | **`VERIFIED`** | `A8_dual` clears `>= +2.0 dB` (T1) and `>= 5%` PPL (T2a) vs **BOTH** `A4_rtn` (`+10.83` / `+8.54 dB`, `+56.16%` / `+16.53%`) **AND** `A4_feistel` (`+4.62` / `+6.28 dB`, `+18.73%` / `+17.18%`). |
| **`H3` (`DI-2` Leakage Cut)** | **`PARTIAL_VS_A7_MEAN_MSE_BOUNDARY`** | Tier 1 (`A7 = G=I` Identity-EF): `A8` cuts benign MSE `35.42x` / `13.33x` vs `A4` and `6.33x` / `5.50x` vs `A7` (`A8_dual`: `14.52x`/`7.18x` vs `A4`, `2.63x`/`3.13x` vs `A7`). Tier 2a `SmolLM2-360M`: `A8` cuts mean MSE `5.00x` / `2.17x` vs `A4` (`A8_dual`: `5.54x` / `2.34x`), but vs `A7` arithmetic mean MSE is `1.00x` / `1.00x` (`A8_dual` `1.11x`/`1.08x`, `< 1.5x` dominated by `L30 o_proj`), while per-layer median MSE cut is `1.92x` / `1.94x` (`A8_dual` `1.97x`/`2.07x`) and KL cut vs `A7` is `1.81x` (2b) / `1.44x` (3b) (`A8_dual` `1.44x` / `1.87x`). |
| **`H4` (A-Priori Lean Cert)** | **`VERIFIED`** | Live Pure-`Init` Lean `4.36.0` verified: `233/233` library theorems (`[]` axioms, `leanchecker --fresh RC=0`) + `42/42` emitted real `SmolLM2-360M` a-priori certificate theorems (`[]` axioms, `leanchecker --fresh RC=0`, exact manifest-to-Lean byte parity). Strictly a-priori cal-only bounds (0 `X_eval` peeking, 0 ULP pad) hold on `100%` of layers: Tier 1 `A8` `24/24` med `1.809x` (max `2.071x`), `A8_dual` `24/24` med `1.585x` (max `1.848x`); Tier 2a `SmolLM2-360M` `A8` `16/16` med `1.383x` (max `2.502x`), `A8_dual` `16/16` med `1.638x` (max `2.687x`). |

| Kill Gate | Status |
|---|---|
| `KG-1` (Zero uncounted metadata bits; `A5` counts `64b`/layer seed; `A8 == A8_dual <= nom < A5`) | `True` |
| `KG-2` (`DI-2` drift cut vs `A4` `>= 2.0x` T1 & `>= 1.5x` T2a; strict vs `A7` mean MSE = `False`, T2a median layer vs `A7` = `True`) | `True` |
| `KG-3` (`DI-1` rescue vs `A4_rtn`; `A8` vs `A4_feistel` = `False`, `A8_dual` vs BOTH = `True`) | `True` |
| `KG-4` (Beat matched nulls `A5` & `A6` at `p < 0.01`: `2b=False`, `3b=False`) | `False` |
| `KG-5` (A-priori Lean `leanchecker --fresh` `[]` + `100%` layers `<= B_cert`, re-verified med slack `<= 3.0x`) | `True` |
| `KG-6` (In-script hygiene + `<2.5 GiB` RSS + R5 mutants; external 3x `-I` & `audit-check` required) | `True` |

## 2. Exact Operator Scope & Parameter Disclosures (`P1-4`, `P1-5`, `P1-8`, `P1-9`, `P1-10`)

- **Tier-1 Whitening Operator:** `left_full_layer: W_white @ (W_base + (M_g * delta_W) @ P_null) vs W_white @ W_base`.
- **Tier-2a Whitening Operator:** `left_edit_branch: W_base + W_white @ ((M_g * delta_W) @ P_null) vs W_base + standalone final-hidden W_white for PR/Margin@10`.
- **V1 Prereg Formula Note:** PREREG_PCWSC_V1.md:66 wrote right-multiplication W_white by typo; output covariance whitening is left-acting as stated in PREREG_PCWSC_V1.md:31 and Lean:1301-1325.
- **Unconfounded `A7` Control:** `Had.16.3 + Identity-Gram ActGram-EF (G = I) + Feistel` (same `compute_actgram_block16_gains` path with $G=I \implies U_{12}=0$).
- **Honest `A5` Bit Accounting:** `seeded_prng_64b_per_layer_counted (512b total across 8 layers; dense_fp16_equiv=4096b/layer; O(d^2) vs O(d log d) Had.16.3)` (`T1 2b A8=9/4` vs `A5=73/32`; `T2a 2b A8=2.01270` vs `A5=2.01278`).
- **Honest `A6` Trade-Off Disclosure:** In Tier 1, `A8`/`A8_dual` beat `A6` specifically on **`target_gain`** (`p=0.000244`), whereas `A6`'s random mask zeroes `87.5%` of causal edit sites, collapsing steering (`T1 2b 0.0587` vs `A8 0.4048` / `A8_dual 0.5928`) while mechanically lowering `A6` benign MSE (`T1 2b 0.0863` vs `A8 0.1840` / `A8_dual 0.4254`). In Tier 2a (`SmolLM2-360M`), `A6` achieves `2b MSE=423.09, tgt=+0.1244` and `3b MSE=136.55, tgt=+0.0468` (vs `A8 +0.1012`, `A8_dual +0.0374`).
- **Wishart `N_cal >= 8K` Regime:** Tier 1 uses `N_cal_fit=512` (`N_cal/K=8.0x`, `wishart_8k_satisfied=True`) + `N_cal_val=128` split-conformal holdout; Tier 2a operates in `sub_wishart_regularized (N_cal < 8K; ridge damp_frac=0.05 disclosed per layer)` (`12` cal_fit + `4` cal_val prompts, `0` overlap with `12` eval prompts).
- **Analytic `rho*` Diagnostic vs Actuated Crossover (`P1-1` / `P1-9`):** Main fixed-bitwidth dense arms (`A8`, `A8_dual`) execute `executed_dense_mode=full_quant_feistel` (`actual_quant_path=had163_actgram_ef_feistel_dense`), logging `compute_rho_star_decision` strictly as a post-hoc cal-only diagnostic (`diagnostic_rho_star_recommendation`: Tier 1 `24/24` `prune_plus_hi`, Tier 2a `16/16` `full_quant_feistel` matching executed dense mode across `8` layers). Separately, Tier 1 runs a `5`-point actuated multi-block crossover sub-experiment (`3` `prune_plus_hi` at `29/16 <= 9/4 bpw` + `2` `full_quant_feistel` at `9/4 bpw`, `executed_mode == selected_branch`, `100%` beating rejected branch on out-of-sample `X_test`).
- **V1 Baseline Provenance (`R1` Pre-Fix vs `R2` Post-Fix, `P1-2`):** `PREREG_AMENDMENT_V1_1.md:28-29` originally quoted the `2026-12-06T06:15Z` R1 pre-fix baseline (`N_CAL=192` / R1 Tier-2a split: T1 2b `A8=0.4058 < A4=0.6204`, 3b `0.5554 < 0.6344`, T2a 2b `+0.1757 < +0.3337`, `A4 PPL=174.253`, `A8=79.530`); current R2 post-`P1-7`/`P1-10` artifacts report T1 2b `A8=0.4048 < A4=0.6176`, 3b `0.5471 < 0.6339`, T2a 2b `+0.1055 < +0.2784`, `A4 PPL=179.754`, `A8=78.437`.

## 3. Tier 0 — Exact-Q Oracle & Pure-Init Lean 4.36.0 Certificate Scope

- **Oracle Class:** `exact` (`pcwsc_oracle.py`, AST-verified zero floats / zero `ast.Div` / strict import & dunder bans).
- **Lean Library (`lean/PCWSCCompositionCert.lean`):** `233` public theorems including Target-Cannibalization Obstruction & Dual-Gram Joint-Protection theorems (`sha256: d3f27688927aa34b3e50357dc168d9c52eecc6d95f024ca6fdc01af01e6c6581`).
- **Emitted Real-Model Certificate (`artifacts/smollm2_360m_cert.lean`):** certifies all `32` compiled layer-bitwidth certificates (`8` `SmolLM2-360M` layers x `2` bitwidths x `2` arms `A8`/`A8_dual`, `42` theorems, `sha256: adc1d28a2744d17e032ea08a358d6eb8cae3b1c9c8962946af18dad090827f23`).

## 4. Tier 1 & Tier 2a Key Quantitative Tables

- **Tier 1 `2-bit` (`A8=9/4`):** `A4` MSE=`6.2428` tgt=`0.6176` | `A8` MSE=`0.1840` tgt=`0.4048` SNR=`+7.27 dB` | `A8_dual` MSE=`0.4254` tgt=`0.5928` (`cos=0.9557`, `t_snr=+15.50 dB`, `q_snr=+12.09 dB`). `KG-4` vs `A5` at `N_cal=8K`: `p_drift=0.6714`, `p_snr=0.4617` (3b: `0.9822`, `0.1475`); `Had.16.3` retains `0`-extra-bit & `O(d log d)` addition-only hardware advantage over `A5`.
- **Tier 2a `SmolLM2-360M` Anchor (`A0`):** `PPL=75.643`, `PR=7.66 -> 40.61`, `Margin@10=+0.247 -> +0.732`; FP32 `A3 PPL=75.855`, `tgt=+0.0651`.
- **Tier 2a `2-bit` (`2.01270 bpw`):** `A2_rtn PPL=176.088`, `A2_feistel PPL=102.198`, `A4 PPL=179.754` (`KL=0.6165`, `tgt=+0.2784`), `A4_feistel PPL=96.976`, `A7 PPL=85.097` (`KL=0.0816`), `A8 PPL=78.437` (`KL=0.0452`, `MSE=425.24`, `tgt=+0.1055`), `A8_dual PPL=78.810` (`KL=0.0566`, `MSE=383.65`, `tgt=+0.0816`).
- **Tier 2a `3-bit` (`3.01270 bpw`):** `A2_rtn PPL=91.667`, `A2_feistel PPL=93.168`, `A4 PPL=92.251` (`KL=0.1002`, `tgt=-0.00005`), `A4_feistel PPL=92.978`, `A7 PPL=75.219` (`KL=0.0305`), `A8 PPL=76.617` (`KL=0.0212`, `MSE=138.29`, `tgt=+0.1012`), `A8_dual PPL=77.003` (`KL=0.0163`, `MSE=128.26`, `tgt=+0.0374`).

## 5. R5 Adversarial Mutants & Hygiene

- **R5 Planted-Fault Mutants Killed:** `30/30` (covering `KG-1..KG-6` + all closed P0/P1 regressions).
- **Hygiene:** `bare_asserts=0`, `oracle_zero_floats=True`, `py_allowlist_ok=True`, `stdlib_origin_ok=True`, `module_lock_ok=True`, `pycache=0`, `dot_lake=0`, `elf=0`, `rss_ok=True`.
