# Preregistration Amendment `V1.1`: `EXP-PC-WSC-V1` Target-Cannibalization Obstruction, Dual-Gram `A8_dual`, & `P1-1..P1-12` Closures

- **Study ID:** `EXP-PC-WSC-V1` (Amendment `V1.1`, immutable companion to locked V1 protocol)
- **Timestamp (UTC):** `2026-12-06T06:25:00Z`
- **Status:** `AMENDMENT_V1_1_LOCKED` (written BEFORE executing any V1.1 `A8_dual` Tier-1 or Tier-2a runs; zero retroactive edits to locked `prereg_pcwsc_v1.json`)
- **Triggering Audit:** `AUDIT-COUNCIL-PCWSC-V1-DEC05` (`verification/reports/AUDIT_PCWSC_V1_DEC05.md`, `HOLD`, `P0: 1 | P1: 12 | P2: 8`)

---

## 1. Preregistration Lock Hash Reconciliation (`P1-6`)

The original locked V1 protocol remains **100% unmodified**. Two distinct serializations existed at Turn-0 registration (`AUDIT_LOG.md` `PREREG-EXP-PC-WSC-V1`):

| Lock File | Scope | Immutable SHA-256 |
|---|---|---|
| `studies/pc-wsc-v1/prereg_pcwsc_v1.json` | Internal study lock (includes internal expedition track/file refs) | `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19` |
| `Moissanite-Labs/pc-wsc:docs/experiments/pc-wsc-v1/prereg_pcwsc_v1.json` | Repo-sanitized public/team lock (stripped of internal expedition IDs, cited in `ISSUE_PCWSC_V1.md`) | `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312` |
| `studies/pc-wsc-v1/PREREG_PCWSC_V1.md` | Locked V1 prose protocol | `fcb3d341ddaf8770b77b8bd0cc3eea56a2852af70b9038d8791d557c2a0ce983` |
| `studies/pc-wsc-v1/prereg_amendment_v1_1.json` | Immutable V1.1 Amendment machine lock | *(recorded in `STAGE1_VERDICT.json` & `verification/AUDIT_LOG.md`)* |

---

## 2. Honest V1 `P0-1` Disposition: Target-Cannibalization Obstruction (`H1_V1_FALSIFIED_ON_TARGET_GAIN`)

We **do not** retroactively alter V1 `H1` or drop `target_gain` from its pre-registered 3-tuple `(benign_drift, target_gain, quant_SNR/PPL)`.

- **V1 `A8` Empirical Outcome (`[R1 Pre-Fix Baseline Provenance: 2026-12-06T06:15Z, AUDIT_PCWSC_V1_DEC05.md:54-56]`):** `G_benign`-only `ActGram-EF` (`A8`) is **FALSIFIED on V1 `H1`** (`H1_V1_FALSIFIED_ON_TARGET_GAIN`) under both the R1 pre-fix baseline and the R2 post-remediation re-run:
  - **R1 Pre-Fix Baseline (`2026-12-06T06:15Z`, pre-`P1-10` `N_CAL=192`, pre-`P1-7`/`P1-12` R1 Tier-2a split):** Tier 1 2-bit: `A8 target_gain = 0.4058 < A4 = 0.6204` (`0/12` seeds); 3-bit: `A8 = 0.5554 < A4 = 0.6344` (`0/12` seeds); Tier 2a `SmolLM2-360M` 2-bit: `A8 target_steering_gain = +0.1757 < A4 = +0.3337` (while `A4` collapses benign PPL to `174.253` vs `A8` `79.530`).
  - **R2 Post-Fix V1 Re-Run Erratum (`P1-10` `N_CAL=512=8K`, `P1-7`/`P1-12` streaming `bfloat16` `12+4/12` split; matches `STAGE1_VERDICT.json` & `STAGE1_REPORT.md:16,53`):** Tier 1 2-bit: `A8 target_gain = 0.4048 < A4 = 0.6176` (`0/12` seeds); 3-bit: `A8 = 0.5471 < A4 = 0.6339` (`0/12` seeds); Tier 2a `SmolLM2-360M` 2-bit: `A8 target_steering_gain = +0.1055 < A4 = +0.2784` (`A4` collapsed benign PPL `179.754` vs `A8` `78.437`).
- **Exact Mathematical Cause (Proved in Pure-`Init` Lean `4.36.0`):**
  Let $E = (M_g \odot \Delta W) P_{\mathrm{null}}$ be the nullspace-projected algebraic edit, so $E X_{\mathrm{benign}} = 0$ while $E X_{\mathrm{target}} \neq 0$. Weighting `ActGram-EF` solely by $G_{\mathrm{benign}} = \frac{1}{N_b} X_{b,\mathrm{cal}} X_{b,\mathrm{cal}}^\top$ drives quantization residuals $\epsilon_Q$ into $\ker(G_{\mathrm{benign}})$, which is the **exact subspace carrying $E$**. Consequently, a quantization error $\epsilon_Q = -\alpha E$ (including total erasure $\epsilon_Q = -E$) incurs **exact `0`** $G_{\mathrm{benign}}$-weighted loss while cannibalizing target steering.

---

## 3. V1.1 Pre-Registered Steelman Fix: Dual-Gram Joint-Nullspace `ActGram-EF` (`A8_dual`)

- **Operator Definition (Fixed Pre-Registered Hyperparameter — ZERO Eval Tuning):**
  $$G_{\mathrm{dual}} = G_{\mathrm{benign,cal}} + \lambda_{\mathrm{tgt}}\, G_{\mathrm{target,cal}}, \qquad \lambda_{\mathrm{tgt}} = 1.0$$
  where $G_{\mathrm{benign,cal}} = \frac{1}{N_{b,\mathrm{cal}}} X_{b,\mathrm{cal}} X_{b,\mathrm{cal}}^\top$ and $G_{\mathrm{target,cal}} = \frac{1}{N_{t,\mathrm{cal}}} X_{t,\mathrm{cal}} X_{t,\mathrm{cal}}^\top$ are computed **strictly from calibration splits disjoint from eval** (`0` overlap).
- **Exact Algebraic Guarantee (Proved in Pure-`Init` Lean `4.36.0`):**
  $$\operatorname{tr}\!\left(\epsilon_Q G_{\mathrm{dual}} \epsilon_Q^\top\right) = \frac{1}{N_b}\|\epsilon_Q X_{b,\mathrm{cal}}\|_F^2 + \lambda_{\mathrm{tgt}} \frac{1}{N_t}\|\epsilon_Q X_{t,\mathrm{cal}}\|_F^2.$$
  1. Any total or partial target cannibalization $\epsilon_Q = -\alpha E$ ($\alpha \neq 0$, $E X_t \neq 0$) incurs strictly positive dual penalty $\lambda_{\mathrm{tgt}} \alpha^2 \|E X_t\|_F^2 > 0$.
  2. Quantization residuals are redirected into the **joint nullspace** $\ker(G_{\mathrm{benign,cal}}) \cap \ker(G_{\mathrm{target,cal}})$.
  3. Zero extra stored bits (`0` metadata bits; encoder-only Cholesky EF + $H_{\mathrm{dual}}$-optimal FP16 row scale -> `effective_bpw(A8_dual) == effective_bpw(A4) == effective_bpw(A8)`).
- **V1.1 Falsifiable Hypothesis `H1_V1_1` (`A8_dual` Joint 3-Axis Dominance) vs `H0_1_V1_1`:**
  - **`H1_V1_1`:** At identical zero-extra-bit `effective_bpw`, `A8_dual` ($\lambda_{\mathrm{tgt}} = 1.0$) strictly beats `A4` simultaneously across **ALL 3 pre-registered dimensions** `(benign_drift, target_gain, quant_SNR/PPL)` on `12/12` (or `p < 0.01` paired permutation) Tier-1 seeds AND on real offline `SmolLM2-360M` Tier-2a (`2-bit` and `3-bit`).
  - **`H0_1_V1_1` (Null):** `A8_dual` fails on ANY of `(benign_drift, target_gain, quant_SNR/PPL)` in Tier 1 (`p >= 0.01`) or Tier 2a (`2-bit` or `3-bit`) -> log honestly (`PARTIAL` or `FALSIFIED`) without moving goalposts.

---

## 4. V1.1 Protocol Tightening Closing All 12 Confirmed `P1`s (`P1-1..P1-12`)

1. **`P1-1` & `P1-2` (`A7` Confound & `H3` vs `A7`):** `A7` executes the identical `compute_actgram_block16_gains` + `h_mat` + `block_gains` pipeline with exact Euclidean Identity Gram $G = I$ (`Had.16.3 + Identity-EF + Feistel`), isolating Gram weighting alone (noting algebraically that $R I R^\top = I \implies U_{12} = 0$, proving non-trivial OBQ/ActGram feedback arises strictly from Gram anisotropy). Both `vs A4` and `vs A7` ratios (layer MSE and KL) are evaluated verbatim against `1.5x`/`2.0x` without hiding `< 1.5x` gaps.
2. **`P1-3` (`H2` / `DI-1` Full $2 \times 2$ Control):** Add `A2_feistel` alongside `A2_rtn`, `A4` (`A4_rtn`), and `A4_feistel` in BOTH Tier 1 and Tier 2a; report `DI-1` whitening penalties and `A8`/`A8_dual` rescues separately vs `A4_rtn` AND `A4_feistel` (never hiding `< +2.0 dB` gaps).
3. **`P1-4` (`A6` MSE vs Target Steering Qualification):** Always report `A6`'s lower `benign_mse` alongside its collapsed `target_gain`, qualifying `A8`/`A8_dual` beats `A6` specifically on `target_gain`.
4. **`P1-5` (`A5` `q_rand` Bit Accounting):** `A5` uses a seeded per-layer PRNG `q_rand` with `extra_bits = 64` explicitly counted in `compute_bit_budget` (also logging the `4096`-bit dense FP16 storage cost and $O(d^2)$ dense multiply vs $O(d \log d)$ addition-only `Had.16.3`); `uncounted_bits = 0` across ALL quantized arms, and `effective_bpw(A8), effective_bpw(A8_dual) <= nominal_bpw < effective_bpw(A5)`.
5. **`P1-6` (Lock-Hash Reconciliation):** Both V1 hashes (`624450...` study internal, `1a9650...` repo sanitized) and V1.1 amendment hash are cross-referenced across `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `ISSUE_PCWSC_V1.md`, and `PCWSC_V1_ENGINE_RECEIPT.md`.
6. **`P1-7` (`< 2.5 GiB` CPU RSS Enforcement):** Stream one layer at a time, load with `low_cpu_mem_usage=True`, capture only final hidden state via hook, micro-batch eval prompts, and explicitly gate `peak_rss_mib < 2560.0` in `pcwsc_verify.py`.
7. **`P1-8` (`W_white` Operator Scope Clarity):** Explicitly record exact operator form per tier: Tier 1 left-whitens full layer $W_{\mathrm{white}}(W_{\mathrm{base}} + (M_g \odot \Delta W)P_{\mathrm{null}})$ against $W_{\mathrm{white}} W_{\mathrm{base}}$; Tier 2a left-whitens only the edit branch $W_{\mathrm{base}} + W_{\mathrm{white}}((M_g \odot \Delta W)P_{\mathrm{null}})$ against $W_{\mathrm{base}}$ (matching `PCWSCCompositionCert.lean:1301-1325` and preserving the unedited transformer residual frame) plus standalone final-hidden whitening for `PR`/`Margin@10`, documenting the right-placement typographical error in V1 `PREREG_PCWSC_V1.md:66`.
8. **`P1-9` (Cal-Only Analytic $\rho^*$ Diagnostic + Actuated Multi-Block Crossover Sub-Experiment — R2 Scope Clarification):** Main fixed-bitwidth dense arms (`A8`, `A8_dual`) execute `executed_dense_mode = full_quant_feistel` across all `12` Tier-1 seeds (`N_cal=512`) and all `8` Tier-2a `SmolLM2-360M` layers at equal `effective_bpw`, while logging `compute_rho_star_decision` strictly as a **post-hoc cal-only $\rho^*$ crossover diagnostic** (`diagnostic_rho_star_recommendation`: Tier 1 `24/24` `"prune_plus_hi"` due to heavy-tailed `alpha_lo_cal`, vs Tier 2a `16/16` `"full_quant_feistel"` matching executed dense mode). Separately, Tier 1 runs a **dedicated actuated multi-block/MoE-style crossover sub-experiment** (`rho_star_crossover_sweep`, `5` tail-energy regimes) where `executed_mode == selected_branch` genuinely actuates `prune_plus_hi` (`29/16 <= 9/4 bpw` with `128b` block-mask counted in `KG-1`) vs `full_quant_feistel` (`9/4 bpw`) and beats the rejected branch on out-of-sample `X_test`.
9. **`P1-10` (Wishart `N_cal >= 8K` Boundary & Disclosure):** Set Tier-1 `N_CAL = 512 = 8 * K_IN` (`K_IN = 64`, satisfying `N_cal >= 8K` exactly), and explicitly log `N_cal / K`, `wishart_8k_satisfied`, and ridge damping `damp_frac` for both Tier 1 (`8.0x`, `damp_frac=0.02`) and Tier 2a (`~0.46x` at `K=960`, `~0.17x` at `K=2560`, sub-Wishart regularized `damp_frac=0.05`).
10. **`P1-11` (Verifier Completeness):** Serialize and exact-$\mathbb{Q}$ verify ALL `24/24` Tier-1 `A8` + `24/24` `A8_dual` certs and ALL `16/16` Tier-2a `A8` + `16/16` `A8_dual` certs; derive all slacks, budgets, and kill gates strictly from raw verified records (zero unused slack variables, zero trusted summary booleans); cross-check manifest `emp_drift_f` against `per_layer_benign_mse`.
11. **`P1-12` (Strict A-Priori Cal-Only `BandCert` & Explicit `KG-4 @ 2b/3b`):** Construct `BandCert` and `B_cert` via `build_apriori_cal_cert` strictly from `X_cal` ONLY (using internal cal-only 4-fold cross-calibrated spectral envelope + residual tail bound; function signature does NOT accept `X_eval`, zero ULP padding!). Evaluate `E_emp` on disjoint `X_eval` afterwards and report exact honest coverage (`%` layers `E_emp <= B_cert`) and actual slack (`<= 3.0x`), re-emitting `artifacts/smollm2_360m_cert.lean` verified by `leanchecker --fresh RC=0`. Explicitly evaluate and report `KG-4` at BOTH `2-bit` and `3-bit`.
