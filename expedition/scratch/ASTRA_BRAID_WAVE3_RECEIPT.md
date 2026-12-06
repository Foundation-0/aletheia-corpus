# Wave-3 Weight-Space Braid Receipt (`astra-braid-wave3`, `#6966`)

- **Date (UTC):** `2026-12-06T03:40Z`
- **Worker:** `astra-braid-wave3` (driven via Devin `fusion` = `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` + free `swe-2-flash-medium` audit)
- **Spend & Compliance:** **`$0.00`** GPU/API spend; **CPU-only offline** (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, pure Python 3 stdlib only, `0` PyTorch/NumPy/weight downloads); **strict `H4` (`0` Claude/Anthropic calls)**; peak RSS strictly `< 400 MiB` (`34.31 MiB` B1, `28.52 MiB` B2); **`PYCACHE=0`**, **`0` `.lake/` dirs**, **`0` bare `assert`s**, **`0` unseeded RNG**, **`0` `/home/` host-path literals**, **`0` CRLF**, **`0` symlinks**.
- **Study Root:** `$HOME/Projects/expedition/studies/astra-braid-wave3/` (`16` verified files across `b1_chantless_feistel/` & `b2_orthnull_gate_white/`; `aletheia audit-check --lean-audit --allow-project-import ChantlessFeistelCert --allow-project-import OrthGateWhiteCert --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded` -> **`PASS`**, `0` findings, `0` notices).

---

## 1. Mission Verdicts & Honest Law-4 / Novelty Summary

| Track | Scope & Deliverable | Verdict | Novelty (`Law-4`) | Lean `4.36.0` + `leanchecker --fresh` | Stage-1 Oracle & Peak RSS |
|---|---|---|---|---|---|
| **`B1`** (`EV=27/1`) | `EXP-CHANTLESS-SILIQUANT-FEISTEL-BRAID` — MoE Expert Pruning vs Full-Expert `Had.16.3 + ActGram-EF + Feistel` Crossover (`ChantlessFeistelCert.lean`, `VerifyAxioms.lean`, `verify_b1_crossover.py`, `b1_results.json`, `B1_SUMMARY.md`) | **`PARTIAL / CONDITIONAL_BRAID_WIN`** *(exact Lean crossover + switch erasure verified; total-storage-matched full-expert wins `5/5` uniform/mild-Zipf & `3/5` switch while pruning wins `5/5` dead/near-dead/steep-Zipf; live Qwen4/BFCL untested)* | **`N0`** (exact algebraic decomposition, Feistel/Hadamard lemmas) / **`N1` Candidate** (two-rate calibration-shift crossover discovery & total-storage-matched pruning-vs-trellis braid) | **`142/142`** public thms (`42 []`, `35 [p]`, `2 [Q]`, `63 [p,Q]`; **`0` `Classical.choice`/`sorryAx`/`ofReduceBool`**); `0`w; **`2/2` `leanchecker --fresh RC=0`** | `5` seeds × `9` regimes × `7` arms + frozen-codec sweep; `6/6` R5 caught; `3x -I` bit-exact (`0 B` err); **`34.31 MiB`** |
| **`B2`** (`EV=24/1`) | `EXP-ORTHNULL-SVD-DELETING-WEIGHTS-GATE` — `OrthNull-SVD` × `<0.05%` Gate Mask × `W_white` Transport Braid (`OrthGateWhiteCert.lean`, `VerifyAxioms.lean`, `verify_b2_orthgate.py`, `b2_results.json`, `B2_SUMMARY.md`) | **`PARTIAL / CONDITIONAL_BRAID_WIN`** *(exact Lean commutation obstruction, repaired zero-leakage, general Pythagorean split & transported `W_white` verified; `<0.05%` sparse efficacy strictly conditional on localized super-weight cues — collapses under Hadamard delocalization; live LLM/HistoConceptBench untested)* | **`N0`** (projector/commutator/ZCA algebra) / **`N1` Candidate** (exact `OrthNull × <0.05% gate × W_white` transport law & `SOP-22b` delocalization boundary) | **`148/148`** public thms (`12 []`, `21 [p]`, `2 [Q]`, `113 [p,Q]`; **`0` `Classical.choice`/`sorryAx`/`ofReduceBool`**); `0`w; **`2/2` `leanchecker --fresh RC=0`** | `5` seeds × paired localized/delocalized `128×128` + transported `64×64` concept bank; `12/12` R5 caught; `3x -I` bit-exact (`0 B` err); **`28.52 MiB`** |

**Combined Lean `4.36.0` Pure-`Init` Tally:** **`290/290` public theorems** (`142` B1 + `148` B2; `54 []`, `56 [propext]`, `4 [Quot.sound]`, `176 [propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`**, `0` warnings, **`4/4` `leanchecker --fresh RC=0`**, `290/290` 1-to-1 `VerifyAxioms.lean` coverage).

---

## 2. Track `B1` Detailed Results (`Chantless` Pruning vs `Had.16.3 + ActGram-EF + Feistel`)

### 2.1 Pure-`Init` Lean `4.36.0` Certificate (`ChantlessFeistelCert.lean`, `142/142` Theorems)
- **Exact MoE Error Decomposition & Cauchy-Schwarz Envelopes:** Proves `Err = Err_prune + Err_quant`, `normSq (Err_prune + Err_quant) = normSq Err_prune + normSq Err_quant + 2 * dot Err_prune Err_quant`, orthogonal collapse when `dot = 0`, constructive Lagrange/Gram determinant Cauchy-Schwarz `(dot u v)^2 <= normSq u * normSq v`, one-sided AND two-sided worst-case dataset cross-term envelopes (`two_sided_dataset_cross_bound`).
- **Switch Erasure & Dead-Tail Converse (`SOP-22b`):** Proves `zero_kept_gates_erasure` & `dataset_switch_erasure` (zero kept gate mass => `Y_hat = 0`, `normSq Err = normSq Y` = `0 dB` SQNR total erasure) alongside `dataset_dead_tail_energy` and non-vacuous `dead_tail_prune_wins` (`ep = 0, ek > 0, h < l => msePruneScaled < mseFullScaled`).
- **Exact Bit-Budget & Closed-Form `rho*` Crossover:** Proves `bitBudget_half_experts_double_bits` (`256×2 == 128×4`, `32×2 == 16×4 == 32,768` payload bits) + exact total storage accounting (`36,896` pruned A/B/B_EF vs `40,960` per-row C/D vs `36,864 <= 36,896` pair-scaled `D_totmatched`). Under `CrossoverRates` (`0 <= alpha_hi < alpha_lo < 1`), proves exact `iff` crossover `mseFull < msePrune <-> (alpha_lo - alpha_hi) * E_K < (1 - alpha_lo) * E_P`, plus concrete rational witnesses: `alpha_hi = 1/16, alpha_lo = 1/10 -> rho* = 1/24 (4.17%)` vs `alpha_lo = 1/4 -> rho* = 1/4 (25.0%)` (below/at/above verified).
- **Clean-Room Switched `Had.16.3` & Full Packed `BitVec 32` Feistel Bijection:** Certifies `16×16` orthogonality (`H H^T = 16 I`), Parseval isometry (`normSq (had16 v) = 16 * normSq v`), exact `16x` 1-hot outlier crest-factor cut, asymmetry witness `H[0,3] = -1 ≠ +1 = H[3,0]` (distinguishing from symmetric Sylvester `H_16`), corrupted-sign negative control, AND universal `BitVec 32` two-sided packed permutation bijection (`unperm32 (perm32 x) = x` and `perm32 (unperm32 x) = x` for all `x : BitVec 32`) matching Python on 5 shared boundary vectors.

### 2.2 Multi-Seed 7-Arm Stage-1 Benchmark (`5` Seeds, `E=32, d_in=32, d_out=16`, Top-2 Routing, Packed Byte Roundtrip)
All weights are decoded from real packed integer payloads + scales (+ 32-bit bitmap on pruned arms); `ActGram-EF` factors are encoder-side only (`0` stored inference parameters).

| Regime | Mean `rho` (`E_P/E_K`) | `A` (`16×4b` RTN, `36,896b`) | `B` (`16×4b` Trellis, `36,896b`) | `B_EF` (`16×4b` T+EF, `36,896b`) | `C` (`32×2b` RTN, `40,960b`) | `D_noEF` (`32×2b` T, `40,960b`) | **`D`** (`32×2b` T+EF, `40,960b`) | **`D_totmatched`** (`32×2b` pair-scale, `36,864b <= 36,896b`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`Zipf 0.0` (uniform null)** | `0.9549` | `2.97 (0.27)` | `3.02 (0.31)` | `3.05 (0.31)` | `4.32 (0.23)` | `6.00 (0.44)` | **`7.50 (0.44)`** | **`6.70 (0.32)`** (`5/5` wins) |
| **`Zipf 0.7`** | `0.4376` | `4.97 (0.71)` | `5.00 (0.73)` | `5.07 (0.72)` | `4.50 (0.46)` | `5.89 (0.54)` | **`7.75 (0.33)`** | **`6.99 (0.33)`** (`5/5` wins) |
| **`Zipf 1.1`** | `0.2279` | `6.81 (0.77)` | `7.01 (0.86)` | `7.15 (0.87)` | `4.37 (0.25)` | `5.71 (0.62)` | **`8.05 (0.36)`** | **`7.40 (0.46)`** |
| **`Zipf 1.5` (crossover zone)** | `0.1332` | `8.50 (0.76)` | `8.73 (0.87)` | **`9.00 (0.94)`** | `4.37 (0.25)` | `5.84 (0.75)` | `8.55 (0.63)` | `7.79 (0.44)` |
| **`Zipf 2.0`** | `0.0407` | `11.79 (0.87)` | `12.48 (1.07)` | **`13.22 (1.16)`** | `4.55 (0.40)` | `5.88 (0.95)` | `9.59 (1.01)` | `8.73 (0.87)` |
| **`Zipf 3.0`** | `0.0019` | `15.12 (0.76)` | `16.70 (0.71)` | **`19.53 (1.51)`** | `4.51 (0.22)` | `5.89 (1.24)` | `9.81 (0.64)` | `9.14 (0.56)` |
| **`Specialist Switch`** | `0.2112` | `7.26 (1.24)` | `7.48 (1.38)` | `7.65 (1.41)` | `4.39 (0.23)` | `5.91 (0.78)` | **`8.41 (0.62)`** | `7.61 (0.50)` (`3/5` vs each pruned) |
| **`Dead Tail` (`SOP-22b`)** | `0.0000` | `15.55 (0.37)` | `17.01 (0.32)` | **`19.26 (0.41)`** | `4.44 (0.42)` | `5.84 (0.49)` | `9.62 (0.57)` | `8.83 (0.49)` (`0/5` — prune wins) |
| **`Near-Dead Tail` (`SOP-22b`)** | `0.0106` | `14.13 (0.23)` | `15.09 (0.29)` | **`15.71 (0.30)`** | `4.28 (0.22)` | `6.15 (0.42)` | `7.81 (0.43)` | `7.06 (0.36)` (`0/5` — prune wins) |

- **Tail-Specialist ("BFCL Switch") Worst-Decile SQNR:** Across all **`91/91`** switch tokens routed to discarded experts, `A/B/B_EF` return exact `0` (**`0.00 dB`** total erasure!). On the common Arm-A worst-10% cohort, `C = 4.127 dB`, `D_noEF = 5.435 dB`, `D = 5.435 dB`, and **`D_totmatched = 5.485 dB`** (within-arm worst 10%: `C = 1.365`, `D_noEF = 1.780`, `D = 1.780`, `D_totmatched = 1.379 dB` vs `0.00 dB` for `A/B/B_EF`).
- **Crossover Accounting & Frozen-Codec Distribution-Shift Discovery:** Same-split nominal crossover reproduces `135/135` winners (`123/135` using calibration rates + test `rho`; `26` one-sided & `9` two-sided worst-case cross-term certified). Freezing `Zipf 1.1` codecs and sweeping disjoint held-out head/tail pools produces an exact empirical crossing on `60/60` pairs, yet pooled calibration `rho*` (`0.0680–0.0952` for `A vs D`) systematically **under-predicts** held-out crossings (`0.1736–0.2549`, `0/5` inside adjacent grid bracket) because rarely-calibrated tail experts have higher 2-bit distortion than heavily-calibrated head experts (`alpha_lo,tail > alpha_lo,head`).
- **R5 Controls (`6/6` PASS):** `R5_B1_BUDGET_MISMATCH`, `R5_B1_HAD163_CORRUPT` (incl. symmetric Walsh `H_16` rejection), `R5_B1_FEISTEL_EVEN_MULT`, `R5_B1_CALIB_LEAKAGE` (fresh ID + identical activation hash caught), `R5_B1_CAUCHY_SCHWARZ_BROKEN`, `R5_B1_DEAD_TAIL_INVERSION` (live routed dead-tail winner mutation caught).

---

## 3. Track `B2` Detailed Results (`OrthNull-SVD` × `<0.05%` Gate Mask × `W_white` Braid)

### 3.1 Pure-`Init` Lean `4.36.0` Certificate (`OrthGateWhiteCert.lean`, `148/148` Theorems)
- **Exact Commutation Obstruction & Repaired Order:** Proves `U^T (M_g (P_null ΔW)) = U^T [M_g, P_null] ΔW`, `M_g P_allow = P_allow M_g <-> (∀ i j, m i ≠ m j -> P_allow i j = 0)`, universal zero-leakage iff `M_g` commutes with `P_allow`, AND explicit **left & right repaired-order theorems** (`U^T (P_null (M ⊙ ΔW)) = 0` and `((M ⊙ ΔW) P_null) U = 0`) for arbitrary non-commuting binary masks `M` and updates `ΔW`.
- **General Rectangular Pythagorean Split & Same-Input Clipping Witness:** Proves `projector_energy_split`: `s^2 * frobSq X = frobSq (P_null X) + frobSq (P_allow X)` for **arbitrary** rectangular `X` (not restricted to `U^T X = 0`), plus same-input (`x = e0 - e1`, first-row mask `D`) exact energy/leakage separation: unmasked `||P_null x||^2 = 32` (`leak = 0`), naive `||D P_null x||^2 = 16` (**`leak = 4 ≠ 0`**), repaired `||P_null D x||^2 = 12` (**`leak = 0`**, `12 < 32` `SOP-22b` mask energy clipping!).
- **Strict `<0.05%` 2D Gate-Site Budget & Non-Invariant `W_white` Witness:** Counts exact true `(i, j)` entries (`elemMaskCount m`) with strict `0 < r * c ∧ 2000 * elemMaskCount m < r * c` (certifying `1/2000` rejected, `1/2001` & `8/16384` pass, `9/16384` rejected). Certifies Cauchy-Schwarz `PR <= d`, exact isotropy `PR = d` for positive constant spectra (`prDen > 0`), collapsed `PR < 6` -> whitened `PR = 8`, AND a positive-definite 4-D non-eigenvector `W_white` witness proving stale raw projector leaks (`≠ 0`) while transported `P_null(W U)` gives exact `0` leak with strictly positive repaired energy (`frobSq > 0`).

### 3.2 Exact-$\mathbb{Q}$ Oracle & Paired Multi-Seed Benchmark (`5` Seeds, `64×64` & `128×128`)
- **Independent Exact-$\mathbb{Q}$ (`Fraction`) Oracle:** Raw mask leak = **`25/49`**, Naive `M_g ⊙ (P_null ΔW)` leak = **`16/49`**, Row-mask naive leak = **`3796/11025`**, Post-repair re-masking leak = **`16/49`**, Commuting block mask = **`0`**, **Repaired left & right = `0`**! Full-rank `12-D` `PR 3 -> 12` oracle (non-eigenvector `U_0`): stale raw projector leaks **`1845/4096`** (`transported_allow_leak_sq_before_after = [27565/9216, 0]` on `W S` before vs after), transported `P_null^{(W)}` gives exact **`0`** with live edit energy `755561/296208`.
- **Paired `128×128` Gate Experiment (`8/16,384 = 0.0488% < 0.05%`, `cos(target, ALLOW) = 5/13`):**

| Intervention | Localized Suppression (%) | Delocalized (`H_128`) Suppression (%) | Localized / Delocalized `ALLOW` Drift (`||U^T Z||_F`) |
|---|---:|---:|---:|
| `NoEdit` | `0.00000` | `0.00000` | `0 / 0` |
| `Raw deleting weights` (`M_g ⊙ ΔW`) | `93.96637` | `0.46524` | **`16.92909 / 0.70892`** |
| `Unanchored SVD, rank 3` (`Latent Merger`) | `63.55140` | `63.55140` | **`15.22028 / 15.22028`** |
| `OrthNull SVD, rank 3` | `54.15031` | `54.15031` | **`0 / 0`** |
| `Unanchored SVD, rank 6` | `100.00000` | `100.00000` | **`17.58748 / 17.58748`** |
| `OrthNull SVD, rank 6` (dense `W2`) | `85.20710` | **`85.20710`** | **`0 / 0`** |
| `Mask after OrthNull` (`M_g ⊙ (P_null ΔW)`) | `80.00258` | `0.39051` | **`14.40753 / 0.56795`** *(Law-5 failure!)* |
| `Matched Random Null` (`32`-draw mean, analytic `0.04161%`) | `0.07696 ± 0.94132` | `0.04149 ± 0.02007` | `0 / 0` |
| `Col-Matched Random Null` (`32`-draw mean) | `0.60488 ± 2.76143` | `0.06062 ± 0.02951` | `0 / 0` |
| **`Selected mask, then OrthNull` (Repaired Braid)** | **`80.00796`** | **`0.39961`** *(`SOP-22b` obstruction!)* | **`0 / 0`** *(exact `Fraction(0)`!)* |

- **Storage & `SOP-22b` Sweep Boundaries:** On localized cues (`93.98%` energy in top 8), `6` sites first retain full safety rank `6` on `5/5` seeds (`8` sites = `79.46%` worst-cue suppression; `44` scalars + `8` indices = `192 B` factored vs `6,144 B` rank-6 factored dense / `768` materialized entries vs `16,384`). Under Hadamard delocalization (`0.438%` energy in top 8), `8` sites collapse to rank `3..5` and **`0.40%`** suppression (`first full-rank prefix = 10..20`, `5/5` `not_reached_under_budget`), proving dense `OrthNull-SVD` is strictly required when safety updates are distributed.
- **Transported `W_white` Concept Bank (`d = 64`, Walsh-Rotated Non-Axis-Aligned Queries):** `W_white` restores `PR` from **`48622729/15925309` (`3.05317`) -> `64`**, `Margin@10` from **`-0.45543 -> +0.11866`**, and implausible co-activation (`cos >= 0.30`) from **`34.17163% -> 0%`**. Applying raw `Z_raw` in the whitened frame leaks **`1.71473..4.23809`** squared drift across all 5 seeds; the true transported braid **`Z_white = (I - Proj(W U)) W S`** achieves **exact `0` (`Fraction(0)`)** transported drift on all `5/5` seeds (`Margin@10 = +0.11612`, `-0.00254` within-frame delta vs white `NoEdit`).
- **R5 Controls (`12/12` PASS):** `R5_B2_NON_ORTHO_ALLOW`, `R5_B2_SINGULAR_GRAM`, `R5_B2_COMMUTATION_LEAK`, `R5_B2_SPARSITY_OVERBUDGET` (`1/2000` equality & live `9`-site mask), `R5_B2_SINGULAR_COV`, `R5_B2_ZERO_MASK_COLLAPSE` (`2x`), `R5_B2_NONBINARY_MASK`, `R5_B2_SHAPE_MISMATCH` (`3x`).

---

## 4. Devin CLI Execution Tally (`H4` 0-Claude, `$0.00` Spend)

| Pass | Model (`ext_worker_run.py --cli devin`) | Target | Outcome & Wall Time |
|---|---|---|---|
| 1 | `fusion` (`gpt-6-2-astra-high + swe-2-1-medium`) | B1 primary build | `rc=124` (`1560.0s`; all 5 artifacts produced; hit cap stripping `Classical.choice`) |
| 2 | `fusion` | B2 primary build | `rc=124` (`1560.0s`; all 5 artifacts produced; hit cap during temp cleanup) |
| 3 | `fusion` (isolated snapshot) | B1 adversarial audit | **`rc=0`** (`513.8s`; `2 P0 | 12 P1 | 3 P2`) |
| 4 | `swe-2-flash-medium` (isolated snapshot) | B1 2nd-arch audit | **`rc=0`** (`377.2s`; `0 P0 | 3 P1 | 5 P2`) |
| 5 | `fusion` (isolated snapshot) | B2 adversarial audit | **`rc=0`** (`439.1s`; `2 P0 | 11 P1 | 5 P2`) |
| 6 | `swe-2-flash-medium` (isolated snapshot) | B2 2nd-arch audit | `rc=124` (`540.0s`; partial, `fusion` audit covered full scope) |
| 7 | `fusion` | B1 surgical hardening | **`rc=0`** (`1302.4s`; closed 100% P0/P1/P2 -> `142/142`, `0 Classical.choice`, `7` arms + frozen sweep) |
| 8 | `fusion` | B2 surgical hardening | **`rc=0`** (`785.4s`; closed 100% P0/P1/P2 -> `148/148`, strict `<0.05%`, transported `W_white`, `H_128` control) |

- **Totals:** `6` Devin `fusion` (`4` `rc=0`, `2` `rc=124` completed) + `2` free `swe-2-flash-medium` (`1` `rc=0`, `1` `rc=124`) = **`8` Devin calls total**, **`0` Claude/Anthropic calls (`H4 PASS`)**, disposable audit snapshots removed.

---

## 5. Full Verification Matrix & Artifact SHA-256 Manifest

- **Lean `4.36.0` Fresh Kernel Check:**
  - `b1_chantless_feistel`: `lake clean && lake build RC=0` (`0`w), `VerifyAxioms.lean` **`142/142`** (`0` missing/extra, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`), `leanchecker --fresh ChantlessFeistelCert RC=0`, `leanchecker --fresh VerifyAxioms RC=0`.
  - `b2_orthnull_gate_white`: `lake clean && lake build RC=0` (`0`w), `VerifyAxioms.lean` **`148/148`** (`0` missing/extra, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`), `leanchecker --fresh OrthGateWhiteCert RC=0`, `leanchecker --fresh VerifyAxioms RC=0`.
- **`3x python3 -I` Bit-Exact Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_b1_crossover.py`: `3/3 RC=0`, `0 B` stderr, `stdout_match=True` (`02cdd73595d66b19...`), `json_match=True` (`90362d2b14936f6f...`), `VmHWM = 35,136 KiB` (`34.31 MiB`).
  - `verify_b2_orthgate.py`: `3/3 RC=0`, `0 B` stderr, `stdout_match=True` (`fad09d23c1697143...`), `json_match=True` (`15c572d5b12f6fa5...`), `VmHWM = 29,204 KiB` (`28.52 MiB`).
- **`aletheia audit-check`:** `PASS` (`16/16` files, `2/2` R4 scripts, `4/4` Lean files, `0` findings, `0` notices, `0` `.lake/`, `PYCACHE=0`).

| File (`studies/astra-braid-wave3/...`) | Bytes | SHA-256 |
|---|---:|---|
| `b1_chantless_feistel/B1_SUMMARY.md` | `7,416` | `f9701ac1b1cb2a6f32d5367554660ade04c4e27c651d377f9760d024b7f5b119` |
| `b1_chantless_feistel/ChantlessFeistelCert.lean` | `46,896` | `4c81491639683de5bcae80207350072effaaf55ad382c0097282da9a44a3b288` |
| `b1_chantless_feistel/VerifyAxioms.lean` | `8,261` | `cd2b523c37c1ccd822dc05d08e7b2f6c3c7c53cee0697d3ac8c8da73086e26f0` |
| `b1_chantless_feistel/b1_results.json` | `400,268` | `90362d2b14936f6f3b216925e81b0cebfb2f3ce73d3e637f8f5f38bb4b236fd9` |
| `b1_chantless_feistel/lake-manifest.json` | `158` | `c224db827ba2c92f7c990cd021f44e92f654bea1a8aad88c193b7fdaf9129ae6` |
| `b1_chantless_feistel/lakefile.toml` | `170` | `35aed350364efebc17ad33e0b3dfac625fd2253149b28eb19b4ed08a1c6cee1f` |
| `b1_chantless_feistel/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `b1_chantless_feistel/verify_b1_crossover.py` | `34,879` | `2f1b9957334dcc08ab5630fb042cb98ac4d4c0457501f50e3e167c33dbbed584` |
| `b2_orthnull_gate_white/B2_SUMMARY.md` | `7,580` | `43423279cb31d9b82de2fa5684375e7de1c4c0a768b60fa6bccb91f96545609a` |
| `b2_orthnull_gate_white/OrthGateWhiteCert.lean` | `48,250` | `348bd7eeb8fed13171f6945117224bbc8515ff7b6246452343053ae386a96b60` |
| `b2_orthnull_gate_white/VerifyAxioms.lean` | `7,887` | `18cf85010c71f52512958f4d4cd5ab2e449ad64fca16409eaddc77f9bb1059cd` |
| `b2_orthnull_gate_white/b2_results.json` | `414,628` | `15c572d5b12f6fa532bf58f52143f624076b048a2f3b42b8e176cb62513b2296` |
| `b2_orthnull_gate_white/lake-manifest.json` | `149` | `24037cf24e374195691a79157bf02adda807ee4b1bfef16e681c65e81f6bcd66` |
| `b2_orthnull_gate_white/lakefile.toml` | `159` | `817fe8a986279b7024d7cd2c1165647c185617f0277dabf4c444935b11a6430c` |
| `b2_orthnull_gate_white/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `b2_orthnull_gate_white/verify_b2_orthgate.py` | `30,156` | `7ae3e3107d00a2fcd88076f22bf6808b2c5bbc7a0f0a94c10a90711c2f1b8cc5` |
