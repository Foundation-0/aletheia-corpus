# `Track S261 / EXP-Q129` Arm 4B Stage-1 Report — Pure-`Init` Lean 4.36.0 `PolymerLean` Theorem Pack

- **Track / Experiment / Arm:** `Track S261` / `EXP-Q129` / `arm4b_polymer_lean`
- **Novelty Tag:** `N0`
- **Execution Mode:** `CPU_ONLY`
- **Axiom Verification Mode:** `live_lean_isolated_tmp`
- **Anchor Verification Mode:** `expedition` (`parent_anchors_verified=true`)
- **Preregistration Anchor (`PREREG_Q129.md`):** `sha256:6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
- **Prior-Art Anchor (`PRIOR_ART_AND_GAP_AUDIT_Q129.md`):** `sha256:d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`
- **Arm-4B Addendum (`PREREG_Q129_ARM4B_POLYMER.md`):** `sha256:2f93a958039079681432d19763293a7872bcec5575af4a6049f0ffb3dbb86229`
- **Overall Stage-1 Pass (`in_script` gates):** `True`
- **Canonical Verdict Payload SHA-256:** `sha256:dd557be7ba59669e8c853ebcd4c51adbdb99346d030063287862efe84ee25e50`

## 1. Pure-`Init` Lean 4.36.0 Formalization & Axiom Audit

- Live isolated `/tmp` Lean compiler probe (`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`; `Lake version 5.0.0-src+611c117 (Lean version 4.36.0)`), `lake build` (`RC=0`, `0` warnings), and `VerifyAxioms.lean` (`RC=0`): **`400/400`** explicit public declarations audited (`278` zero-axiom, `36` `propext`-only, `2` `Quot.sound`-only, `84` `[propext, Quot.sound]`; `0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`/`trustCompiler`); full compiled-environment `Lean.collectAxioms` audit: `640` constants, `0` unaudited, `0` forbidden; live kernel-pinned milestone signatures: `18/18`; `packages=[]`.

| Module | Explicit Public Decls | Theorems | SHA-256 |
| :--- | :---: | :---: | :--- |
| `PolymerLean/FieldQ.lean` | `228` | `181` | `d9971f5fa09f03dd13a59a511064cda34d3cc37d0c8009c8c6cfd49a38d43064` |
| `PolymerLean/NonergodicBeliefSimplex.lean` | `45` | `20` | `4a552ec3789b935accb2b6a35ec44ab6eefd328bde20590d737d353097f2a7ea` |
| `PolymerLean/AffineBiasCollapse.lean` | `24` | `13` | `9eef0a9429cbca134b916720c1bd74e26976f09d3bacd7c84b9af1bb14d3e25a` |
| `PolymerLean/PrefixAttentionBypass.lean` | `29` | `11` | `aa0805a38b72dc8b596dc1baa53b9d183c3344d576a3da1e9dfa4d02b8763fd5` |
| `PolymerLean/PeriodicHarmonicQuantizationWarp.lean` | `74` | `41` | `e5999ab64144f065e18c96b757191c15594d36fa55feb2b2fe294ada44f8bb30` |

## 2. Independent Exact-`Q` (`Fraction` / `int`, 0-Float) Oracle Cross-Checks

- **Module 1 (`NonergodicBeliefSimplex`):** 2-width Bayesian posterior concentration `(1/2 -> 3/4 -> 9/10)`, `Var_total(r) = 1/2 = Var_between(1/4) + Var_within(1/4)`, asymmetric regrouping shift `Delta_between = -275/168 = Delta_within` (nonzero), parallel-branch `kappa_2 = 1/16 > 0` (`exact_pass=True`).
- **Module 2 (`AffineBiasCollapse`):** curved-arc dead-zone MSE `1` >= irreducible target variance `3/4` (optimal `b_dec` MSE `3/4`), threshold-independent 2nd-order jump `Delta^2 ReLU = 3/2 > 0` (`exact_pass=True`).
- **Module 3 (`PrefixAttentionBypass`):** unmasked `LT` conflict `3/2` = `rd_last (1/2) + rd_older (1)`; partial-prefix patching leaves `1/2` / `1` > 0; `rd_all = 0` cancels arbitrary prefix conflict (`v_clean != v_tgt`), while `FP` patching cancels conflict (`0`) under readout-aligned orthogonal donor transport (`v_donor != v_tgt`; misaligned donor leaves `1/3` > 0) (`exact_pass=True`).
- **Module 4 (`PeriodicHarmonicQuantizationWarp`):** `P=8` `Q[sqrt(2)]` Parseval energy `176`, `Block-H4` & `Sylvester H_16` exact orthogonal invariance `True`, non-aligned `step=2` cross-harmonic leakage `(P=4: 4, P=2: 4)`, outlier squared-error amplification `100x` (`exact_pass=True`).

## 3. Kill Gates & R5 Scientific Boundary Controls

| Kill Gate | Status | Verification Scope |
| :--- | :---: | :--- |
| `KG_P1_live_pure_init_lean_axioms` | **`PASS`** | `in_script` |
| `KG_P2_nonergodic_belief_simplex` | **`PASS`** | `in_script` |
| `KG_P3_affine_bias_collapse` | **`PASS`** | `in_script` |
| `KG_P4_prefix_attention_bypass` | **`PASS`** | `in_script` |
| `KG_P5_periodic_harmonic_quant_warp` | **`PASS`** | `in_script` |
| `KG_P6_r5_controls_and_hygiene` | **`PASS`** | `in_script_plus_external_cli_gates_required` |

- **`R5_S1` (Cross-block leak breaks face invariance):** `pass=True`, `leaked_mass=1/4`.
- **`R5_S2` (Nonzero firing avoids `b_dec` collapse):** `pass=True`, `tangent_diff=1`, `decoded_var=1/4`.
- **`R5_S3` (Single-anchor partial masks fail bypass kill):** `pass=True`, `rd_last=1/2`, `rd_older=1`.
- **`R5_S4` (Outlier protection eliminates amplification):** `pass=True`, `unguarded=100x`, `protected=1x`.

## 4. Required External CLI Verification Gates

- 3x -I bit-identical parity (-I -B, -I -O -B, -I -B -W error) on --check --test
- audit-check --scripts verify_polymer_lean.py --lean-audit --allow-project-import PolymerLean --strict-ancestors --safety-scan --include-host-hygiene
