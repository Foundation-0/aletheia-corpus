# `PREREG_Q129_ARM4B_POLYMER` (`Track S261 / EXP-Q129`) — Arm 4B (`Q129-Arm3-E / E3`) Pure-`Init` Lean 4.36.0 `PolymerLean` Addendum

- **Track / Experiment / Arm ID:** `Track S261` / `EXP-Q129` / `arm4b_polymer_lean` (`PolymerLean`, instantiating `Q129-Arm3-E / E3` `KG_3E_4`)
- **Governance Status (`SOP-12` / `Law 4`):** Per-arm traceability addendum staged exclusively inside `arm4b_polymer_lean/`. Sealed parent anchors `../PREREG_Q129.md` (`6bde60c6...`) and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`) and sibling arms `arm1..arm4_gl_gauge_theory/` remain **strictly read-only and untouched**.
- **Novelty Accounting (`Law 4`):** **`N0`** (strictly locked at `N0`; constructive Pure-`Init` formalization & obstruction boundary verification only; does NOT authorize external publication/uploads).
- **Execution Constraint:** Strictly **`CPU_ONLY`** (`0` GPU launches, `0` model weights, `0` `.lake` / `__pycache__` / ELF / symlink / CRLF leftovers).

---

## 1. Read-Only Sealed Parent Anchors

| Parent Anchor (Relative to Track Root) | Verified SHA-256 | Status |
| :--- | :--- | :--- |
| `../PREREG_Q129.md` | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` | Read-only, untouched |
| `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` | `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` | Read-only, untouched |

---

## 2. Zero-Duplication Boundary Against Sibling Lean Packages

- `arm1_smooth_dag_theory/lean/` (`TransverseDAG`, `191` decls): SP-DAG cumulants, bilinear curl, DAG gauge obstructions.
- `arm4_gl_gauge_theory/lean/` (`GLGaugeTheory`, `315` decls): `GL(d)` dual factorization, Procrustes lower bounds, Hankel rank-nullity, Kronecker `Fourier_4 x Walsh_d`.
- `arm4b_polymer_lean/lean/` (`PolymerLean`, `400` decls / `266` thms — **0 overlap**):
  1. `NonergodicBeliefSimplex.lean`: Non-ergodic block-diagonal simplex invariance, `r = w - c` linear reparametrization, Law of Total Variance & regrouping variance redistribution, parallel-branch cumulant positivity $\kappa_2 \ge 0$.
  2. `AffineBiasCollapse.lean`: ReLU/TopK SAE `b_dec` dead-zone collapse, irreducible curvature MSE variance floor, bimodal chart splitting vs. unbiased projection preservation, threshold-independent 2nd-order finite-difference jump.
  3. `PrefixAttentionBypass.lean`: Multi-token causal attention prefix-KV non-Markovian patching wall, single-token bypass invariance & conflict lower bound, redundant multi-anchor partial mask obstruction (`rd_last` / `rd_older`), selective prefix-subset patching decomposition (`patchPrefixValues`, `prefix_subset_patch_conflict_exact`) & zero-conflict `↔` characterization (`prefix_subset_patch_zero_iff`), `rd_all` arbitrary-prefix cancellation vs. readout-aligned orthogonal-donor Full-Prefix (`FP`) cancellation, and `2x2` diagnostic identity.
  4. `PeriodicHarmonicQuantizationWarp.lean`: Exact `P=2, 4` (`F`) and `P=8` (`F[sqrt(2)]`) Parseval identities, `Block-H4` and `Sylvester H_16` exact orthogonal invariance, Cauchy-Schwarz DFT power perturbation bounds, dyadic grid exactness vs. non-aligned `P=8 -> P=4/2` cross-harmonic leakage, and `(M/sigma)^2` outlier group variance amplification.

---

## 3. Formal Kill Gates (`KG_P1..KG_P6`)

| Kill Gate | Scope | Exact Pass Requirement |
| :--- | :--- | :--- |
| `KG_P1_live_pure_init_lean_axioms` | `in_script` (live mode) | Isolated `/tmp` `lean --version` / `lake --version` (`4.36.0`) + `lake build` (`RC=0`, `0` warnings, `packages=[]`) + `VerifyAxioms.lean` (`RC=0`, `400/400` explicit public decls `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`) + full-env `Lean.collectAxioms` (`640/640`, `0` unaudited, `0` forbidden) + `18/18` live kernel-pinned milestone theorem signatures. Static-only runs MUST emit `UNVERIFIED_STATIC_ONLY`, `overall_pass=false`, and exit `1`. |
| `KG_P2_nonergodic_belief_simplex` | `in_script` | Formalized in `NonergodicBeliefSimplex.lean` and cross-checked in exact `Fraction`/`int`: block-diagonal Bayes factorization & invariant faces, `r = w - c` mean/variance shift, Law of Total Variance & nonzero asymmetric regrouping redistribution, parallel-branch $\kappa_2 \ge 0$, 2-width Bayesian convergence witness (`(1/2,1/2)->(1/4,3/4)->(1/10,9/10)`). |
| `KG_P3_affine_bias_collapse` | `in_script` | Formalized in `AffineBiasCollapse.lean` and cross-checked in exact `Fraction`/`int`: dead-support collapse to `b_dec`, tangent/variance collapse, dead-zone MSE identity & irreducible target variance floor, ReLU dead-zone & bimodal chart splitting vs. unbiased projection `0` MSE, threshold-independent 2nd-order jump `|s|*h > 0`. |
| `KG_P4_prefix_attention_bypass` | `in_script` | Formalized in `PrefixAttentionBypass.lean` and cross-checked in exact `Fraction`/`int`: single-token residual bypass invariance, `LT` conflict residual exact identity & strict lower bound, redundant multi-anchor partial mask & partial-prefix patch obstruction (`rd_last = 1/2 > 0`, `rd_older = 1 > 0`), selective prefix-subset patching exact decomposition & zero-conflict `↔` theorem, `rd_all` arbitrary-prefix (`v_clean ≠ v_tgt`) `0`-conflict cancellation vs. readout-aligned orthogonal-donor (`v_donor ≠ v_tgt`) Full-Prefix (`FP`) `0`-conflict cancellation (misaligned donor nonzero `1/3`), and `2x2` diagnostic identity. |
| `KG_P5_periodic_harmonic_quant_warp` | `in_script` | Formalized in `PeriodicHarmonicQuantizationWarp.lean` and cross-checked in exact `Fraction`/`int`: exact `P=2/4/8` (`F` and `F[sqrt(2)]`) Parseval, `Block-H4` & `Sylvester H_16` exact orthogonal invariance, two-sided Cauchy-Schwarz DFT distortion bounds, aligned dyadic grid exactness vs. non-aligned `P=8 -> P=4/2` leakage (`E_2 = 4, E_4 = 4`), and exact `(M/sigma)^2` outlier amplification (`100x` vs. `1x`). |
| `KG_P6_r5_controls_and_hygiene` | `in_script_plus_external_cli_gates_required` | `4/4` domain-valid scientific boundary controls (`R5_S1..R5_S4`), `28/28` adversarial negative/tamper controls (`--test`), `O_NOFOLLOW` ancestor walk + pre/post `fstat` + `os.fsync(dfd)`, strict JSON, alias/dynamic-root AST audit (`0` `ast.Div`/float/banned calls), `0` `.lake`/`__pycache__`/ELF/CRLF/symlinks/leaks; external `3x -I` parity, isolated `/tmp` standalone PASS, and `audit-check --lean-audit --strict-ancestors --safety-scan --include-host-hygiene` required. |

---

## 4. Anchor Modes (`expedition` vs. `standalone`)

- **`expedition` mode (default when both parent anchors exist, or forced via `--require-expedition-anchors`):** Verifies `../PREREG_Q129.md` (`6bde60c6...`), `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`), and `PREREG_Q129_ARM4B_POLYMER.md`. Partial parent anchors always fail closed (`PREREG_ANCHOR_PARTIAL`).
- **`standalone` mode (explicit `--standalone` or auto-detected when neither parent file exists and `--require-expedition-anchors` is unset):** Verifies the self-contained package (`lean/`, `verify_polymer_lean.py`, `LICENSE`, `README.md`), emitting `"anchor_mode": "standalone"`, `"parent_anchors_verified": false`, and zero internal IDs in standalone `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`. Exclude this addendum when exporting standalone public repositories.
