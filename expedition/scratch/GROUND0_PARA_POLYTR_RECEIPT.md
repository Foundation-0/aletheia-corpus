# Strike U-3 Verification Receipt: `ground0-para-polytr` (`Para(Optic)` x `PolyTr_U` x `PC-WSC-Seq`)

- **Workers:** `ground0-para-polytr` (Board Brief `#7064`, Strike U-3) + `para-polytr-p1` (Board Brief `#7079`, surgical `P1-1` closure & `P2` polish post `AUDIT-GROUND0-PARA-POLYTR-DEC06`)
- **Date (UTC):** `2026-12-06`
- **Workspace:** `$HOME/Projects/expedition/studies/ground0-para-polytr/`
- **Toolchain & Dependencies:** Pure-`Init` Lean `4.36.0` (`leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, zero Mathlib, zero external deps).
- **Clean-Room / Quarantine Compliance (`P521`/`P522`):** Strict zero-copy clean-room formalization from mathematical first principles (Capucci et al. `arXiv:2105.06332`; Spivak `arXiv:2602.17917v1` `CC-BY-4.0`); zero inspection, cloning, or referencing of `TensorType/open-games-RLib` or any `AGPL-3.0`/`GPL-3.0` repository.
- **Compute & Hygiene Profile:** `$0.00` spend, CPU-only (`0` GPU), `PYCACHE=0`, `0 .lake/`, `ELF=0`, `0` unix home-path literals, `0` bare `assert`s, `0` `float` / `ast.Div` operations, LF-only UTF-8 (`0` `\r`).

## 1. Pure-`Init` Lean `4.36.0` Theorem & Kernel Audit (`335/335` `[]` Axioms)

- **`lake build` (`13` jobs):** `RC=0`, `0` errors, `0` warnings.
- **Live `VerifyAxioms.lean` (`axioms.log`, `0 B` stderr):** **`335/335` public theorems** report `does not depend on any axioms` (`100%` literal `[]` — `0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`, `0` `axiom`, `0` `native_decide`; `1:1` exact declaration parity with `0` private/missing/extra theorems).
- **Independent Kernel Replay (`$HOME/.local/bin/leanchecker --fresh`, `3m9s` total, `.lake/` removed post-check):**
  - `Ground0ParaOptic`: `RC=0`
  - `Ground0PolyTr`: `RC=0`
  - `Ground0PCWSCFunctor`: `RC=0`
  - `VerifyAxioms`: `RC=0`

### Module Breakdown

1. **`Ground0ParaOptic.lean` (`146/146` `[]` theorems):**
   - Pure-`Init` difference-pair `Int` ring/order (`ZDiff`) and exact rational `QPair` arithmetic + exact integer linear algebra (`Vec n`, `Mat m n`, `matHadamard`, `intNullProj`/`matNullProj` proving exact division-free orthogonality `vDot (intNullProj g v) g = 0`).
   - Concrete coend representative `Optic M A A' B B'` (with coend sliding roundtrip and identity/associativity on output `.2` and backward `bwd` maps; residual reindexing unitors/associators are formalized on `ParaLens`) and bicategory `ParaLens P P' A A' B B'` (2-cell `reparam`, `comp`, `tensor`, exact identity/associativity/2-cell functoriality/horizontal reparametrization/monoidal interchange laws, `toOptic` embedding).
   - Exact-step gradient-descent lens `gdLensInt`/`gdLensQ`, `gdLinearLearner`, exact residual identity `gd_scaled_residual_identity`, universal scaled-residual contraction theorem `gd_quadratic_strict_descent` (`(r')^2 + 1 <= (d * r)^2`, i.e. `|r'/d| < |r|`, under integer `1 <= a * ||x||^2` and `a * ||x||^2 + 1 <= 2d`), and concrete exact-`Int` witness (`r = 2 -> r' = 0`).
   - Multi-agent selection relations `Sel` and Nash laxator `nashProduct` (`S_M ⊠`): best-response equivalence, payoff-shift and positive-scale invariance, player swap symmetry, strict dominance elimination, `ParaLens` pullback, concrete 2-player Prisoner's Dilemma unique pure Nash (`(Defect, Defect)`), Coordination Game dual-Nash, and Matching Pennies constructive non-existence counterexample (`∀ x1 x2, ¬ isNash matchingPenniesPayoff (x1, x2)`).
   - `PC-WSC` `ParaLens` bridge: `pcwscLayerLens` (`W_eff = W_0 + P_null(M_g ⊙ ΔW)`) proving forward benign invariance (`pcwsc_fwd_benign_invariant`, `pcwsc_fwd_benign_ray_invariant`), backward parameter-pullback orthogonality (`pcwsc_bwd_param_benign_orth`), `gd_a` update closure (`pcwsc_gd_preserves_benign_orth`, `pcwsc_gd_preserves_benign_fwd`), 2-layer composition invariance (`pcwsc_two_layer_fwd_benign_invariant`), and non-degenerate concrete `2x3` witness (`g = [1, 1, 0]`, `||g||^2 = 2`, `benign -> [1, 1]` unchanged, `target -> [7, -5] != [1, -1]`; note `g = 0` is a degenerate trivial case of the general `∀ g` statements).

2. **`Ground0PolyTr.lean` (`104/104` `[]` theorems — `+17` closing `P1-1`):**
   - Constructive zero-div/mod `Fin` sum/product bijections, finite polynomial functors `FinPoly` + dependent lenses `PolyHom` (exact categorical laws, finite coproduct `FinPoly.coprod`, finite product `FinPoly.prod`, Dirichlet tensor `FinPoly.tensor` + interchange).
   - Finite-horizon polynomial trees `FinPolyTree k`, morphisms `FinPolyTrHom`, inverse-limit truncation functor `truncTree`/`truncHom`, transport `FinPolyTrHom.cast`, and pointwise extensional equivalence `FinPolyTrHom.ExtEquiv` (`refl`, `symm`, `trans`, `of_equiv`, strictly `[]` axioms with zero `funext`/`propext`).
   - **Full Finite Tree Coproduct Universal Property (`P522` Prop 6.12, closing `P1-1`):** `FinPolyTree.coprod`, canonical inclusions `FinPolyTree.inl`/`inr`, universal copairing `FinPolyTree.coprodElim`, exact left/right beta-laws (`coprodElim_inl`, `coprodElim_inr`), extensional uniqueness (`coprodElim_uniq` up to `FinPolyTrHom.ExtEquiv`), and concrete depth-2 witness (`coprodElim_depth2_witness` on `yThenOne + y2Branch -> yThenOne`).
   - **Exact Obstruction Theorem (`P522` Remark 7.20 / 3.15 — Non-Existence of Trace-Preserving Finite Products):** Constructive minimal finite counterexamples proving: (a) `traceProd 2 yThenOne yThenOne` has valid projections `π₁, π₂` yet receives NO morphism from `yThenOne` (`rem720_traceProd_no_hom_yThenOne`, `rem720_traceProd_not_universal`); (b) cone-conflict witness on `y2Branch → traceProd 2 yThenOne yThenZero` where morphisms exist yet NO morphism factors `(y2ToOne, y2ToZero)` (`rem720_cone_conflict_y2Branch`); (c) universal non-existence `rem720_no_trace_preserving_product_exists` quantifying over all depth-2 trees `X` satisfying the explicit `π₁`-retention predicate `hpreserve` (non-vacuously satisfied by `traceProd` via `traceProdSnd`), contrasted with depth-1 `FinPoly.prod` (`poly_vs_polyTr_product_separation`) and discarding `branchProd_discards_snd`.
   - **All-Depth Finite-Truncation Monoidal Closure (`P522` Theorem 8.21 Tower):** Level-0 (`Type`) polynomial tree truncation tower `UTree k` with exact all-depth adjunction `UTreeHom (r ⊗ p) q ≃ UTreeHom r [p, q]` (`thm821_uTree_uncurry_curry`, `thm821_uTree_curry_uncurry`, left naturality `thm821_uTree_curry_natural_left`, and `thm821_uTree_eval_universal` for all `k : Nat`; inverse limit / projection-compatibility and right-variable naturality not formalized).
   - **Finite-State Traced Coalitions (`OrgTr`, `P522` Def 9.1 / Prop 10.6 / 10.8):** Closure under sequential (`org_seq_preserves_inv`), parallel (`org_tensor_preserves_inv`), and delayed pre-update feedback-traced (`org_feedback_preserves_inv`, tracking `Inv ∘ fst` on `S`) composition, 1-state `PolyHom` recovery (`org_unit_recovers_polyHom_lr`/`rl`, the latter via `orgUnitToPolyHom` projection), trace execution, dynamic unrolling bisimulation (`unrollDynamic_trunc_bisim`), and concrete 2-state even-parity witnesses.

3. **`Ground0PCWSCFunctor.lean` (`85/85` `[]` theorems):**
   - Ordered exact non-negative rationals `QNonNeg` (`p / q`, `q > 0`).
   - $L$-layer sequential weight-space compiler functor (`CompiledLayer`, `chainCompFwd_append`, `chainCompBwdInput_append`, `chain_benign_invariant_all_layers`, `chainOrgStep_preserves_inv`).
   - Exact-`Q` functorial drift-propagation inequalities over a Lawvere hemimetric / pseudometric `DriftMetric` (`dist_zero`, `dist_tri`; symmetry/separation omitted as unnecessary for the inequalities) and uniform-in-`x` `LayerContract`: single-step triangle+Lipschitz (`layer_drift_step`), exact equivalence `telescopic_eq_closedDrift`, concatenation law `functorial_drift_append`, end-to-end compiler soundness `functorial_chain_drift_sound` / `functorial_chain_closed_sound`, uniform geometric-sum bound `residualDrift_uniform_geoSum`, contractive `K_l ≤ 1` additive bound `residualDrift_unit_gain_additive`, benign zero-drift collapse `residualDrift_zero_err`, and concrete 4-layer exact witness (`217/240 ≤ 1`).
   - **Obstruction Duality Theorem (`W8` / `PC-WSC-Seq` `OVERFIT_OBSTRUCTION`):** Universal constructive fraction-free integer Gaussian elimination (`exists_nonzero_nullvec_of_rows_lt_cols`) proving that whenever `N_cal < K`, EVERY `N_cal × K` calibration matrix admits a nonzero nullspace vector yielding a perturbation `ΔW` identically invisible on all calibration samples while exceeding ANY target eval squared-norm threshold `B` (`overfit_obstruction_duality_underdetermined`); paired with the dual full-rank theorem (`overfit_obstruction_duality_fullrank`) proving that an exact integer left-inverse certificate forces `ΔW = 0` and zero eval drift on all inputs, plus concrete `2x3` (`eval_norm_sq = 91809 ≥ 101`) and `3x3` witnesses.

## 2. Independent Zero-Shared-Code Exact-`Q` Python Verifier, R5 Tests, & `audit-check`

- `verify_para_polytr.py`: `3x` isolated parity (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-exact (`stdout_sha256: b3b45a6b6d1ee19ae6fae6711ae84cbbe488c635954d391078080c25d8e55286`, `1,824 B`, `0 B` stderr, `overall_pass: true`). Includes:
  - Exhaustive depth-2 `FinPolyTree.coprod` universal-property witness (`yThenOne + y2Branch -> yThenOne` (`2` homs) & `-> coprod(yThenOne, yThenOne)` (`8` homs), `10/10` pairs verified for `coprodElim` beta-laws and uniqueness).
  - Depth-2 Thm 8.21 exact `curry`/`uncurry` bijection roundtrip (`16/16` morphisms both ways) alongside depth-1 cardinality (`1440`).
  - Three distinct parameterized `ParaLens` witnesses, dynamically derived `k_max`/`e_max` bounds, and dimension-checked `mat_add`.
- `test_para_polytr.py`: `12/12` tests (incl. `9` R5 domain-valid negative controls — adding `test_r5_polytr_tampered_coprod_mediator_rejected` -> `ERR_POLYTR_COPROD_MEDIATOR` — AST zero-float/zero-div/zero-augdiv/zero-bare-assert hygiene gate, and all `3x -I` CLI modes) `OK` across all `3x` isolated modes (`0 B` stderr).
- `$HOME/.local/bin/aletheia audit-check . --lean-audit --allow-project-import Ground0ParaOptic Ground0PolyTr Ground0PCWSCFunctor --scripts verify_para_polytr.py test_para_polytr.py --safety-scan --include-host-hygiene --strict-ancestors`: **`PASS`** (`11/11` files scanned, `4/4` Lean files clean, `1/1` `axioms.log` clean, `2/2` R4 scripts bit-exact, `0` findings, `0` notices, `ancestor_permission_findings_count: 0`).
- `sha256sum -c SHA256SUMS`: **`10/10 OK`** (`SHA256SUMS` sha256: `6529f2765de7550271d4011cf763c09b5d654d61d54a7b07495d54855e17c462`).

## 3. Artifact SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `Ground0ParaOptic.lean` | `f376afb0fc5fe5267275d79cf884fe579a44fa07eeba2eaa15d247b6d4c47345` |
| `Ground0PolyTr.lean` | `06b3ac23b5b5f4694f6debc28ad33eb336d19e8b3168c54804017f6c2d4118cd` |
| `Ground0PCWSCFunctor.lean` | `063dcd616261759eb8bd373601d9b7e5c5e2ee8d5bebf241813543c76ddbcc85` |
| `VerifyAxioms.lean` | `9b75f6dc3168d96a42984a9323939006797b16f8a7c3b783833f74ea21daf78e` |
| `axioms.log` | `2795630aa2430b4abf8ee012743aa29f49c7c67d4add0352d4d0a3690c05a88f` |
| `lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lakefile.toml` | `51a04f27e7247a868da6b46e5a91e482569468cdafeb9c5768acb4e8af9d5dc4` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `verify_para_polytr.py` | `a706676092fc3d26ce6f76fc670c83497d4847eaa643adb400b92da7e8ae29f6` |
| `test_para_polytr.py` | `b0b919ebe7986bbe3545ad6ee137ed3aa9ce55ca0094b19aff51379f63058fbf` |
| `SHA256SUMS` | `6529f2765de7550271d4011cf763c09b5d654d61d54a7b07495d54855e17c462` |
