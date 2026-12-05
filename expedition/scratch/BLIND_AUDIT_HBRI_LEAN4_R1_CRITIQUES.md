# Blinded External Panel Verbatim Critiques — `HBRI` Pure-`Init` Lean `4.36.0` Formalization (`R1`)

- **Audit Round:** `HBRI` Pure-`Init` Lean `4.36.0` Formalization R1 (`2026-12-05T17:56Z`, `$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/hbri_lean4_r1_audit/PROMPT_BLIND_AUDIT.md` (`32` lines, `4,938` B, `sha256:2d9d42a5b729d21557e9850e3668c2a53a342eadd65419e9f032d951cb70a4d7`, zero model/vendor/CLI/tier/host-path/tracking tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/hbri_lean4_r1_audit/pkg/` (`6` read-only `0444`/`0555` files: `HBRIIntertwiner.lean` `b9a2db50`, `VerifyAxioms.lean` `2efa7929`, `lakefile.toml` `ff609ea1`, `lake-manifest.json` `45adf13f`, `lean-toolchain` `582a63f8`, and blinded `CLAIMS_SUMMARY.md` `7855d15d`, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `152.4s`, `17,243` B / `100L` log `sha256:b0f717a6fec62a287c5de55a2c1342ddb1badbdfdc2f66ec1fcbcc417a8a4334`, `homing=ORBITING p_fail=0.73 score=-0.46` -> **`REVISE_LEAN`** `P0: 1 | P1: 5 | P2: 6`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `167.0s`, `8` assistant turns, `19` RO `file_system.read_file` tool calls / `0` other tools, `304,463` B JSON log `sha256:08245c9b08d788a2074065ffd2709d4f6201b0dfa16a0c7e17622bdc3d0c15d1`, extracted `3,941` B / `29L` critique `sha256:60109ef92cef3f923c6ab1acb718e530593c0154bdbbdbb1d65a40da05d8c3ce`, `homing=ORBITING p_fail=0.18 score=+0.64` -> **`REVISE_LEAN`** `P0: 0 | P1: 3 | P2: 3`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
VERDICT: REVISE_LEAN

Scope note: this was a read-only inspection of all 4,779 + 308 lines. Per the execution constraint I did not run `lake build`/`#print axioms`, so elaboration and the literal `[]` output are unverified; every numeric claim below I re-derived by hand from the definitions (results reported). Inferences about tautology/vacuity are structural and do not depend on compilation.

What genuinely checks out (so the P0/P1 items below are read in proportion)

- 299/299 coverage is real, not just asserted: I enumerated every `theorem` in order — HBRICore 197 (L62–L1756), BalancedWhiteningAlignment 32 (L1766–L2867), CSRSparseEditSoundness 42 (L2932–L3870), BottleneckHolonomyObstruction 28 (L3919–L4777) — and the VerifyAxioms.lean list matches name-for-name and in the same order (197 = L4–200, 32 = L203–234, 42 = L237–278, 28 = L281–308).

- The CSR family is the strongest part: `T2_csrCompose2Hop_soundness` (L3149) really proves both conjuncts (iterated `csrMatVec` and dense `A₁A₂x`) with correct side conditions; `T2_csrGraphEdit_1hop_zero_spillover` (L3453) carries the exact right guard `r' ≠ rEdit ∨ u' ≠ uEdit`; `T2_csrGraphEdit_2hop_zero_spillover` (L3509) derives the hop-2 guard from membership in `csrRowSlice`. `T2_dense_rank1_ridge_spillover_obstruction` (L3650) proves the closed form `α²‖δ‖²` and strict positivity from `¬ qEq (φe·φu) 0` without shortcuts.

- `T3_exists_nonzero_int_kernel` (L4187) is a real fraction-free elimination: base `m=0 → e₀`, the `none`-pivot branch keeps `w` and zero-pads at `n'`, the `some p` branch uses `v_p = -Σ A0(skip j) w_j`, `v_{skip j} = a·w_j`, and annihilation is `a·S₀ + (-S₀)·a = 0`. `findRatKernel`/`T3_exists_nonzero_rat_kernel` (L4373/L4389) correctly clears denominators per row (`prodExcept`) and cancels by `qDi ≠ 0`. `T3_bottleneck_rank_deficiency_obstruction` (L4457) is universally quantified over both `T_hb` and `T_bh`, as claimed.

- V24: sphere norms hold; `patchLin = (1/49)δ₁(v₀)ᵀ` so drift² = ((v₀·v)/49)², and only v = (-3,2,6) and (-2,6,-3) are orthogonal to (6,3,2), giving 19/21; `patchQuad` uses denom 1393 = 36²+9²+4², so drift² = ((36k₁²+9k₂²+4k₃²)/1393)² > 0 for 21/21. Claims correct.

- H16/I₄ witness numbers are correct: Σ_A = Σ_B = diag(1,4,100,400), C_white = diag(1,15/17,4/5,3/5), ‖T_varPCA−T_cca‖²_F = 4.

- 6→4→6 witness numbers are correct: round-trip on hub coords is exactly I₂ but ambient `P_B I P_Bᵀ` gives 4−2 = 2; the two-hop chain telescopes because `(2,1)R(½,1)` and `(2,1)Rᵀ(½,1)` are exact inverses, so held-out error 0; `TCA_direct_r3 − TCA_via_hub2 = c₃a₃ᵀ` has ‖·‖² = 1; the 3-D held-out error is `c₃ ⊗ t₃`, ‖t₃‖² = 16+25+9+4 = 54.

- Purity is clean by inspection: no `import` (Init auto-prelude only), no `sorry/admit/axiom/unsafe/opaque/partial/elab/syntax/run_cmd/set_option/decide/native_decide/omega/simp/dsimp/Float`, `packages: []`, no `require`. Proofs use only `rw/unfold/change/cases/nomatch/rfl/exact/refine/apply/congrArg/Eq.subst/False.elim/Bool.noConfusion`.

=====================================================================
P0
=====================================================================

P0-1. `ccaOperator` is a definitional alias of `hbriOperator`; every "HBRI == CCA" claim is `T − T = 0`
  file:line: HBRIIntertwiner.lean:2176–2178
    def ccaOperator (dA dB rA rB r : Nat) (PB_act PA_act sigBSqrt U_r V_r sigAInvSqrt : QMat) : QMat :=
      hbriOperator dA dB rA rB r PB_act PA_act sigBSqrt U_r V_r sigAInvSqrt
  mechanism: because `ccaOperator` δ-reduces to `hbriOperator`, `ccaOperator … = hbriOperator …` holds for *all* arguments. The four "equivalence/separation" theorems then discharge the comparison side by `qmatFrobSq_diff_self`, i.e. they literally prove ‖T−T‖²_F = 0:
    - L2183–2199 `T1_hbri_eq_cca_full_read_support`, line 2199: `exact qmatFrobSq_diff_self dB dA _` — proves ‖T_hbri − T_hbri‖² = 0. `hFullRead` is used only for conjunct 1 (which is itself just substituting `PiReadB ZB = ZB` under `qmatMul`); the headline "T_HBRI == T_CCA on full read support" is assumed, never derived.
    - L2462–2587 `T1_parametric_2r_canonical_vs_varpca_separation`, line 2478–2479: `have hcan_eq : qEq (qmatFrobSq d d (qmatSub T_hbri T_cca)) qZero := qmatFrobSq_diff_self d d T_hbri` — the "canonical diff = 0" conjunct is `T − T`.
    - L2832–2867 `T1_omega_i4_r2_hadamard16_witness`, line 2838/2851/2865: `T_cca := ccaOperator 4 4 4 4 2 qmatEye qmatEye SigmaSqrt_i4 …` closed by `qEq_of_qEqBool rfl`, again a definitional 0.
  why it matters: CLAIMS_SUMMARY.md L12 ("`T_HBRI == T_CCA` equivalence when `Pi_{read,B} Z_B = Z_B`") and L13–L14 ("`T_HBRI == T_CCA` with diff `0`", "`||T_HBRI - T_CCA||_F^2 = 0`") are the headline results of Family 1, and they are tautologies. No statement in the package compares HBRI with anything resembling classical CCA (no `Pi_read`, no `Ω_B`, no canonical-correlation objective enters `ccaOperator`). This is simultaneously the "`def ccaOperator := hbriOperator`" circular-baseline case and a `T − T = 0` disguise.
  minimal fix: give `ccaOperator` an independent body that consumes the data (e.g. build it from `whitenedCrossCov` and a certified top-`r` singular pair `(U_cca, V_cca)` of `C_white`, with `Pi_read` and `Ω_B` as explicit arguments), and re-state L2183/L2462/L2832 so the comparison is between *distinct* terms. If a genuine equivalence is intended, it must be a theorem about that distinct operator; if only the whitening algebra is intended, delete the CCA conjuncts and drop the corresponding CLAIMS_SUMMARY bullets.

=====================================================================
P1
=====================================================================

P1-1. `VerifyAxioms.lean` prints diagnostics only; nothing is fail-closed
  file:line: VerifyAxioms.lean:1–308 (header claims at L3, L202, L236, L280)
  mechanism: the file is 299 bare `#print axioms X` commands plus comments like `-- HBRICore (197/197 theorems — literal [] axioms)`. There is no `#assert`, no `#eval` count comparison, no expected-output diff, no `run_cmd`/elaborator guard, and no script that maps `HBRIIntertwiner.lean` theorems onto this list. A theorem added to the library, or one that suddenly acquires `propext`/`Classical.choice`, leaves the build green and merely changes one line of stdout.
  why it matters: the "100% 1-to-1, `[]` fail-closed" claim (CLAIMS_SUMMARY L4) is a property of a human reading 299 lines, not of the artifact. It is also fragile operationally: `lake build` caches the olean, so the `#print` output is not even emitted on a rebuild.
  minimal fix: add a checking layer outside Lean (a script that recomputes `theorem` names from the source, diffs against the list, runs `lake env lean VerifyAxioms.lean`, and exits nonzero unless every line reads `does not depend on any axioms` and the expected count matches), or move the invariant inside Lean with `#assert`-style commands plus recorded expected totals. Do not describe the check as "fail-closed" until a failing case returns a nonzero exit code.

P1-2. The whitening/SVD pipeline is decoupled: `U_r`, `V_r` are free inputs, and `C_white` is never connected to the operator
  file:line: HBRIIntertwiner.lean:1866–1868 (`hbriCoreGL`), 1872–1874 (`hbriOperator`), 1859–1863 (`whitenedCrossCov`)
  mechanism: `hbriCoreGL rA rB r sigBSqrt U_r V_r sigAInvSqrt := sigBSqrt * (U_r V_rᵀ) * sigAInvSqrt`. Nothing anywhere assumes `U_r`/`V_r` are orthonormal, are the singular factors of `C_white`, or are optimal. No theorem consumes `whitenedCrossCov` together with `hbriOperator` (grep-by-eye: `whitenedCrossCov` occurs only in `T1_whitenedCrossCov_gauge_invariant`, `T1_donor_orthogonal_outlier_invariance`, `T1_hbri_eq_cca_full_read_support`, `T1_omega_i4…`; none of them relate it to `U_r`/`V_r`). The balanced-whitening step `Σ_B^{1/2}(U_rV_rᵀ)Σ_A^{-1/2}` is therefore a *notation* for an operator whose two middle factors are unconstrained data.
  why it matters: the audit question "is SVD optimality / variance ordering assumed, aliased, or decoupled" answers: assumed and decoupled. Family 1 proves gauge algebra around an operator it never derives from the data; the strongest genuine statements are `T1_hbriOperator_gauge_equivariant` (L1933), `T1_hbriFrobResidual_gauge_invariant` (L1988), `T1_hbriReadQuadResidual_gauge_invariant` (L2011), and the Procrustes reduction (L2204) — all correct, none about optimality.
  minimal fix: either state a theorem that the reported operator equals the top-`r` canonical solution (making the optimality hypothesis explicit: `U_rᵀU_r = V_rᵀV_r = I_r` plus an argmax/ordering property of `C_white`), or rename/scope the claims to "gauge algebra of a supplied factorization" and remove optimality language from the summary. At minimum add `IsLeftIsometry`-style hypotheses on `U_r`, `V_r` where the docstring's `U_rV_rᵀ` is used as a rotation.

P1-3. `RLoop2D` / `LoopABCA_fitted`: the 8/325 "Grassmannian holonomy" is independent of the planes
  file:line: HBRIIntertwiner.lean:4746–4749 (`RLoop2D`), 4751 (`LoopABCA_fitted`), 4765/4774 (`qEq (qmatFrobSq 3 3 (qmatSub LoopABCA_fitted PiPlaneA)) (frac 8 325)`)
  mechanism: `LoopABCA_fitted := EPlaneA * RLoop2D * EPlaneAᵀ`, so with `PiPlaneA = E_A E_Aᵀ` the defect is `‖R − I₂‖²_F = 8/325` for *any* orthonormal `E_A` — `EPlaneB` and `EPlaneC` never appear. Moreover `R` is not the plane-A compression of the actual loop: the true compression of `Pi_C Pi_B` on plane A is
      Q ≈ [[0.94675, 0.07669], [−0.07101, 0.46225]]
  whereas `RLoop2D` ≈ [[0.99385, 0.11077], [−0.11077, 0.99385]]. They are not equal and `Q` is not orthogonal, as expected for a product of projections.
  why it matters: CLAIMS_SUMMARY L22 presents "3-plane Grassmannian closed loop `A -> B -> C -> A` holonomy witness (`8/325 > 0` …)" as evidence about the three planes; that conjunct is evidence about a supplied SO(2) `R` only, and the name `LoopABCA_fitted` concedes the fit. The genuine loop content is conjunct 7 (`ProjLoopABCA = Pi_A Pi_C Pi_B Pi_A`), which I recomputed exactly: `‖ProjLoop − Pi_A‖²_F = 3,379,740,625 / 11,156,640,625 = 1081517/3570125` — the claimed value. So the theorem is not false, but one of its two headline numbers is decoupled.
  minimal fix: delete the `RLoop2D`/`LoopABCA_fitted` conjunct, or replace `LoopABCA_fitted` with the actual compression `Pi_A Pi_C Pi_B Pi_A` restricted to `Im(E_A)` (which yields the 1081517/3570125 defect already proved), and report the 8/325 only as a property of `SO(2)`.

P1-4. `T1_read_null_nuisance_cca_collapse_vs_hbri_recovery`: "CCA" is a stipulated basis, not classical CCA
  file:line: HBRIIntertwiner.lean:2594–2611 (statement), 2605–2606 (`T_cca_r := ccaOperator d d d d r qmatEye qmatEye sigFullSqrt (secondBlockBasis r) (secondBlockBasis r) sigFullInvSqrt`), 2614–2636 (`hcca : T_cca_r = secondBlockProj r`)
  mechanism: `T_cca_r` is by construction the nuisance-block operator (`secondBlockProj`), whose collapse into `ker Ω_B` is then "proved" by unfolding `firstBlockProj * secondBlockProj = 0`. The docstring's premise ("channels `r..2r−1` … with higher cross-correlation than factual channels") appears nowhere in the hypotheses — `hsig` only says the scales are nonzero. No theorem derives that `secondBlockBasis` is what rank-`r` CCA would select.
  why it matters: the mathematical content (`Ω T_hbri = Ω`, `Ω T_cca = 0`, ‖diff‖² = r) is correct and genuinely proved, but it is a statement about two hand-chosen complementary projections, labelled CCA-vs-HBRI. CLAIMS_SUMMARY L13 inherits the label.
  minimal fix: add an explicit hypothesis that `(U,V) = (secondBlockBasis, secondBlockBasis)` is the certified top-`r` canonical pair of the whitened cross-covariance (an ordering/argmax condition on `C_white`), or restate as "observable-first vs nuisance-first selection" and drop "Classical CCA" from statement and summary.

P1-5. Same pattern in the parametric 2r separation: variance ordering is assumed by construction
  file:line: HBRIIntertwiner.lean:2462–2476, 2472 (`T_varPCA := hbriOperator d d r r r (secondBlockBasis r) (secondBlockBasis r) sigVarSqrt qmatEye qmatEye sigVarInvSqrt`)
  mechanism: `T_varPCA` is *defined* with the high-variance block basis; the theorem's only hypothesis on `sigma` is `(sigma i).num ≠ 0`. Nothing states `sigma (r+s)` exceeds `sigma s`, and nothing derives the selection from the spectra.
  why it matters: the `2r` value is real (I recomputed: `secondBlockProj − firstBlockProj = diag(−1,−1,+1,+1)` on `d = 2r`, hence exactly `2r`), but "variance-PCA pre-truncation to the `r` high-variance nuisance channels" is a naming choice, not a proved ordering. (Note the H16 witness *does* certify 100 < 400 and the correlation order, so the concrete instance is fine; the parametric statement is weaker than its docstring.)
  minimal fix: add `∀ s, s < r → iLt (sigma s).num (sigma (r+s)).num` (or the corresponding `qLt`) and use it, or reword as "a complementary-block selection".

=====================================================================
P2
=====================================================================

P2-1. `T3_roundtrip_subspace_zero_holonomy` assumes its own conclusion
  HBRIIntertwiner.lean:3930–3936: hypothesis `hsub : qvecEq dB (qmv dHub T_bh (qmv dB T_hb z)) z` is exactly the first conjunct after `qmv_mul`; the second conjunct is `holonomySq_eq_zero_of_fixed`. Correct but information-free; the summary's "round-trip … zero-holonomy recovery" should say "conditional on exact round-trip recovery". Same shape (weaker) in `T3_cycle_ABA_faithful_zero_holonomy` (L3942) and `T3_arbitrary_cycle_zero_holonomy` (L3977), where the leg hypotheses are the conclusion per leg.

P2-2. Dead definitions with no theorem coverage
  HBRIIntertwiner.lean:1363–1364 `qmatVec` (an `if leBool (i+1) m`-clipped variant of `qmv`) and 2912–2917 `memListNatBool` are never used by any of the 299 theorems, so they are unverified surface. Either delete or add the obvious agreement lemmas (`qmatVec` vs `qmv`).

P2-3. Development notes left in the release artifact
  HBRIIntertwiner.lean:200 `-- Note: (a + 1) * c <= b * c holds? Wait: let's prove directly by trichotomy!` and 878 `-- Wait: iLt y x is … which is h3 directly!`. These read as scratch reasoning and are exactly the kind of residue a public release should not ship. Remove or rewrite as statements of the proof strategy.

P2-4. Overstated Family-0 summary
  CLAIMS_SUMMARY.md L9–L10 and HBRIIntertwiner.lean L9–L10 claim "the full commutative ordered integral-domain laws of `Int`". What is proved is commutativity/associativity/distributivity/units/no-zero-divisors plus `iLe/iLt` reflexivity, transitivity, mixed monotonicity, squares nonnegative. There is no `iLe` antisymmetry theorem and no totality (`iLt x y ∨ x = y ∨ iLt y x`) exposed — trichotomy exists only locally inside `iLt_of_mul_pos_right` (L850). Either add `iLe_antisymm`/`iLe_total` or narrow the claim to "the laws used below".

P2-5. Canonical-correlation interpretation of `C_white` is not formalized
  HBRIIntertwiner.lean:2824–2831 says the diagonal of `C_white` *is* the canonical-correlation vector. That needs the whitened Gramians to be `I₄`, which follows from the certified `Σ^{1/2}Σ^{-1/2} = I₄` and `Σ^{1/2}Σ^{1/2} = Σ`, but no conjunct states `(1/16) Z_white Z_whiteᵀ = I₄`. One extra `qmatEq` conjunct would close the interpretive gap.

P2-6. `Pi_read` never tied to `Ω_B`
  `hbriReadQuadResidual` (L1881) takes a free `OmegaB`, and `T1_hbri_eq_cca_full_read_support` (L2186) takes a free `PiReadB` with `PiReadB ZB = ZB`. The summary's "`Pi_{read,B} Z_B = Z_B`" is faithful as a range condition, but no lemma connects `Ω_B` to `Pi_read` (e.g. `Ω_B = PiReadBᵀ PiReadB`), so "read-observability" is a naming convention rather than a proved structure.

=====================================================================
Bottom line
=====================================================================

The kernel of this package — HBRICore's `RatQ`/`QMat` algebra, the whole CSR family, the constructive integer/rational kernel existence theorems, and the three concrete numerical witnesses (V24 counts, H16/Σ/C_white, 6→4→6 and 3-plane loop numbers) — is real, hand-recomputable, and materially sound; the 299/299 list is genuinely complete. But Family 1's advertised headline ("HBRI equals CCA", three separate times, including the flagship Hadamard witness) is proved by a definitional alias and a `‖T−T‖² = 0` instance, and the SVD/whitening/read-projection steps that would make the operator data-derived are inputs with no hypotheses. Plus the axiom verification is advisory text, not a gate. That combination is not release-grade: fix P0-1 and P1-1 at minimum, and either repair or retract P1-3/P1-4 before any claim of CCA-equivalence or Grassmannian holonomy is published.

session_id: local-caa667858f4460c58960b8126c5fffd0e22673ad1dde359280592e64e3080c19
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
## Adversarial Audit Verdict: `REVISE_LEAN`

### Severity Breakdown

**P0 — none found.** No `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`partial`, no external packages (`lake-manifest.json` has `"packages": []`), no `import` in `HBRIIntertwiner.lean`, no forbidden tactics observed in the sections read. Proofs are genuine `rw`/`cases`/induction arguments, and the `rfl`-proved witnesses are kernel-checked computations (sound, if fragile).

**P1-1 — `ccaOperator` is a literal alias of `hbriOperator`; the "HBRI == CCA" headline is a `T - T = 0` tautology.**
- `HBRIIntertwiner.lean:2176-2177`:
  ```lean
  def ccaOperator (dA dB rA rB r : Nat) (PB_act PA_act sigBSqrt U_r V_r sigAInvSqrt : QMat) : QMat :=
    hbriOperator dA dB rA rB r PB_act PA_act sigBSqrt U_r V_r sigAInvSqrt
  ```
- Consequently `T1_hbri_eq_cca_full_read_support` (L2182) proves its second conjunct `||T_hbri − T_cca||_F^2 = 0` by `qmatFrobSq_diff_self dB dA _` (L2200) — i.e., `||X − X||_F^2 = 0`. The same tautology proves the first conjunct of `T1_parametric_2r_canonical_vs_varpca_separation` (`hcan_eq := qmatFrobSq_diff_self d d T_hbri`) and the `0`-diff conjunct of `T1_omega_i4_r2_hadamard16_witness` (`qEq_of_qEqBool rfl`). `CLAIMS_SUMMARY.md`'s "`T_HBRI == T_CCA`, diff `0`" is vacuous: CCA is defined as HBRI, and no SVD-of-`C_white` derivation of `U_r V_r` exists anywhere — they are opaque inputs.
- *Fix:* define `ccaOperator` independently from `whitenedCrossCov` (SVD/argmax formulation), or restate the theorems as gauge/identity lemmas about `hbriOperator` alone.

**P1-2 — `VerifyAxioms.lean` is not fail-closed.** All 308 lines are `#print axioms <name>` commands, which emit diagnostic text and never fail the build on non-`[]` output. There is no `example`/`#eval` assertion that the axiom set is empty. The 1-to-1 name coverage (299 entries across the 4 namespaces) is real, but the "`[]` fail-closed enforcement" claimed in `CLAIMS_SUMMARY.md` is not implemented by this file.
- *Fix:* add machine-checked assertions, e.g. `example : ∀ ... ` via a decide-able axiom check, or a CI step that greps build output for `'...' depends on axioms: [...]` with non-empty lists and fails.

**P1-3 — `T3_grassmannian_3plane_loop_witness` decouples the loop from plane composition via hardcoded `RLoop2D`.**
- `HBRIIntertwiner.lean:4745-4753`: `RLoop2D` is a hardcoded rotation `[[323/325, 36/325], [-36/325, 323/325]]`, and `LoopABCA_fitted := EPlaneA · RLoop2D · EPlaneA^T`. The theorem (L4760-4779) certifies `||LoopABCA_fitted − PiPlaneA||_F^2 = 8/325` for this hardcoded matrix; it never proves that the actual `A → B → C → A` plane-to-plane composition equals `LoopABCA_fitted`. The Grassmannian loop claim is therefore a numeric certificate about a fixed matrix, not about loop composition.
- *Fix:* define the inter-plane maps from `EPlaneA/B/C` (e.g. Procrustes between plane bases) and prove `LoopABCA_fitted` equals their composition before computing the norm.

**P2 — hygiene notes (non-blocking).**
- All concrete witnesses (`T1_omega_i4_r2_hadamard16_witness`, `T3_bottleneck_6_4_6_witness`, `v24_*` spillover counts) are proved by `rfl` through `qmatEq_of_qmatEqBool`/`qEq_of_qEqBool` — sound but brittle to any definitional drift.
- Duplicate matvec definitions: `qmatVec` (L1363, bounds-guarded) and `qmv` (L1374, unclipped) coexist; only `qmv` is used downstream.
- I sampled rather than exhaustively read L930–1328 (`RatQ` field laws); no red flags in the sampled core, but the purity claim rests on that section being clean too.

### Bottom line
The arithmetic/CSR/kernel layers are solid constructive work, but the Family-1 "CCA equivalence" results are vacuous due to the `ccaOperator := hbriOperator` alias, the axiom verifier only prints rather than enforces, and the Grassmannian witness hardcodes its loop. Revise those three before treating the package as a faithful formalization of the claims.
~~~~
