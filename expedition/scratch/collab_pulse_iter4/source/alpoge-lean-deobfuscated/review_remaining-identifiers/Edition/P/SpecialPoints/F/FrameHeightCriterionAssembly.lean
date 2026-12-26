/- Reading edition
Combines global sections, two grid decay hypotheses and dyadic dependence to derive a
criterion for bounding heights of specialized frame coordinates.
-/

import P.PureShimura.D.DerivationHeightBoundAssembly
import P.SpecialPoints.D.DiscriminantLiftingProof
import P.PureShimura.A.AlgebraicLocalUniformization
import P.PureShimura.R.RationalityOfTameAnalyticFunctions
import P.PureShimura.I.IntegralityOfBoundedQuotients

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.Z.FrameHeightCriterion
open PureShimura2 PureShimura2.Z PureShimura2.H Matrix MvPolynomial
open Siegel2.F (AlgNumbers definingIdealOver)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion Indep)
open IsNoetherNormal (HasLocalProductExpansion BoxOutputIndex coeffwiseDerivative3)
attribute [local irreducible] A

theorem eventual_height_le_epsilon_mul (h0 : MixedShimura2.Special2.GlobalSections2) (p1 : Siegel2.F.hMulBound6) (s1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (mulVec_eq_zero_of_det_ne_zero : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2) (sec : AnalyticCurveStatement) (hZero5 : TameAnalyticIsRational) (ib : BoundedQuotientIntegralOver) (hAux51 : DiscLiftingFromInputs) :
    frameHeightBoundCriterion := by
  intro hBaseCase hn eq sp unmatchedRankBits hCoordDep hFourthRoots hAbsCoordLe s κ _ η I R b n pre ι _ J k _ y n' hI ⟨c₀, hc₀⟩ ⟨h, Ξ, m, i, e, C, le, hRegular, H, H0⟩ hy ind hk
  classical
  obtain ⟨δ, S⟩ := IsNoetherNormal.exists_derivations_localProductExpansion η I pre.1
  have hNBound := (independent_frame_size_le_card pre.1).trans n
  obtain ⟨E, hE⟩ : ∃ E, E = 3 ^ i * e := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * E * s + s + 1 := ⟨_, rfl⟩
  have nm := le_A_one_of_eq_three_pow_mul b le hNBound hE ht
  have B : ∀ j, ScaleAtLeast65536 (A j R) := fun j => linear_log_le_sq b (le_ack_iterate2 j R)
  have hAckCompose : ∀ i j k, i + j ≤ k → A i (A j R) ≤ A k R := fun i j k h => (A_apply_A i j R).trans_le (A_mono_left h R)
  obtain ⟨hCoordBound, fr⟩ := hAbsCoordLe ℂ κ s (A 1 R) δ η I (B 1) (n.trans (le_ack_iterate2 1 R)) S (pre.mono (le_ack_iterate2 1 R)).2 (t * i + 1) (by omega)
  obtain ⟨L, hL⟩ : ∃ L, L = BoxOutputIndex δ (Set.range η ∪ Set.range η⁻¹) (t * i + 1) := ⟨_, rfl⟩
  rw [← hL, ← A_succ] at hCoordBound fr
  have : Fintype L := (hL ▸ S.finite_level _).fintype
  replace hCoordBound : ∀ j, 2 ≤ j → Fintype.card L ≤ A j R := fun j l => (Nat.card_eq_fintype_card.ge.trans hCoordBound).trans (A_mono_left l R)
  let π : κ → L := fun c => ⟨η c, hL.ge (IsNoetherNormal.mono (Nat.zero_le _) (.inl ⟨c, rfl⟩))⟩
  let ξ : L → ℂ := fun a => RingHom.id ℂ a
  choose fa fb f1 f2 hCombined3 hConstraint using fun q : L => fr q q.2
  have hPreEight : FrameReduction (A 8 R) ξ (π ∘ I) := ⟨pre.1, fun q => (eq s κ η I _ (B 3) (n.trans (le_ack_iterate2 _ _)) (pre.mono (le_ack_iterate2 _ _)) q
    (isAlgebraicOverCoords_mono4 (K.bounded_dependence_of_quotient (B 2) (n.trans (le_ack_iterate2 _ _)) (polynomial_bound_map_int (f1 q)) (polynomial_bound_map_int (f2 q)) ((eval_map_int_eq_aeval _ _).trans_ne (hCombined3 q))
      (by rw [eval_map_int_eq_aeval, eval_map_int_eq_aeval]; exact hConstraint q)) (hAckCompose 1 2 3 le_rfl))).mono (hAckCompose _ 3 8 (by omega))⟩
  obtain ⟨g, f, g1, nz, hGSpec⟩ := IsNoetherNormal.lowerUnit_pow_mul_le (RingHom.id ℂ) π (I := I) (η := η) sec S hL.ge (fun c => .inl ⟨c, rfl⟩) hPreEight.right_independent_of_basis_change rfl hRegular H H0
  rw [← hE] at hGSpec
  have u0 : (π (J c₀)).1 = 1 := hc₀
  obtain ⟨a₀, a0, b₀, hbZeroBound, hAppBound, hz⟩ := IsNoetherNormal.exists_rep_of_unit_power_monomial (RingHom.id ℂ) p1 hZero5 ib S hL.ge (fun c => π (J c)) u0 (by positivity) g1 nz hGSpec
  have pr := (p1 L AlgNumbers ξ).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have hOneToEight := A_mono_left (show 1 ≤ 8 by omega) R
  have hTenStep := A_mono_left (show 8 ≤ 10 by omega) R
  obtain ⟨a₁, b₁, d1, d2, hAOneBound, e1⟩ := unmatchedRankBits s L ξ _ _ (B 8) (hCoordBound 8 (by omega)) hPreEight a₀ b₀ (|C| ^ t) hbZeroBound fun y hy u => (hAppBound y hy u).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)) (by positivity))
  let G : Set L × L × L × L → MvPolynomial L ℂ := fun u => X u.2.1 ^ t * X u.2.2.1 ^ E * X u.2.2.2 ^ (m * t + E)
  obtain ⟨a₂, b₂, p2, hATwoBound, hBTwoBound, hQ⟩ := hCoordDep s L ξ _ _ (B 10) (hCoordBound 10 (by omega)) (hPreEight.mono hTenStep) {u // ∃ Q, MonicRelationForRatio ξ (a₁ * G u) b₁ u.1 Q} a₁ b₁
    (fun u => G u.1) (fun u => u.1.1) ((projective_chart_result_of_embedding (B 9) (hCoordBound 9 (by omega))).trans (hAckCompose 1 9 10 le_rfl)) (d1.trans (hAckCompose _ 8 10 (by omega)))
    (d2.trans (hAckCompose _ 8 10 (by omega))) (fun c => (pr.mem_or_mem c).elim (fun c => (pr.mem_or_mem (by
      have := add_mem e1 (Ideal.mul_mem_right b₀ _ c)
      rwa [sub_add_cancel] at this)).elim a0 hAOneBound) hAOneBound) fun u => ⟨bound_mul_three_X_pow (B 10) s1 _ _ _ (by omega), u.2⟩
  have hSixtyBound := hAckCompose 40 10 60 (by omega)
  replace p2 := polynomial_bound_mono2 p2 hSixtyBound
  replace hATwoBound := polynomial_bound_mono2 hATwoBound hSixtyBound
  have hVanishMem : ∀ {P : MvPolynomial L ℂ}, productCoeff (A 60 R) P → eval ξ P = 0 → P ∈ definingIdealOver AlgNumbers ξ := fun p u =>
    Ideal.subset_span ⟨fun m => mem_algebraic_numbers_of_bound (p.2 m), u⟩
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties using hPreEight.2
  have hIndep : ∀ j ≤ 63, Indep ((fun j => (y j : ℂ)) ∘ I) (A 7 (A j R)) := fun j l => indep_iff_indep_complex_coe.1 (indep_anti ind (hAckCompose 7 j 70 (by omega)))
  obtain ⟨y', -, e', u1⟩ := (pre.mono (le_ack_iterate2 2 R)).ext eq (B 2) (n.trans (le_ack_iterate2 _ _)) (P := fun q : L => map (algebraMap ℤ ℂ) (fb q))
    (fun q => ⟨polynomial_bound_map_int (f2 q), (eval_map_int_eq_aeval _ _).trans_ne (hCombined3 q)⟩) sp (hCoordBound 2 le_rfl) id rfl hy (hIndep 2 (by omega))
  obtain rfl : y' = fun j => (y j : ℂ) := e'
  have hShiftSixty := (fourfold_add_le_A_one (B 59)).trans (hAckCompose 1 59 60 le_rfl)
  have hShiftSixtySix := (fourfold_add_le_A_one (B 65)).trans (hAckCompose 1 65 66 le_rfl)
  obtain ⟨x, hx, ex, hxSpec⟩ := (hPreEight.mono (A_mono_left (show 8 ≤ 60 by omega) R)).ext eq (B 60) (hCoordBound 60 (by omega))
    (P := fun o : Option (Option L) => o.elim a₂ fun o => o.elim b₂ fun q =>
      map (algebraMap ℤ ℂ) (rename (fun o : Option _ => o.elim q (π ∘ I)) (pderiv none (Q q))))
    (Option.rec ⟨p2, fun u => hBTwoBound (Ideal.mul_mem_right _ _ (hVanishMem p2 u))⟩ (Option.rec ⟨hATwoBound, fun u => hBTwoBound (Ideal.mul_mem_left _ _ (hVanishMem hATwoBound u))⟩
      fun q => ⟨polynomial_bound_mono2 (bound_map_rename_pderiv (B 8) s1 mulVec_eq_zero_of_det_ne_zero (cartanForm_map_one q) _ _) (hAckCompose 1 8 60 (by omega)), ((eval_map_int_eq_aeval _ _).trans (aeval_rename_option_elim ξ q _)).trans_ne (theta_structure_properties q)⟩)) sp
    (by have := hCoordBound 59 (by omega); have := K.P.eq_zero_of_zsmul_eq_zero (B 59) (k := 2); rw [Fintype.card_option, Fintype.card_option]; omega)
    π rfl hy (hIndep 60 (by omega))
  have hxMemK : ∀ q, x q ∈ k := fun q => by
    have := aeval_int_eq_zero_of_specialization hx (X q * rename π (fb q) - rename π (fa q)) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename]; exact sub_eq_zero.2 (hConstraint q))
    rw [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename, ex, sub_eq_zero] at this
    rw [eq_div_of_mul_eq ((eval_map_int_eq_aeval _ _).symm.trans_ne (u1 q)) this, ← coe_aeval_subfield, ← coe_aeval_subfield]
    exact div_mem (Subtype.prop _) (Subtype.prop _)
  obtain ⟨Y, rfl⟩ : ∃ Y : L → k, x = fun q => (Y q : ℂ) := ⟨fun q => ⟨_, hxMemK q⟩, rfl⟩
  obtain rfl : y = Y ∘ π := funext fun c => Subtype.ext (congrFun ex c).symm
  obtain ⟨z, hz'⟩ : ∃ z : k, (z : ℂ) = eval (fun q => (Y q : ℂ)) a₂ / eval (fun q => (Y q : ℂ)) b₂ :=
    ⟨⟨_, div_mem (eval_mem (fun i _ => hk _ (p2.2 i)) hxMemK) (eval_mem (fun i _ => hk _ (hATwoBound.2 i)) hxMemK)⟩, rfl⟩
  refine (top h0 (hAux51 hBaseCase hn) (I := π ∘ I) (a := m * t + E) (m := A 1 (A 60 R)) S hL.ge (fun c => π (J c)) u0 hx
    (fun a => (hI a).imp fun c => congrArg π) (fun q => ⟨hasPermutationExpansion_mono (cartanForm_map_one q) (A_mono_left (show 8 ≤ 66 by omega) R), complement_mul_add q, fun c => hxSpec (some (some q))
      ((eval_map_int_eq_aeval _ _).trans ((coe_aeval_subfield Y _).symm.trans (congrArg Subtype.val ((aeval_rename_option_elim Y q _).trans c))))⟩)
    (mul_ne_zero (Nat.cast_ne_zero.2 (A 60 R).factorial_ne_zero) (show z ≠ 0 from fun c => div_ne_zero (hxSpec none) (hxSpec (some none))
      (hz'.symm.trans (congrArg Subtype.val c)))) ht (B 66) (by
        have := hCoordBound 65 (by omega); have := hAckCompose 1 60 65 (by omega); have := le_ack_iterate2 65 R; have := A_mono_left (show 1 ≤ 65 by omega) R; omega)
    (indep_anti ind (hAckCompose 4 66 70 le_rfl)) fun v τ t0 hTauProp x' x₁ c p q o hp hq => ?_).trans_eq (by rw [A_apply_A])
  obtain ⟨W, hWBound, hWDist, hWSpec⟩ := hQ ⟨(_, π (J c), p, q), (hz _ x' x₁ c p q o hp hq).imp fun _ => translateWitt pr hbZeroBound (by
    convert Ideal.mul_mem_right (G (∅, π (J c), p, q)) _ e1 using 1
    simp only [G]; ring)⟩
  have := hWBound.2 _ hx (show eval _ b₂ ≠ 0 from hxSpec (some none))
  simp only [G, map_mul, map_pow, eval_X] at this
  rw [mul_div_right_comm, ← hz'] at this
  rw [mul_assoc]
  refine hFourthRoots k {q | v (Y q) ≤ 1} _ W v τ (fun q => Y q.1) _ (B 60) ((Fintype.card_subtype_le _).trans (hCoordBound 60 (by omega))) hk hWBound.1 (hWDist.trans hSixtyBound)
    (fun i => polynomial_bound_mono2 (hWSpec i) hSixtyBound) t0 hTauProp (fun q => q.2) ?_
  push_cast
  exact this
theorem frame_height_criterion_of_decay (h0 : MixedShimura2.Special2.GlobalSections2) (p1 : Siegel2.F.hMulBound6) (s1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (mulVec_eq_zero_of_det_ne_zero : Siegel2.FrobeniusProjectiveFiltration.hErrorNonneg2) : frameHeightBoundCriterion :=
  eventual_height_le_epsilon_mul h0 p1 s1 mulVec_eq_zero_of_det_ne_zero PureShimura2.Z.A.filteredWindow PureShimura2.Z.A.tame_analytic_is_rational PureShimura2.Z.A.bounded_quotient_integral ProjectiveJacobian.hGlb
end PureShimuraBounds2.Z.FrameHeightCriterion
