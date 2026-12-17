/- Reading edition
Establishes monotone, step-by-step recursion bounds on height-versus-special dichotomies,
dropping dimension inductively and finally bounding all genera up to a fixed parameter.
-/

import P.MixedShimura.E.EffectiveReductionStepStatements
import P.MixedShimura.T.TowerBoundedIntermediateStatements
import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs
import P.MixedShimura.T.TorsionExclusionViaSymmetricTranslates
import P.MixedShimura.H.HeightInequalityAndInductionDrop
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
open MixedShimura2.Special2.G (cast2 rat_cast_mem_base_change span_induction_cast mem_base_change_iff_forall_linear_map mem_of_cast_mem_span commutator_mem_span lieOfPredicate commutator_mem mem_normalizer_iff3 tailIndicator lowProjection pp IsSymplecticLieWithLowScalar)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
set_option maxHeartbeats 400000 in
theorem recursion_step_add_two (E : Ext) (h0 : GlobalSections2) (wt : WeightedTensor) (ackermannBound2 : Special2.boundedRowTransition) (hRegular18 : ProductCompatibilityStatement) {M j R₀ : ℕ} (l : Special2.Lw g M) (hR : GrowthBounds.ScaleAtLeast65536 R₀)
    (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) (rc : Special2.PlaceBoundOrSmallSpecial j R₀ g r M fun _ T' O => maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O) :
    Special2.PlaceBoundOrSmallSpecial (j + 2) (GrowthBounds.E 1 R₀) g r M fun _ T' O => maximalThetaAtPlace M T' O := by
  obtain ⟨cc, reduction_framework_holds, rc⟩ := rc
  obtain ⟨_, _, hRelation3, -⟩ := l.2.1 g (.inl rfl)
  have hb2 := E.b.2.2.2.2.1 g r M _ _ hRelation3
  have M0 := hRelation3.grading_rep.1
  obtain ⟨q, eq⟩ : ∃ q, Fintype.card (PreservesUpper g r M) ^ 2 = q := ⟨_, rfl⟩
  have hq := eq.le
  have hRankMatch := (((IsPowerBounded.const 3).mul ((IsPowerBounded.const q).pow 2)).mul IsPowerBounded.id2).add IsPowerBounded.eq_zero_of_zsmul_eq_zero
  have hRankCard := (((IsPowerBounded.const (Fintype.card (UpperIndex r → LayeredIndex g M))).mul (((IsPowerBounded.eq_zero_of_zsmul_eq_zero.mul hRankMatch).add IsPowerBounded.one2).pow (Fintype.card (weights5 r)))).mul
    (hRankMatch.mul ((hRankMatch.mul hRankMatch).mul (IsPowerBounded.one2.add ((IsPowerBounded.const q).mul (IsPowerBounded.eq_zero_of_zsmul_eq_zero.mul hRankMatch)))))).add IsPowerBounded.one2
  obtain ⟨hBoundFst, hBoundSnd, hTowerBound2⟩ := hRankCard.outputMatrix (c' := GrowthBounds.slotDegree 40 R₀) ((by rw [← eq]; repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3) : GrowthBounds.Le 40 (GrowthBounds.E 0 R₀) _) hR)
  replace hRankCard : IsPowerBounded hBoundFst _ := hTowerBound2
  replace hBoundSnd : ∀ i, GrowthBounds.Le (i + 40) (GrowthBounds.E 0 R₀) hBoundFst := fun i _ => hBoundSnd.trans (GrowthBounds.tower_mono_height (Nat.le_add_left _ _) _)
  have matchSum := (((IsPowerBounded.const 3).mul IsPowerBounded.id2).mul hRankCard).pow cc
  obtain ⟨c, hMaxVal, hc⟩ := ((((matchSum.add (hRankCard.mul matchSum)).add (IsPowerBounded.const M)).add ((IsPowerBounded.const 3).mul hRankMatch)).add
    (((IsPowerBounded.const 3).mul IsPowerBounded.id2).mul hRankCard)).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by rw [← eq]; repeat' first | exact hBoundSnd _ | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  clear hBoundSnd hTowerBound2 eq
  refine ⟨c, hMaxVal, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, hnUpper⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc hnUpper
  have hFNonneg : 0 ≤ F := (Nat.cast_nonneg n).trans hnUpper
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℝ, Fintype.card (UpperIndex r → LayeredIndex g M) * (2 * F + 1) ^ Fintype.card (weights5 r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [hZDef] at hc
  have hOneLeZ : 1 ≤ Z := hZDef ▸ le_add_of_nonneg_left (by positivity)
  have hHost : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, hBoundA, rc⟩ := rc _ hHost
  have hPowNonneg15 : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc hPowNonneg15
  have hZWNonneg : 0 ≤ Z * W := by positivity
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, (add_comm _ _).trans_le (GrowthBounds.hBoundA (hR.E 1) (GrowthBounds.le_E 1 R₀) hMaxVal (by linarith) (by linarith)
    (by push_cast; linarith) hBoundA), fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have hyPos := ht_nonneg y
  have key : ∀ Q : ValuationSubring ℂ → Prop, LaurentPoly k (fun O => isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧
      (maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : weights5 r → ℤ) O, (∀ m, |a m| ≤ n) → HasValuationExponentVector M T' k c a O → Q O → modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a}) ≤ specialHull 𝔲 T' →
        ∀ T₁ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a})) T, ∀ T₁' ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g (Submodule.span ℚ {rationalMatrixOfIntCoordinates a})) T',
        ∀ (K : ComplexSubfield) [NumberField K] z z', specializationData4 M T₁ K z → specializationData4 M T₁' K z' → LaurentPoly K (fun O => isInertConjugate (coordinateRatio (co M T₁))
          (coordinateRatio (co M T₁')) O ∧ maximalThetaAtPlace M T₁' O ∧ ¬ DiagonalTorsion M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      LaurentPoly k (fun O => isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧ maximalThetaAtPlace M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q hQ2 H
    refine valuation_bound_of_nonempty_case (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := conjugate_ratio_height_le h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have hValuation := valuation_bound_finite_union (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => laurent_poly_mono ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (height_eq_logHeight_div_degree h0 k (y' i) ▸ height_le_total h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have hBoundedCoeffs := valuation_bound_finite_union (Q := fun O => ∃ c, ∃ a : weights5 r → ℤ, (∀ m, |a m| ≤ n) ∧ isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧ HasValuationExponentVector M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : weights5 r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => isInertConjugate (coordinateRatio (co M T)) (coordinateRatio (co M T')) O ∧ HasValuationExponentVector M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => valuation_bound_of_nonempty_case (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine laurent_poly_mono (place_bound_of_translate_heights E h0 wt (by linarith) hPowNonneg15 hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨b1, b2, first_index_card_le_two_pow_T, -, π, hPi, hNeZero48, hEvalNe30⟩ := b
        obtain ⟨_, s, rfl⟩ := (mem_central_lie_iff E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (MixedShimura2.partner T').smul_mem (t * 2) (ackermannBound2 g M l r T' k y' O π p.1 _ p.2 hT' b1 b2 hPi hNeZero48
          (((polarizationMatrix_isSymm p.2).map _).smul _) first_index_card_le_two_pow_T fun o => ⟨pattern_half_symmMatrix_eq p.2 o, hEvalNe30 o⟩)
        rw [smul_to_submodule _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1, smul_smul] at this
        exact le_sup_left (b := modular_uniform_below_budget g 𝔲) (by simpa [rationalMatrixOfIntCoordinates] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine laurent_poly_mono (valuation_bound_add_level wt M0 (laurent_poly_add_of_imp_or wt hQ2 (laurent_poly_add_of_imp_or wt (laurent_poly_mono hValuation (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (ht_nonneg y') (Nat.cast_nonneg n)))) hBoundedCoeffs fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (height_combination_inequality hyPos (by linarith) hOneLeZ q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, hmv, hQ⟩, hRest⟩
      refine or_iff_not_imp_left.2 fun hNotFirst => or_iff_not_imp_left.2 fun hNotSecond => ?_
      obtain ⟨π, hPiInt, hPiVal, hPiSpec⟩ := exists_uniformizer_of_valuation_lt_one k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => hPiVal (Subtype.ext x)
      have hMaxVal : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (hb2.off T' hT'.1).2 o
          have : Nonempty (LayeredIndex g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using hMaxVal
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => hPiSpec (y' (coordinateRatioIndex s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => hNotSecond ⟨_, ne none (some m), π, hPiInt, ?_⟩,
        le_of_not_gt fun x => hNotSecond ⟨_, ne (some m) none, π, hPiInt, ?_⟩⟩, mv, ⟨hRest, hmv, hs, fun z => hNotFirst ⟨mv, ⟨hmv,
          not_torsion_of_valuation_pattern hs v0 ha' (zero_mem _) fun m => by simp [pairIndicatorQuadraticValue, z]⟩, hQ⟩, π, hPiInt, hPiVal, ha'⟩, hQ⟩
      · rw [hT'.2.2, coordinateRatio, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) hPiInt.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) hPiInt.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← hZDef]
      push_cast
      calc _ ≤ Fintype.card (UpperIndex r → LayeredIndex g M) * (2 * F + 1) ^ Fintype.card (weights5 r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => laurent_poly_mono (key (fun _ => True) (laurent_poly_mono (r1.resolve_right fun x => nb
      (bound_mono2 x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun hNotRight => key _ (r2.resolve_right fun x => hNotRight
      (subspace_point_bound_mono x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (symmetric_subspace_sup hu (isSymmetric_span_symmMatrix a)) p p').1.resolve_right fun x => nb (bound_mono2
      (correspondence_of_translates E hRegular18 hu (isSymmetric_span_symmMatrix a) (span_symmMatrix_bounded_gens ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : rationalMatrixOfIntCoordinates a ∈ 𝔲 := by_contra fun hNotMem => hNotRight ⟨_, (((E.zero_add_shift_eq_mixed_add_zero.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (isSymmetric_span_symmMatrix a)).2.1,
    fun X x => ⟨x.1, mem_complexification_of_le le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := exists_complex_structure_add_central_block E hT'.1 (S := cast2 ℂ (rationalMatrixOfIntCoordinates a)) (((polarizationMatrix_isSymm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (mem_complexification_central_lie_iff E).1 (sub ⟨x, (mem_complexification_central_lie_iff E).2 ⟨_, rat_cast_mem_base_change (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, lie_block_eq_iff2 _ _ _ _ _ _ _ _ E.zero_add_shift_eq_mixed_add_zero.1] at e'
      exact hNotMem (mem_of_cast_mem_span (e'.2.2.2 ▸ s)),
    assemble_auxiliary_height_bound ((nilpotent_family_of_symmetric E (isSymmetric_span_symmMatrix a)).2 _ (generator_bound_mono (span_symmMatrix_bounded_gens ha) (Nat.le_add_right _ _)))⟩
  have hSpanLe := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, first_index_card_le_two_pow_T, -, π, -, hNeZero48, hEvalNe30⟩ := b
  have no := hQ.resolve_right (not_torsion_of_valuation_pattern first_index_card_le_two_pow_T ((map_ne_zero _).2 fun x => hNeZero48 (Subtype.ext x)) hEvalNe30 (𝔲.smul_mem _ hk) (pattern_half_symmMatrix_eq a))
  exact laurent_poly_mono ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => hNotRight (smallSubSpecial_of_translate E hu hSpanLe (span_symmMatrix_bounded_gens ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (mem_orbit_of_translates E (fun γ h => ((hb2.mem γ).1 h).1) hT'.1
      ⟨w.1, mem_complexification_of_le (lie_span_mono E hSpanLe) w.2⟩ ⟨w'.1, mem_complexification_of_le (lie_span_mono E hSpanLe) w'.2⟩ o)⟩) le_rfl
end MixedShimura2.PointedDifferentialAlgebra
end
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2 NumberField
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence hasSmallSubSpecial isSpecialUpTo SmallSubSpecialStatement DimensionReductionStatement GlobalSections2 symmetricSpan ht LaurentPoly isInertConjugate IsInertiaOnAlgebraic specializationData4 placeCountOrCorrespondence WeightedTensor maximalThetaAtPlace DiagonalTorsion weights5 pairIndicatorQuadraticValue)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
theorem recursion_bound_mono {j j' b b' M : ℕ} {P} (h : Special2.PlaceBoundOrSmallSpecial j b g r M P) (hj : j ≤ j') (hb : b ≤ b') : Special2.PlaceBoundOrSmallSpecial j' b' g r M P :=
  h.imp fun _ x => ⟨x.1.trans hb, fun A a => (x.2 A a).imp fun _ y =>
    ⟨y.1.trans ((GrowthBounds.E_mono j (Nat.add_le_add_right hb _)).trans (GrowthBounds.E_mono_index hj _)), y.2⟩⟩
theorem recursion_of_dimension_drop (h0 : GlobalSections2) (wt : WeightedTensor) (gc : GaloisTransportExists) {M c2 j R₀ : ℕ} (M0 : 0 < M) (hTwoLeCube : 8 ∣ M) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hM : M ≤ R₀)
    (b2 : c2 ≤ R₀) (hq : ∀ a ≤ g, Fintype.card (PreservesUpper a r M) ^ 2 ≤ R₀)
    (ih : ∀ a < g, Special2.PlaceBoundOrSmallSpecial j R₀ a r M (fun _ _ _ => True) ∧ NormalizedThetaGaloisAtLevel a M)
    (d2 : ∀ (X : ℝ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, 2 ≤ X →
      specializationData4 M T k y → isSpecialUpTo X T → ∃ g₀ < g, ∃ (T₀ : CoordinateFamily (g₀ + r)) (uPrime2 : Sub r) (k₀ : ComplexSubfield) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ specializationData4 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      depth4 uPrime2 ∧ ∀ (σ : ℂ ≃+* ℂ) T' baseTwin 𝔲 (Y : ℝ), depth4 𝔲 → σ (Special2.seq2 M) = Special2.seq2 M → F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T' →
      F.GaloisRelated (siegelBlockMatrices g₀ r) (MixedShimura2.co M) σ T₀ baseTwin → smallAdmissibleCorrespondence (𝔲 ⊔ uPrime2) Y baseTwin T₀ → smallAdmissibleCorrespondence 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c ≤ GrowthBounds.slotDegree 99 R₀, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y y', depth4 𝔲 → specializationData4 M T k y →
      specializationData4 M T' k y' → isSpecialUpTo A T' →
      LaurentPoly k (isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T'))) (ht y / A + A ^ c) ∨ smallAdmissibleCorrespondence 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc1 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, b1, hc1⟩ : ∃ c1 ≤ R₀, ∀ a < g, c0 a ≤ c1 := ⟨_, le_rfl, hc1⟩
  obtain ⟨q, hQLe20, hq⟩ : ∃ q ≤ R₀, ∀ a ≤ g, Fintype.card (PreservesUpper a r M) ^ 2 ≤ q := ⟨_, le_rfl, hq⟩
  have pE := IsPowerBounded.id2.pow c2
  have matchSum := (((((IsPowerBounded.const q).add IsPowerBounded.one2).pow 2).mul (pE.pow 4)).mul IsPowerBounded.id2).pow c1
  obtain ⟨c, hMaxVal, hc⟩ := (((IsPowerBounded.one2.add ((pE.pow 3).mul matchSum)).add (IsPowerBounded.const M)).add ((IsPowerBounded.id2.add matchSum).pow c2)).outputMatrix (GrowthBounds.le_tower_of_le_base hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨c, hMaxVal, fun A A2 𝔲 T T' k _ y y' hu hT hT' hLarge10 => or_iff_not_imp_right.2 fun nb => ?_⟩
  clear hMaxVal hR
  have hc := (hc A A2).2
  beta_reduce at hc
  have hOneLePow : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hHost : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hOneLePow)))
  have hn := fun h₁ n => scaled_height_ineq (h₁ := h₁) (n := n) hOneLePow q0 (ht_nonneg y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans hHost) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc hHost hn
  have hPowNonneg15 : 0 ≤ A' ^ c1 := by positivity
  have hWLe3 : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have hPowDiv2 : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have hyPos := div_nonneg (ht_nonneg y) (zero_le_two.trans A2)
  refine laurent_poly_mono (valuation_bound_add_level wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (valuation_bound_of_nonempty_case (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({Special2.seq2 M} ∪ Set.range (coordinateRatio (MixedShimura2.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := finiteDimensional_of_subfield_le le
  have := binaryEquiv (IntermediateField.adjoin ℚ ({Special2.seq2 M} ∪ Set.range (coordinateRatio (MixedShimura2.co M T'))))
  obtain ⟨a, ha2, T₀, uPrime2, k₀, _, y₀, hyZero, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({Special2.seq2 M} ∪ Set.range (coordinateRatio (MixedShimura2.co M T'))))
    (fun i => ⟨coordinateRatio (MixedShimura2.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ hLarge10
  obtain ⟨S, hS, hSSpec⟩ := left_independent_input_proof hyZero y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (conjugate_ratio_height_le h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans hOneLePow))
  have hTransfer : ∀ {O σ}, IsInertiaOnAlgebraic O σ → O.valuation (M : ℂ) = 1 → (coordinateRatio (MixedShimura2.co M T') = fun i => σ (coordinateRatio (MixedShimura2.co M T) i)) →
      σ.symm (Special2.seq2 M) = Special2.seq2 M ∧ ∀ i, σ.symm (coordinateRatio (MixedShimura2.co M T') i) = coordinateRatio (MixedShimura2.co M T) i := fun i v e =>
    ⟨inertia_fixes_level_root (inertia_symm i) M0 hTwoLeCube v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine laurent_poly_mono (valuation_bound_finite_union wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, IsInertiaOnAlgebraic O σ ∧
      (coordinateRatio (MixedShimura2.co M T') = fun i => σ (coordinateRatio (MixedShimura2.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => valuation_bound_of_nonempty_case ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := ht_nonneg y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := hTransfer i₂ v₂ e₂
    obtain ⟨baseTwin, -, -, hCo⟩ := gc a r M M0 (ih a ha2).2 σ₂.symm (fixes_root_of_fixes_level_root M0 z₂) T₀ h₀.1
    have hCoEq : ∀ i, coordinateRatio (MixedShimura2.co M baseTwin) i = σ₂.symm (y₀ i) := fun i => by rw [ratios_eq_of_proportional hCo.2.2, coordinate_ratios_map_aut, h₀.2.2]
    obtain ⟨K, factorialBoundedForms, lK, curveDifferential, legendrePointEmbedding⟩ := paired_row_product_of_base_input k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨hSSpec σ fun a ha => hσ a (le ha), hSSpec ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := maps_adjoin_into_of_maps_generators σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := binaryEquiv K
    obtain ⟨B, -, hB⟩ := hc0 a ha2 A' hHost
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a ha2)
    rcases (hB (𝔲 ⊔ uPrime2) baseTwin T₀ K (fun i => ⟨_, legendrePointEmbedding (.inr i)⟩) (fun i => ⟨_, legendrePointEmbedding (.inl i)⟩) (symmetric_subspace_sup hu hu₁)
      ⟨hCo.2.1, lK hT.2.1, fun i => (hCoEq i).symm⟩ ⟨h₀.1, lK hT.2.1, h₀.2.2⟩).1 with w | n
    · refine laurent_poly_mono (((wt k).2.2.2 K _ _ (S.card * S.card) lK).2 (curveDifferential.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [hCoEq, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact conjugate_ratio_height_le h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a ha2.le)
    · refine absurd (bound_mono2 (tr σ₂.symm T baseTwin 𝔲 _ hu z₂ ⟨hT'.1, hT.1, proportional_of_coordinate_ratios_eq ?_⟩ hCo (bound_mono2 n up)) ?_) nb
      · rw [coordinate_ratios_map_aut]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, hSSpec (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := agree_on_adjoin_of_agree_on_set σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(hTransfer i v e).1.trans (hTransfer i₁ v₁ e₁).1.symm, ((hTransfer i v e).2 j).trans ((hTransfer i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]
theorem full_recursion_bound (E : Ext) (h0 : GlobalSections2) (wt : WeightedTensor) (ackermannBound2 : Special2.boundedRowTransition) (hRegular18 : ProductCompatibilityStatement) (rc : Special2.ConjugatePlaceStatement) (gatherAt : Special2.MaximalThetaPlaceStatement) (d1 : Special2.SpecialUpToSmallSubStatement)
    (d2 : Special2.GenusDescentStep) {M R : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R) (hr : r ≤ R) (hM : M ≤ R) (g : ℕ) : g ≤ R →
    (∀ a ≤ g, Special2.Lw a M ∧ Special2.LambdaSystemBound a r M R) → Special2.PlaceBoundOrSmallSpecial 31 (GrowthBounds.slotDegree (198 * (g + 1)) (GrowthBounds.E 71 R)) g r M fun _ _ _ => True := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  intro hg lv
  have l := (lv g le_rfl).1
  have hRelation3 : ∀ a ≤ g, TaggedIndex a M := fun a ha => ((lv a ha).1.2.1 a (.inl rfl)).imp fun _ x => x.imp fun _ y => y.1
  have M0 : 0 < M := (hRelation3 g le_rfl).elim fun _ x => x.elim fun _ y => y.grading_rep.1
  have cast2 : ∀ a ≤ g, Fintype.card (PreservesUpper a r M) ^ 2 ≤ GrowthBounds.E 71 R := fun a ha => by
    have := ha.trans hg
    exact (GrowthBounds.le_E_succ_of_Le (k := 70) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  have u0 := GrowthBounds.exponent_le_slotDegree (198 * g) (GrowthBounds.E 71 R)
  have u1 := u0.trans (GrowthBounds.exponent_le_slotDegree 99 _)
  have hBounds21 := recursion_step_add_two E h0 wt ackermannBound2 hRegular18 l (hR.E 70) (GrowthBounds.le_E_of_le _ hg) (GrowthBounds.le_E_of_le _ hr) (GrowthBounds.le_E_of_le _ hM)
    (rc g M l r R hR hg hr hM (lv g le_rfl).2)
  rw [GrowthBounds.E_comp] at hBounds21
  obtain ⟨c2, b2, d2⟩ := d2 g M hRelation3 r R hR hg hr hM
  obtain ⟨cp, bp, dp⟩ := recursion_of_dimension_drop h0 wt E.b.2.2.2.2.2 M0 (Dvd.dvd.trans (by norm_num) l.1) ((hR.E 71).slotDegree _)
    ((GrowthBounds.le_E_of_le _ hM).trans u0) ((GrowthBounds.up b2).trans u0) (fun a ha => (cast2 a ha).trans u0)
    (fun a ha => ⟨recursion_bound_mono (ih a ha (ha.le.trans hg) fun x y => lv x (y.trans ha.le)) le_rfl
      (GrowthBounds.tower_mono_height (by omega) _), (hRelation3 a ha.le).elim fun _ x => x.elim fun _ y => y.is_galois_of_algebraic_alg_closed⟩) d2
  obtain ⟨channelExp, hChannel, hBounds21⟩ := hBounds21
  obtain ⟨cd, rowSchedule, gatherAt⟩ := gatherAt g M l r R hR hg hr hM (lv g le_rfl).2
  obtain ⟨c1, b1, d1⟩ := d1 g r R hR hg hr
  obtain ⟨q, hQLe20, hq⟩ : ∃ q ≤ GrowthBounds.E 71 R, Fintype.card (PreservesUpper g r M) ^ 2 ≤ q := ⟨_, le_rfl, cast2 g le_rfl⟩
  replace hChannel := hChannel.trans u1
  replace rowSchedule := (GrowthBounds.up rowSchedule).trans u1
  replace b1 := (GrowthBounds.up b1).trans u1
  replace hQLe20 := hQLe20.trans u1
  have p1 := ((IsPowerBounded.const q).add IsPowerBounded.one2).mul IsPowerBounded.id2
  obtain ⟨c, hMaxVal, hc⟩ := ((((p1.pow channelExp).add (p1.pow cd)).add (((p1.pow cd).add IsPowerBounded.id2).pow cp)).add
    (p1.add (((p1.pow cd).add IsPowerBounded.eq_zero_of_zsmul_eq_zero).pow c1))).outputMatrix (GrowthBounds.le_tower_of_le_base (((hR.E 71).slotDegree (198 * g)).slotDegree 99) (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  rw [GrowthBounds.tower_comp, GrowthBounds.tower_comp, show 99 + 99 + 198 * g = 198 * (g + 1) by ring] at hMaxVal
  clear hChannel rowSchedule b1 hQLe20 bp b2 u1 u0 cast2
  refine ⟨c, hMaxVal, fun A A2 => ?_⟩
  replace hMaxVal := fun x y B => GrowthBounds.hBoundA (j := 27 + 2) (x := x) (A := A) (y := y) (B := B) ((hR.E 71).slotDegree _) (GrowthBounds.exponent_le_slotDegree _ _) hMaxVal
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hHost : 2 ≤ ((q : ℝ) + 1) * A := A2.trans (le_mul_of_one_le_left (zero_le_two.trans A2) (le_add_of_nonneg_left q0))
  have hWLe3 : 0 ≤ (((q : ℝ) + 1) * A) ^ channelExp := by positivity
  have hPowDiv2 : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have hBaseNonneg : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have hBaseTwoNonneg : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1 := by positivity
  replace hMaxVal := fun B => hMaxVal (((q : ℝ) + 1) * A) _ B (by linarith) (by linarith) ((Nat.floor_le hBaseTwoNonneg).trans (by linarith))
  obtain ⟨B, hBoundA, hBounds21⟩ := hBounds21 _ hHost
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, hMaxVal B hBoundA, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  clear hMaxVal hBoundA
  have hyPos := ht_nonneg y
  rcases gatherAt _ hHost T' k y' hT' with w | hLarge10
  · have key : ∀ Q : ValuationSubring ℂ → Prop, LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧
        maximalThetaAtPlace M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ channelExp) →
        LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      valuation_bound_of_nonempty_case (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => laurent_poly_mono (laurent_poly_add_of_imp_or wt h w fun O _ x =>
        (em (maximalThetaAtPlace M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (conjugate_ratio_height_le h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans hHost)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := hBounds21 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => laurent_poly_mono (key (fun _ => True) (laurent_poly_mono h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => bound_mono2 h (by linarith),
      r2.imp (key _) fun h => subspace_point_bound_mono h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (decomposition_input_bound_mono hLarge10 (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => laurent_poly_mono h (fun _ x => x.1) ?_) fun h => bound_mono2 h (by linarith),
      .inr (subspace_point_bound_mono (d1 _ 𝔲 hu T' hT'.1 hLarge10) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left hyPos (by linarith : 0 < A) (le_add_of_nonneg_left hPowDiv2)
    linarith
end MixedShimura2.PointedDifferentialAlgebra
end
