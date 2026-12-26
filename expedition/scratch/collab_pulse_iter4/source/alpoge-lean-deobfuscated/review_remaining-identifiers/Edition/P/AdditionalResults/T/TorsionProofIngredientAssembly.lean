/- Reading edition
Bundles the many lemma statements into one structure and chains them to prove the
discriminant bound, the small spread set bound and the Möbius relation conclusion.
-/

import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def ExistsBalancedSubset : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L),
  ∃ τ A, S.IsBalancedSubset τ A

def BalancedSubsetGivesVanishingRelation : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L) (τ : AffineShift K L)
  (A : Finset K), S.IsBalancedSubset τ A → ∃ thetaChar, S.IsVanishingRelation thetaChar

def BalancedSubsetGivesNormalization : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L) (τ : AffineShift K L)
  (A : Finset K), S.IsBalancedSubset τ A → S.hasFewClosePoints τ

def GenericCurveDistanceBound : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L) (τ : AffineShift K L)
  (SampleDomain : L[X][X]), IsAdmissibleCurve S.P.m SampleDomain → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < (S.on SampleDomain).card →
  ∃ ExponentVector : Finset (L × L), ExponentVector.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ∧ ∀ z, ev SampleDomain z = 0 → z ∉ ExponentVector →
    S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U → S.P.T * S.pairDistance τ z ≤ S.Λ.wt

def ExistsBalancedComplexPair : Prop := ∀ (r : ℕ) (T : Finset ℂ), 2 ≤ r → 65 * r ≤ T.card → ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧
  r ≤ (T.filter fun x => ‖x - a‖ ≤ ‖a' - a‖).card ∧ r ≤ (T.filter fun x => 2 * ‖a' - a‖ ≤ ‖x - a‖).card

def SmallEvaluationBasisCardBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (U : ℝ) (n : ℕ) (T : Finset K), (finrank ℚ K : ℝ) ≤ U →
  120 * U ≤ n → HasSmallEvaluationBasis U n (T : Set K) → T.card < 65 * n ^ 2

def LargeComponentHasGenericHeightRatio : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L)
  (thetaChar SampleDomain : L[X][X]), S.IsVanishingRelation thetaChar → S.IsLargeComponent thetaChar SampleDomain → ∃ ρ, S.HasGenericHeightRatio SampleDomain ρ

def GenericFiberStep : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L)
  (thetaChar O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : AffineShift K L), S.IsOrderedComponentPair thetaChar O₁ O₂ ρ₁ ρ₂ →
  ∃ seeds : Finset L, seeds.card ≤ 3 * S.P.m * S.P.quarticErrorBound ∧ ∀ x, x ∉ seeds → ∀ n, SplitsToDepth thetaChar (n + 2) x →
    Full2 O₁ O₂ x ∧ (∃ x', SharesFiber O₁ O₂ x x' ∧ x' ≠ x) ∧ ∀ y ∈ periodPoints2 O₁ x, S.IsGoodPoint2 τ₁ τ₂ ρ₁ (x, y) ∧
      ∀ x' ∈ periodPoints2 (swap O₂) y, S.IsGoodPoint2 τ₁ τ₂ ρ₂ (x', y) ∧ SplitsToDepth thetaChar n x'

def FiberStepHeightAndDistanceBounds : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L)
  (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : AffineShift K L) (x y x' : L) (i : ℕ), 1 ≤ S.P.m * ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ S.P.m → i ≤ S.P.m →
  S.IsGoodPoint2 τ₁ τ₂ ρ₁ (x, y) → S.IsGoodPoint2 τ₁ τ₂ ρ₂ (x', y) →
  S.P.E * S.A.hh x ≤ (i + 1) * (12 * S.P.m * S.P.quarticScaleBound) * S.U →
    S.P.E * S.A.hh x' ≤ (i + 2) * (12 * S.P.m * S.P.quarticScaleBound) * S.U ∧ S.P.s₀ * S.A.hh x' ≤ S.U ∧
      S.P.T * S.shiftDist τ₁ x x' ≤ 2 * S.Λ.wt ∧ S.P.T * S.shiftDist τ₂ x x' ≤ 2 * S.Λ.wt

def GenericFiberClosure : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L)
  (thetaChar O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : AffineShift K L), S.IsOrderedComponentPair thetaChar O₁ O₂ ρ₁ ρ₂ → S.hasFewClosePoints τ₁ →
  ∃ F : Finset K, F.card ≤ S.P.fail ∧ ∀ x ∈ S.X, x ∉ F → ∃ IsRelativelyClose, S.IsOrbitClosure O₁ O₂ τ₂ (S.s x) IsRelativelyClose

def ClosedFiberDiscrepancySumZero : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]) (IsRelativelyClose : Finset L), IsAdmissibleCurve m O₁ → IsAdmissibleCurve m O₂ →
  degreeInX O₁ * yDegree O₂ ≤ yDegree O₁ * degreeInX O₂ → (∀ v ∈ IsRelativelyClose, Full2 O₁ O₂ v ∧ ∀ v', SharesFiber O₁ O₂ v v' → v' ∈ IsRelativelyClose) →
    ∑ v ∈ IsRelativelyClose, fiberDiscrepancy O₁ O₂ v = 0

def ExistsNonzeroFiberDiscrepancy : Prop := ∀ (L : Type) [Field L] [NumberField L] (O₁ O₂ : L[X][X]) (IsRelativelyClose : Finset L), IsRelativelyClose.Nonempty →
  (∀ v ∈ IsRelativelyClose, Full2 O₁ O₂ v ∧ (∃ v', SharesFiber O₁ O₂ v v' ∧ v' ≠ v) ∧ ∀ v', SharesFiber O₁ O₂ v v' → v' ∈ IsRelativelyClose) →
    ∃ v ∈ IsRelativelyClose, fiberDiscrepancy O₁ O₂ v ≠ 0

def NonarchPolyPerturbation : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (G : L[X]) (T : Finset L) (f : L → L),
  G.natDegree < T.card → (∀ x ∈ T, G.eval x ≠ 0) → (∀ x ∈ T, ∀ a ∈ T, x ≠ a → w (f x - x) < w (x - a)) →
    ∃ x ∈ T, w (G.eval (f x) - G.eval x) < w (G.eval x)

def RelatedPairsLowerBound : Prop := ∀ (α : Type) (Y : Finset α) (rel : α → α → Prop) (n c : ℕ), 1 ≤ c → 8 * c ≤ n → n ≤ 2 * Y.card →
  (∀ T ⊆ Y, T.card = c + 1 → ∃ x ∈ T, ∃ a ∈ T, x ≠ a ∧ rel x a) →
    n ^ 2 ≤ 64 * c * ((Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card

def PadicRatioCountBound : Prop := ∀ (L ι : Type) [Field L] [NumberField L] (w : FinitePlace L) (p D M ν : ℕ) (I : Finset ι) (t : ι → L),
  p.Prime → w (p : L) < 1 → 1 ≤ M → (∀ i ∈ I, t i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, (minpoly ℚ (t i / t j)).natDegree ≤ D) →
  (∀ i ∈ I, (I.filter fun j => w (t j) = w (t i)).card ≤ ν) →
    I.card * -Real.log (w (p : L)) ≤ (2 * M + 1) * ν * -Real.log (w (p : L)) + D / M * ∑ i ∈ I, |Real.log (w (t i))|

def FinitePlaceLogSumHeightBound : Prop := ∀ (L : Type) [Field L] [NumberField L] (S : Finset (FinitePlace L)) (t : L),
  ∑ w ∈ S, |Real.log (w t)| ≤ 2 * logHeight₁ t

def RationalMapCloseValuesBound : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
  (p D M c : ℕ) (Y : Finset K) (P Q : L[X]) (f : K → L), p.Prime → w (p : L) < 1 → 1 ≤ M → finrank ℚ K ≤ D → 1 ≤ c →
  8 * c ≤ Y.card → P.natDegree ≤ c → Q.natDegree ≤ c →
  (∀ x ∈ Y, P.eval (s x) ≠ 0 ∧ Q.eval (s x) ≠ 0 ∧
    w (P.eval (s x) / Q.eval (s x)) ≤ w (P.eval (f x) / Q.eval (f x) - P.eval (s x) / Q.eval (s x))) →
  ∃ a e : K, e ≠ 0 ∧ (Y.card : ℝ) ^ 2 * -Real.log (w (p : L)) ≤ 64 * c * (Y.card * (2 * M + 1) *
    (Y.filter fun x => ¬ projectiveDistance w ![(s x - s a) / s e, 1] ![(f x - s a) / s e, 1] < 1).card * -Real.log (w (p : L)) +
      D / M * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (s x - s x'))|)

def NoOrderedComponentPair : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L)
  (thetaChar O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ), ¬ S.IsOrderedComponentPair thetaChar O₁ O₂ ρ₁ ρ₂

def NearlyMobiusRelated {K L : Type} [Field K] [Field L] (s s' : K →+* L) (X : Finset K) (B : ℕ) : Prop :=
  ∃ a b c e : L, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧ ∃ X' ⊆ X, X.card ≤ X'.card + B ∧
    ∀ x ∈ X', a * s x * s' x + b * s x + c * s' x + e = 0

def MobiusRelationOfAdapted : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : PairedEmbeddingData K L) (thetaChar : L[X][X]),
  S.IsSplittingRelation thetaChar → NearlyMobiusRelated S.s S.s' S.X (2 * S.P.m * S.P.N)

def PolynomialDescentToSubfield : Prop := ∀ (G : AlgNumbers[X][X]) (V : Finset AlgNumbers) (n : ℕ), ∃ Y : Finset AlgNumbers,
  ∀ (L : Type) [Field L] (j : L →+* AlgNumbers), (∀ y ∈ Y, y ∈ j.range) →
    ∃ H : L[X][X], H.map (mapRingHom j) = G ∧ ∀ v, j v ∈ V → SplitsToDepth H n v

def SpreadGainImpliesEmbeddingRelation : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* AlgNumbers) (P : InterpolationParams) (U : ℝ) (X : Finset K) (t : K → K),
  finrank ℚ K ^ 2 ≤ P.D → 1 ≤ U → AdelicallyClose σ σ' P.p₀ (U / P.Q) →
  (∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : HeightApproximation L P (U * finrank ℚ L), A.Fits s X t) →
    NearlyMobiusRelated σ σ' X (2 * P.m * P.N)

structure ProofIngredients : Prop where
  p1 : hMulBound6
  p2 : hMulBound6 → BinaryPolynomial2
  dyadic_theta_dependence_of_components : hErrorNonneg2
  localStep : hErrorNonneg2 → embeddingDist_pseudometric_facts
  grid : exists_swapped_interval_data
  pairStep : hMulBound6 → hErrorNonneg2 → PairDistanceEqZeroOnPairedImage
  weight_quintic : exists_distinct_congruent_embeddings
  decay_rate : hMulBound6 → log_discr_le_sq_mul_sum_log_primes
  discr_bound_no_gain : exists_distinct_congruent_embeddings → log_discr_le_sq_mul_sum_log_primes → hRateLe
  x1 : exists_bounded_normalized_minor
  scaled_C_zero_add_beta_le_C_zero_aux : exists_bounded_normalized_minor → log_ratio_le_det_defects
  ratioReps : log_det_defect_le_row_heights
  framesOfTwoLeX : log_ratio_le_det_defects → exists_common_evaluation_bases
  weighted_distance_sum_bound : BinaryPolynomial2 → hErrorNonneg2 → log_det_defect_le_row_heights → exists_common_evaluation_bases → BoxPolynomialBasics → ProductBasisSpansBox → WeightedDistanceSumBound
  bound6 : BoxPolynomialBasics
  comparison2 : BoxPolynomialBasics → CurveFiberRootFacts
  extension2 : BoxPolynomialBasics → ProductGridVanishing
  transfer7 : BoxPolynomialBasics → ProductBasisSpansBox
  c1 : BoxPolynomialBasics → exists_ne_zero_dvd_of_finrank_lt2
  c2 : BoxPolynomialBasics → CurveFiberRootFacts → exists_ne_zero_dvd_of_finrank_lt2 → card_common_zeros_le_of_not_dvd
  finiteness_branch_of_auxiliary_results : BoxPolynomialBasics → card_common_zeros_le_of_not_dvd → curve_evaluation_finrank
  slotLabels : exists_small_height_kernel_vector
  widthFactor : BoxPolynomialBasics → exists_ne_zero_dvd_of_finrank_lt2 → card_common_zeros_le_of_not_dvd → exists_small_height_kernel_vector → generic_curve_height_upper_bound
  box_fact : BoxPolynomialBasics → exists_cleared_rational_substitution
  box_consequence : BoxPolynomialBasics → SupportingConditions
  fiber_root_step : BoxPolynomialBasics → CurveFiberRootFacts → card_common_zeros_le_of_not_dvd → generic_split_fiber_card
  stage_gain_bound : BoxPolynomialBasics → CurveFiberRootFacts → exists_rational_fiber_discrepancy
  s1 : hErrorNonneg2 → ExistsBalancedSubset
  s2 : hErrorNonneg2 → embeddingDist_pseudometric_facts → PairDistanceEqZeroOnPairedImage → WeightedDistanceSumBound → BoxPolynomialBasics → ProductGridVanishing → BalancedSubsetGivesVanishingRelation
  conclusion_of_auxiliary_hypotheses : hErrorNonneg2 → embeddingDist_pseudometric_facts → WeightedDistanceSumBound → BoxPolynomialBasics → ProductGridVanishing → BalancedSubsetGivesNormalization
  hFrame6 : embeddingDist_pseudometric_facts → PairDistanceEqZeroOnPairedImage → WeightedDistanceSumBound → BoxPolynomialBasics → card_common_zeros_le_of_not_dvd → curve_evaluation_finrank → GenericCurveDistanceBound
  exists_balanced_complex_pair : ExistsBalancedComplexPair
  card_bound_of_small_evaluation_basis : log_det_defect_le_row_heights → exists_common_evaluation_bases → ExistsBalancedComplexPair → SmallEvaluationBasisCardBound
  e1 : BoxPolynomialBasics → CurveFiberRootFacts → card_common_zeros_le_of_not_dvd → generic_curve_height_upper_bound → exists_cleared_rational_substitution → SupportingConditions → LargeComponentHasGenericHeightRatio
  e2 : BoxPolynomialBasics → CurveFiberRootFacts → card_common_zeros_le_of_not_dvd → SupportingConditions → generic_split_fiber_card → GenericCurveDistanceBound → GenericFiberStep
  fiber_step_height_and_distance_bounds : embeddingDist_pseudometric_facts → FiberStepHeightAndDistanceBounds
  generic_fiber_closure : embeddingDist_pseudometric_facts → GenericFiberStep → FiberStepHeightAndDistanceBounds → GenericFiberClosure
  sum_fiber_discrepancy_eq_zero : BoxPolynomialBasics → CurveFiberRootFacts → ClosedFiberDiscrepancySumZero
  hSix2 : ExistsNonzeroFiberDiscrepancy
  nonarch_poly_perturbation_holds : NonarchPolyPerturbation
  related_pairs_lower_bound_holds : RelatedPairsLowerBound
  padic_ratio_count_bound_holds : hMulBound6 → PadicRatioCountBound
  finite_place_log_sum_le_height : FinitePlaceLogSumHeightBound
  rational_map_close_values_holds : hErrorNonneg2 → NonarchPolyPerturbation → RelatedPairsLowerBound → PadicRatioCountBound → RationalMapCloseValuesBound
  hProduct4 : hMulBound6 → embeddingDist_pseudometric_facts → exists_rational_fiber_discrepancy → ExistsBalancedSubset → BalancedSubsetGivesNormalization → GenericFiberClosure → ClosedFiberDiscrepancySumZero → ExistsNonzeroFiberDiscrepancy → FinitePlaceLogSumHeightBound → RationalMapCloseValuesBound → NoOrderedComponentPair
  hScaleEstimate2 : exists_swapped_interval_data → BoxPolynomialBasics → SupportingConditions → LargeComponentHasGenericHeightRatio → NoOrderedComponentPair → MobiusRelationOfAdapted
  polynomial_descent_holds : PolynomialDescentToSubfield
  key : BoxPolynomialBasics → ExistsBalancedSubset → BalancedSubsetGivesVanishingRelation → MobiusRelationOfAdapted → PolynomialDescentToSubfield → SpreadGainImpliesEmbeddingRelation

theorem ProofIngredients.main_results_of_ingredients (h : ProofIngredients) : hRateLe ∧ SmallEvaluationBasisCardBound ∧ SpreadGainImpliesEmbeddingRelation := by
  have p2 := h.p2 h.p1
  have localStep := h.localStep h.dyadic_theta_dependence_of_components
  have pairStep := h.pairStep h.p1 h.dyadic_theta_dependence_of_components
  have framesOfTwoLeX := h.framesOfTwoLeX (h.scaled_C_zero_add_beta_le_C_zero_aux h.x1)
  have b := h.comparison2 h.bound6
  have c := h.extension2 h.bound6
  have weighted_distance_sum_bound := h.weighted_distance_sum_bound p2 h.dyadic_theta_dependence_of_components h.ratioReps framesOfTwoLeX h.bound6 (h.transfer7 h.bound6)
  have c1 := h.c1 h.bound6
  have c2 := h.c2 h.bound6 b c1
  have box_consequence := h.box_consequence h.bound6
  have s1 := h.s1 h.dyadic_theta_dependence_of_components
  have hFrame6 := h.hFrame6 localStep pairStep weighted_distance_sum_bound h.bound6 c2 (h.finiteness_branch_of_auxiliary_results h.bound6 c2)
  have generic_fiber_closure := h.generic_fiber_closure localStep (h.e2 h.bound6 b c2 box_consequence (h.fiber_root_step h.bound6 b c2) hFrame6) (h.fiber_step_height_and_distance_bounds localStep)
  have hProduct4 := h.hProduct4 h.p1 localStep (h.stage_gain_bound h.bound6 b) s1 (h.conclusion_of_auxiliary_hypotheses h.dyadic_theta_dependence_of_components localStep weighted_distance_sum_bound h.bound6 c) generic_fiber_closure (h.sum_fiber_discrepancy_eq_zero h.bound6 b) h.hSix2 h.finite_place_log_sum_le_height
    (h.rational_map_close_values_holds h.dyadic_theta_dependence_of_components h.nonarch_poly_perturbation_holds h.related_pairs_lower_bound_holds (h.padic_ratio_count_bound_holds h.p1))
  have e1 := h.e1 h.bound6 b c2 (h.widthFactor h.bound6 c1 c2 h.slotLabels) (h.box_fact h.bound6) box_consequence
  exact ⟨h.discr_bound_no_gain h.weight_quintic (h.decay_rate h.p1), h.card_bound_of_small_evaluation_basis h.ratioReps framesOfTwoLeX h.exists_balanced_complex_pair,
    h.key h.bound6 s1 (h.s2 h.dyadic_theta_dependence_of_components localStep pairStep weighted_distance_sum_bound h.bound6 c) (h.hScaleEstimate2 h.grid h.bound6 box_consequence e1 hProduct4) h.polynomial_descent_holds⟩

end TwoEmbeddingInterpolation.Resultant3
