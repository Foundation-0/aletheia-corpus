/- Reading edition
Records monotonicity and admissibility transfers for the bound predicates and combines
prime selection with the reduction chain to derive lower, explicit, κ equals 2 and
computable bounds.
-/

module
public import P.Roth.T.TruncatedCountingAuxiliaryFramework
public import P.Roth.W.WeightedLowerBoundsCubicConsequences
public import P.Arithmetic.C.ComputableBoundsFromUniformExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

theorem truncatedAuxDegreeBound_bounds (n d t : ℕ) :
    n ≤ truncatedAuxDegreeBound n d t ∧ 3 ≤ truncatedAuxDegreeBound n d t ∧ 2 * factorGroupingRadius n d t ^ 2 + 7 ≤ truncatedAuxDegreeBound n d t := by
  have h : n ≤ rothIndexBound n d t := by
    unfold rothIndexBound hTwoBound
    generalize certificateDegreeBound (2 * (n - 1)) (rothBaseParameter n d t) = a
    generalize rothDegreeCorrection n d t = b
    generalize rothBaseParameter n d t = c
    omega
  unfold truncatedAuxDegreeBound
  generalize factorGroupingRadius n d t ^ 2 = a
  generalize rothIndexBound n d t = b at h ⊢
  generalize (d + 2 * auxiliaryDegreeParameter d t + 2) ^ 8 = c
  refine ⟨?_, by omega, by omega⟩
  nlinarith

theorem card_factor_types_le_auxDegree (n d t : ℕ) :
    Fintype.card (FactorSystemVar (factorGroupingRadius n d t ^ 2 + 1)) ≤ truncatedAuxDegreeBound n d t ∧
      Fintype.card (FactorRelationIdx (factorGroupingRadius n d t ^ 2 + 1)) ≤ truncatedAuxDegreeBound n d t ∧
      Fintype.card (FactorConstraintIdx (factorGroupingRadius n d t ^ 2 + 1)) ≤ truncatedAuxDegreeBound n d t := by
  have hk := (truncatedAuxDegreeBound_bounds n d t).2.2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  generalize factorGroupingRadius n d t ^ 2 = a at hk ⊢
  omega

theorem truncatedRadicalBound_mono {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : TruncatedRadicalBound n d κ β' C F) : TruncatedRadicalBound n d κ β C F := by
  intro x y hxy hm hH
  have hL := log_padded_tensor_nonneg2 F
  have h0 : 0 ≤ Real.log (pairHeight x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem sUnitSplitBound_mono {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : SUnitSplitBound n d κ β' C F) : SUnitSplitBound n d κ β C F := by
  intro S hS x y hxy hm hH
  have hL := log_padded_tensor_nonneg2 F
  have h0 : 0 ≤ Real.log (pairHeight x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h S hS x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem sUnitValueBound_mono {n d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : SUnitValueBound n d κ β' C F) : SUnitValueBound n d κ β C F := by
  intro S hS x y hxy hm hDist
  rcases h S hS x y hxy hm hDist with h1 | h1
  · exact Or.inl h1
  · by_cases hH : C * (1 + Real.log (binaryCoeffNorm F)) ≤ Real.log (pairHeight x y)
    · have hL := log_padded_tensor_nonneg2 F
      have h0 : 0 ≤ Real.log (pairHeight x y) := le_trans (mul_nonneg hC (by linarith)) hH
      exact Or.inr (by nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0])
    · exact Or.inl (not_le.mp hH)

theorem truncatedRadicalBound_of_neg_exponent {n d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 1 ≤ C)
    (hneg : (d : ℝ) - κ - 2 * β < 0) : TruncatedRadicalBound n d κ β C F := by
  intro x y _ _ hH
  have hL := log_padded_tensor_nonneg2 F
  have h0 : 0 < Real.log (pairHeight x y) := by nlinarith
  have hN : 0 ≤ truncatedLogCounting (n - 1) (evalBinary F x y) := Finset.sum_nonneg fun l hl =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hl).one_lt.le))
  nlinarith [mul_neg_of_neg_of_pos hneg h0]

theorem truncated_radical_lower_bound_of {C : ℕ → ℕ → ℕ → ℕ} (h : TruncatedRadicalBoundWith C) : TruncatedRadicalLowerBound := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => truncatedRadicalBound_mono (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem sunit_split_lower_bound_of {C : ℕ → ℕ → ℕ → ℕ} (h : SUnitSplitBoundWith C) : SUnitSplitLowerBound := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => sUnitSplitBound_mono (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem sunit_value_lower_bound_of {C : ℕ → ℕ → ℕ → ℕ} (h : SUnitValueBoundWith C) : SUnitValueLowerBound := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ F hF => sUnitValueBound_mono (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ F hF)⟩

theorem sadic_root_approx_of_ridout {C : ℕ → ℕ → ℕ} (h : RidoutBoundWithConstant C) : SAdicRootApproxBound := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα S hS x y hx hy hxy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα S hS x y hx hy hxy hY)

theorem abc_exponent_bound_of_seq {C : ℕ → ℕ} (h : AbcExponentBoundSeq C) : AbcExponentBound := by
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C t, fun a b c ha hb hab hc hC => ?_⟩
  have hr : (1 : ℝ) ≤ ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  exact lt_of_lt_of_le (h t a b c ha hb hab hc hC) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))

theorem truncated_radical_bound_of_selection {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelectionBound (FactorSystemVar (factorGroupingRadius n d t ^ 2 + 1)) (FactorRelationIdx (factorGroupingRadius n d t ^ 2 + 1)) (FactorConstraintIdx (factorGroupingRadius n d t ^ 2 + 1))
        n 2 (truncatedAuxDegreeBound n d t) (J₀ n d t) (Q n d t))
    (hP : factorAuxExistenceFor adm) (hL : primeSelectionToTruncatedCount) (hS : balancedToGeneralTruncatedCount) :
    TruncatedRadicalBoundFor adm fun n d t => fullRangeConstant (logHeightThresholdConstant (J₀ n d t) (Q n d t) (truncatedAuxDegreeBound n d t)) d := by
  intro n d t hn hd κ hκ F hF
  by_cases hβ : 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ
  swap
  · exact truncatedRadicalBound_of_neg_exponent (by unfold fullRangeConstant; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
      (by linarith)
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact hS n d _ κ _ hd
    (fun F' hF' ha => hL n d _ _ K h e t₀ _ _ κ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF

theorem exists_prime_selection_bound {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (n d t : ℕ) (hn : 0 < n) :
    ∃ J₀ Q : ℕ, PrimeSelectionBound (FactorSystemVar (factorGroupingRadius n d t ^ 2 + 1)) (FactorRelationIdx (factorGroupingRadius n d t ^ 2 + 1))
      (FactorConstraintIdx (factorGroupingRadius n d t ^ 2 + 1)) n 2 (truncatedAuxDegreeBound n d t) J₀ Q := by
  have hk := truncatedAuxDegreeBound_bounds n d t
  have hc := card_factor_types_le_auxDegree n d t
  obtain ⟨𝒯, hT, h⟩ := hC (FactorSystemVar _) (FactorRelationIdx _) (FactorConstraintIdx _) n 2 (truncatedAuxDegreeBound n d t) hc.1 hc.2.1 hc.2.2 hn
    hk.1 (by omega)
  obtain ⟨J₀, Q, hH⟩ := exists_common_grade_exposure hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem truncatedRadicalBoundFor_mono_adm {adm strongAdm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, strongAdm n d κ → adm n d κ)
    (h : TruncatedRadicalBoundFor adm C) : TruncatedRadicalBoundFor strongAdm C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem sUnitSplitBoundFor_mono_adm {adm strongAdm : ℕ → ℕ → ℝ → Prop} {C : ℕ → ℕ → ℕ → ℕ} (hA : ∀ n d κ, strongAdm n d κ → adm n d κ)
    (h : SUnitSplitBoundFor adm C) : SUnitSplitBoundFor strongAdm C :=
  fun n d t hn hd κ hκ F hF => h n d t hn hd κ (hA n d κ hκ) F hF

theorem lower_bounds_of_reductions {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (hP : binomialFactorAuxExistence) (hL : primeSelectionToTruncatedCount)
    (hS : balancedToGeneralTruncatedCount) (hCS : truncatedCountBoundReduction) (hConsequence4 : truncatedBoundConsequence) (hR : truncatedBoundToRidout) (hA : truncatedCountDepthTwoReduction) (hK : admissibilityImpliesBinomial) :
    TruncatedRadicalLowerBound ∧ SUnitSplitLowerBound ∧ SUnitValueLowerBound ∧ SAdicRootApproxBound ∧ AbcExponentBound := by
  choose! J₀ Q hBoundSpec10 using exists_prime_selection_bound hM hC
  have h := truncated_radical_bound_of_selection (J₀ := J₀) (Q := Q) (fun n d t hn _ => hBoundSpec10 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨truncated_radical_lower_bound_of h, sunit_split_lower_bound_of hs, sunit_value_lower_bound_of (hConsequence4 _ _ hs), sadic_root_approx_of_ridout (hR _ (sUnitSplitBoundFor_mono_adm hK hs)),
    abc_exponent_bound_of_seq (hA _ (truncatedRadicalBoundFor_mono_adm hK h))⟩

theorem main_bounds_of_reductions {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (hP : factorAuxExistenceFor SimpleOrSqrtKappa)
    (hL : primeSelectionToTruncatedCount) (hS : balancedToGeneralTruncatedCount) (hCS : truncatedCountBoundReduction) (hConsequence4 : truncatedBoundConsequence) (hR : truncatedBoundToRidout) (hA : truncatedCountDepthTwoReduction) :
    (∃ C : ℕ → ℕ → ℕ → ℕ, TruncatedRadicalBoundFor SimpleOrSqrtKappa C ∧ SUnitSplitBoundFor SimpleOrSqrtKappa C ∧ SUnitValueBoundFor SimpleOrSqrtKappa C) ∧
      SAdicRootApproxBound ∧ AbcExponentBound := by
  choose! J₀ Q hBoundSpec10 using exists_prime_selection_bound hM hC
  have h := truncated_radical_bound_of_selection (J₀ := J₀) (Q := Q) (fun n d t hn _ => hBoundSpec10 n d t (by omega)) hP hL hS
  have hs := hCS _ _ h
  exact ⟨⟨_, h, hs, hConsequence4 _ _ hs⟩, sadic_root_approx_of_ridout (hR _ hs), abc_exponent_bound_of_seq (hA _ h)⟩

theorem explicit_bounds_of_reductions {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : binomialFactorAuxExistence) (hL : primeSelectionToTruncatedCount)
    (hS : balancedToGeneralTruncatedCount) (hCS : truncatedCountBoundReduction) (hConsequence4 : truncatedBoundConsequence) (hR : truncatedBoundToRidout) (hA : truncatedCountDepthTwoReduction) (hK : admissibilityImpliesBinomial) :
    TruncatedRadicalBoundWith (truncatedCountHeightBound B) ∧ SUnitSplitBoundWith (truncatedCountHeightBound B) ∧ SUnitValueBoundWith (truncatedCountHeightBound B) ∧ RidoutBoundWithConstant (ridoutHeightBound (truncatedCountHeightBound B)) ∧
      AbcExponentBoundSeq (depthTwoHeightBound (truncatedCountHeightBound B)) := by
  have h : TruncatedRadicalBoundWith (truncatedCountHeightBound B) := truncated_radical_bound_of_selection (J₀ := fun n d t => B (truncatedAuxDegreeBound n d t))
    (Q := fun n d t => B (truncatedAuxDegreeBound n d t))
    (fun n d t hn _ => hB _ _ _ n 2 (truncatedAuxDegreeBound n d t) (card_factor_types_le_auxDegree n d t).1 (card_factor_types_le_auxDegree n d t).2.1
      (card_factor_types_le_auxDegree n d t).2.2 (by omega) (truncatedAuxDegreeBound_bounds n d t).1 (by have := (truncatedAuxDegreeBound_bounds n d t).2.1; omega))
    hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, hConsequence4 _ _ hs, hR _ (sUnitSplitBoundFor_mono_adm hK hs), hA _ (truncatedRadicalBoundFor_mono_adm hK h)⟩

theorem prime_selection_bound_uniform {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (n d t : ℕ) (hn : 2 ≤ n) :
    PrimeSelectionBound (FactorSystemVar (factorGroupingRadius n d t ^ 2 + 1)) (FactorRelationIdx (factorGroupingRadius n d t ^ 2 + 1)) (FactorConstraintIdx (factorGroupingRadius n d t ^ 2 + 1))
      n 2 (truncatedAuxDegreeBound n d t) (B (truncatedAuxDegreeBound n d t)) (B (truncatedAuxDegreeBound n d t)) :=
  hB _ _ _ n 2 (truncatedAuxDegreeBound n d t) (card_factor_types_le_auxDegree n d t).1 (card_factor_types_le_auxDegree n d t).2.1 (card_factor_types_le_auxDegree n d t).2.2
    (by omega) (truncatedAuxDegreeBound_bounds n d t).1 (by have := (truncatedAuxDegreeBound_bounds n d t).2.1; omega)

theorem explicit_simple_bounds_of_reductions {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : factorAuxExistenceFor SimpleOrSqrtKappa) (hL : primeSelectionToTruncatedCount)
    (hS : balancedToGeneralTruncatedCount) (hCS : truncatedCountBoundReduction) (hConsequence4 : truncatedBoundConsequence) (hR : truncatedBoundToRidout) (hA : truncatedCountDepthTwoReduction) :
    TruncatedRadicalBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound B) ∧ SUnitSplitBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound B) ∧ SUnitValueBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound B) ∧
      RidoutBoundWithConstant (ridoutHeightBound (truncatedCountHeightBound B)) ∧ AbcExponentBoundSeq (depthTwoHeightBound (truncatedCountHeightBound B)) := by
  have h : TruncatedRadicalBoundFor SimpleOrSqrtKappa (truncatedCountHeightBound B) := truncated_radical_bound_of_selection (J₀ := fun n d t => B (truncatedAuxDegreeBound n d t))
    (Q := fun n d t => B (truncatedAuxDegreeBound n d t)) (fun n d t hn _ => prime_selection_bound_uniform hB n d t hn) hP hL hS
  have hs := hCS _ _ h
  exact ⟨h, hs, hConsequence4 _ _ hs, hR _ hs, hA _ h⟩

def ExplicitBoundsComputable : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => truncatedCountHeightBound B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => ridoutHeightBound (truncatedCountHeightBound B) a.1 a.2)

theorem computable_bounds_of_reductions {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (modelInst : Computable B) (hc : ExplicitBoundsComputable)
    (hP : binomialFactorAuxExistence) (hL : primeSelectionToTruncatedCount) (hS : balancedToGeneralTruncatedCount) (hCS : truncatedCountBoundReduction) (hConsequence4 : truncatedBoundConsequence)
    (hR : truncatedBoundToRidout) (hA : truncatedCountDepthTwoReduction) (hK : admissibilityImpliesBinomial) : TruncatedRadicalComputable ∧ SUnitValueComputable ∧ SAdicRootApproxComputable := by
  obtain ⟨h1, -, h3, h4, -⟩ := explicit_bounds_of_reductions hB hP hL hS hCS hConsequence4 hR hA hK
  exact ⟨⟨_, (hc B modelInst).1, h1⟩, ⟨_, (hc B modelInst).1, h3⟩, ⟨_, (hc B modelInst).2, h4⟩⟩

theorem kappa_two_bounds_of_reductions {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : factorAuxExistenceFor SimpleOrSqrtKappa) (hL : primeSelectionToTruncatedCount)
    (hS : balancedToGeneralTruncatedCount) (hCS : truncatedCountBoundReduction) (hConsequence4 : truncatedBoundConsequence) (hR : truncatedBoundToRidout) (hA : truncatedCountDepthTwoReduction) (hFinal49 : pairedTruncatedBoundConsequences) :
    KappaTwoRadicalBoundWith chernoffDimensionParameter (fun d t => truncatedCountHeightBound B (chernoffDimensionParameter d t) d (chernoffStepParameter t)) ∧
      KappaTwoSplitBoundWith chernoffDimensionParameter (fun d t => truncatedCountHeightBound B (chernoffDimensionParameter d t) d (chernoffStepParameter t)) := by
  obtain ⟨h1, h2, -⟩ := explicit_simple_bounds_of_reductions hB hP hL hS hCS hConsequence4 hR hA
  exact hFinal49 _ h1 h2

theorem computable_simple_bounds_of_reductions {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (modelInst : Computable B) (hc : ExplicitBoundsComputable)
    (hP : factorAuxExistenceFor SimpleOrSqrtKappa) (hL : primeSelectionToTruncatedCount) (hS : balancedToGeneralTruncatedCount) (hCS : truncatedCountBoundReduction) (hConsequence4 : truncatedBoundConsequence)
    (hR : truncatedBoundToRidout) (hA : truncatedCountDepthTwoReduction) : TruncatedRadicalComputableSimple ∧ SAdicRootApproxComputable := by
  obtain ⟨h1, -, -, h4, -⟩ := explicit_simple_bounds_of_reductions hB hP hL hS hCS hConsequence4 hR hA
  exact ⟨⟨_, (hc B modelInst).1, h1⟩, ⟨_, (hc B modelInst).2, h4⟩⟩

end ArithmeticCore.Roth2
