/- Reading edition
Combines coordinate duality and scheme translation bounds with explicit chart weights,
stage counts and height estimates to obtain a uniform model transfer.
-/

module
public import P.Arithmetic.W.WittChartCoordinateDuality
public import P.Arithmetic.A.AuxiliaryModelCoefficientBounds
public import P.Arithmetic.V.ValuationModelCriterionReduction
public import P.Arithmetic.U.UniformModelValueHeightBounds
public import P.Arithmetic.C.ChartTreeReductionTransfer
public import P.Arithmetic.W.WeightedHomogenizationIdentity
public import P.Arithmetic.T.TruncatedWittUnitNormalization
public import P.Arithmetic.Z.ZeroExponentWittReduction
public import P.Arithmetic.C.CoprimeWittExponentReduction
public import P.Arithmetic.H.HomogenizedUnitShiftReduction
public import P.Arithmetic.B.BoundedExponentFiltration
public import P.Arithmetic.I.IntegralNormalizedOrdersUnderInertia
public import P.Arithmetic.V.ValuationBoundFromCommonDenominator
public import P.Arithmetic.N.NormalizedValuationArithmetic
public import P.Arithmetic.B.BoundedIntegerRounding
public import P.Arithmetic.P.PrimeClassMultiplierConstruction
public import P.Arithmetic.E.ExceptionalPrimeLogarithmSum
public import P.Arithmetic.A.ArchimedeanScalingByRationalPowers
public import P.Arithmetic.A.AuxiliaryPlaceSumAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Height4.Applications6
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Approximation3 ArithmeticCore.UniformSelection.Approximation3.ValuationModelProof

theorem height_margin_of_level_bound {J X eta4 : ℝ} {k k' l D₀ c s C₁ W A dg : ℕ} (hk : 0 < k)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (hk' : 1 ≤ k') (hJNonneg : 0 ≤ J)
    (hSumLe59 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * eta4 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (eta4 + (dg : ℝ) ^ 2) := by
  have hBound := div_le_scaled_value_sub_height_costs J X eta4 k k' _ D₀ c s C₁ W A dg hk rfl hk' hJNonneg hSumLe59 hE hX
  have more := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hl)
    ((div_nonneg hJNonneg (Nat.cast_nonneg k)).trans hX)
  linarith

theorem model_bound_of_scheme_bounds (hConstruct8 : PrimeClassValuationInequality) (hM : PrimeClassMultipliers) {γ Φ B : Type} [Fintype B] {s : ℕ} (𝓜 : ImportedModel γ s Φ B)
    {k c D₀ C₁ l W dg C A k' κ m J₀ J₁ : ℕ} (hs : 0 < s) (hk : 0 < k) (hWPos14 : 0 < W)
    (hl : k * ((2 * D₀ + c + s + 3) * C₁ + 3) ≤ l) (third_joint_of_generation_and_bounds : k ≤ dg) (hA : W + C * (4 * W + 1) ≤ A)
    (hk' : k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W ≤ k') (hJ₁ : J₀ + (D₀ + W + A * dg ^ 2 + A + 1) ≤ J₁)
    (hApproximation11 : ∀ (J : ℝ) (cp : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), 1 ≤ J →
      (∀ g, integerLogHeight (cp g) ≤ J) → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → evalParameters cp t 𝓜.dl ≠ 0 →
      evalConstraintExpr cp (fun i => (t i : L)) ϑ 𝓜.W = 0 →
      ∃ v : ℤ, v ≠ 0 ∧ integerLogHeight v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val cp t ϑ a) ∧
        ∀ τ : L →+* ℂ, ‖τ (𝓜.val cp t ϑ a)‖ ≤ Real.exp (C₁ * J))
    (𝒜 : PrimeClassIndex B s A → AuxiliaryModel γ Φ B s A) (hInfEq2 : ∀ stage4, (𝒜 stage4).inf = stage4)
    (h𝒜 : ∀ stage4, IsAuxiliaryModel 𝓜 l c W D₀ (𝒜 stage4))
    (hReduction67 : ∀ stage4 cp, 𝓜.IsGradeExposed cp → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => 2 ^ l + 1)
        (R : PrimeClassIndex B s A → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ weightAtMost p _ _ 1 (4 * W : ℕ) ∧ ∀ f, R f ∈ weightAtMost p _ _ 1 (D₀ + 4 * W : ℕ) ∧
          R f ∈ weightAtMost p _ _ (Sum.elim 0 1) (4 * W : ℕ) ∧ (𝒜 stage4).CoordDual cp p (2 ^ l + 1) f Q₀ (R f))
    (hStep81 : ∀ stage4, schemeTranslationBoundAt (𝒜 stage4) dg (2 ^ l + 1) C (4 * W) k' κ m J₀ J₀) : modelTranslationBoundAt 𝓜 k κ m J₁ J₁ := by
  intro J cp t E hIndexJ hQ htSpec ht hdl hsep hE hELeQ L _ _ _ ϑ w β τ βi hcard hBeta hTau hEvalW hw hAux
  have hLogHtNonneg : ∀ x : ℤ, 0 ≤ integerLogHeight x := fun x => Real.log_nonneg (le_max_left _ _)
  have hSumLe59 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J :=
    le_trans (by exact_mod_cast (show D₀ + W + A * dg ^ 2 ≤ J₁ by omega)) hIndexJ
  have hOneLeJ1 : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show 1 ≤ J₁ by omega)
  have hALeJ1 : (A : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show A ≤ J₁ by omega)
  have hJ₀ : (J₀ : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast (show J₀ ≤ J₁ by omega)
  have hJ1 : (1 : ℝ) ≤ J := hOneLeJ1.trans hIndexJ
  have hJNonneg : (0 : ℝ) ≤ J := zero_le_one.trans hJ1
  have hCoeffBound : ∀ g, integerLogHeight (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right hOneLeJ1 (hLogHtNonneg (cp g))) (hQ g)
  have hMulLeJ : (A : ℝ) * integerLogHeight E ≤ J := (mul_le_mul_of_nonneg_right hALeJ1 (hLogHtNonneg E)).trans hELeQ
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have hC1Le : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have hTwoC1Le : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have hEvalDlNeZero : evalParameters cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [eval_with_parameters_rat_cast]
    exact_mod_cast hdl
  obtain ⟨-, hinv, hValSpec, -, -⟩ := htSpec L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr hEvalDlNeZero) hEvalW (fun f => by rw [ImportedModel.val]; field_simp)
  have hValNeZero : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, hConsLeSum, hVecMulZero, hIntegral⟩ := hApproximation11 J cp t L ϑ hJ1 hCoeffBound ht hdl hEvalW
  obtain ⟨a, Ps, cls, stage4, ha, hPs, hClsSpec, hfi, hineq⟩ := hConstruct8 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.twistedBlock w β τ βi v E ((C₁ : ℝ) * J) hs hWPos14 hA hConsLeSum hE hVecMulZero
    (fun y => ⟨(hinv y).1, (hIntegral y).1, (hIntegral y).2 τ⟩) hw
  beta_reduce at hClsSpec hfi hineq
  obtain ⟨hDomain, hProp, hnone, hsome, -⟩ := h𝒜 stage4
  have hBoundFamily := fun f => auxiliary_model_eval_identities (h𝒜 stage4) cp t a ϑ hEvalDlNeZero (fun n => (ha n).1) f
  have hif : ∀ f : PrimeClassIndex B s A, (if (𝒜 stage4).isActive2 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 stage4).isActive2 f
    · simp [(hDomain f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(hDomain f).mpr h0] at hb
      simp [this]
  refine hStep81 stage4 J cp (Sum.elim t a) 1 ?_ ?_ (auxiliary_model_admissible (h𝒜 stage4) htSpec) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans third_joint_of_generation_and_bounds) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hJ₀.trans hIndexJ
  · exact fun g => (mul_le_mul_of_nonneg_right hJ₀ (hLogHtNonneg _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' hJNonneg)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right hTwoC1Le hJNonneg
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, hDetProp⟩ := h𝒜 stage4
    obtain ⟨hD, -⟩ := hDetProp cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, map_eval_after_rename]
      exact hsep _
  · exact (le_of_eq (by simp [integerLogHeight] : integerLogHeight 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) hJNonneg)
  · rw [hProp, map_eval_after_rename]
    exact hBeta
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, map_eval_after_rename]
      exact hTau _
  · rw [hProp, ValuationModelProof.eval_constraint_map_rename]
    exact hEvalW
  · intro f
    rw [(hBoundFamily f).2.1]
    exact div_ne_zero (pow_ne_zero _ (hValNeZero _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (hIntegral (𝓜.fr 𝓜.root i)).1
      rw [hValSpec i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padic_val_nonneg_of_clear_denom hConsLeSum (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (sum_log_prime_divisors_le_height hM hConsLeSum hPs).trans (hVecMulZero.trans (mul_le_mul_of_nonneg_right hC1Le hJNonneg))
  · intro q hq
    obtain ⟨hβ, hValLeOne, hAgreeUpper⟩ := hClsSpec q hq
    have hyz := (hBoundFamily (cls q)).1 (fun y => (w q).valuation L y ≤ 1) hValLeOne
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, hAgree⟩ := hAgreeUpper ((hDomain (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(hBoundFamily (cls q)).2.2.1, map_zero]
    · rw [(hBoundFamily (cls q)).2.2.2 j, hβ, eval_with_parameters_rat_cast, map_mul, map_ratCast, (hw q).2 hAgree j g hg]
  · rw [hInfEq2 stage4]
    intro i
    have hn := ((hBoundFamily stage4).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJNonneg
  · rw [hInfEq2 stage4]
    intro i
    have hn := ((hBoundFamily stage4).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJNonneg
  · rw [hInfEq2 stage4]
    simp only [fun f => (hBoundFamily f).2.1, hif]
    refine le_trans ?_ hineq
    exact height_margin_of_level_bound hk hl (by omega) hJNonneg hSumLe59 hMulLeJ hAux
  · intro p _ hp _
    obtain ⟨Q₀, R, hQSpec, hRSpec, hR⟩ := hReduction67 stage4 cp htSpec p (by omega) (by omega)
    refine ⟨Q₀, R, hQSpec, mem_weight_at_most_of_le32 hRSpec (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨mem_weight_at_most_of_le32 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

def chartWeightParameter (b : ℕ) : ℕ := chartSizeExponent b (uniformChartDegreeBound b) b b

def chartDegreeAllowance (b : ℕ) : ℕ := 27 * uniformChartDegreeBound b * b ^ 2 * (4 * chartWeightParameter b)

def chartLevel (b : ℕ) : ℕ := b * ((2 * chartDegreeAllowance b + 4 * chartWeightParameter b + b + 3) * modelHeightConstant2 b + 3)

def reductionBound3 (b : ℕ) : ℕ := 2 ^ chartLevel b * b * (chartLevel b + 4 * chartWeightParameter b) + 4 * chartWeightParameter b

def stageExponentBound (transferCost : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  reductionBound3 b + transferCost b (2 ^ chartLevel b + 1) * (4 * reductionBound3 b + 1)

def modelTransferBound (transferCost : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  b + 2 * modelHeightConstant2 b + 1 + 2 * 2 ^ chartLevel b + stageExponentBound transferCost b + chartDegreeAllowance b + 4 * reductionBound3 b

def stageCountBound (transferCost : ℕ → ℕ → ℕ) (b : ℕ) : ℕ := b * (3 * (2 * stageExponentBound transferCost b + 1) ^ b)

end ArithmeticCore.UniformSelection.Height4.Applications6

namespace ArithmeticCore.UniformSelection.Height4
open AuxiliaryTheory ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Approximation3 Applications6

def schemeToModelInputSize (transferCost : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  auxiliarySchemeSize b (stageCountBound transferCost b) (chartLevel b) (stageExponentBound transferCost b + reductionBound3 b + chartDegreeAllowance b + 1) +
    (5 * b + 2 ^ chartLevel b + 4 * reductionBound3 b + modelTransferBound transferCost b + 3 * stageCountBound transferCost b + 3) +
    (chartDegreeAllowance b + reductionBound3 b + stageExponentBound transferCost b * b ^ 2 + stageExponentBound transferCost b + 1)

theorem scheme_to_model_transfer (hCharP : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxVar.AuxiliaryPolynomials p K)
    (transferCost : ℕ → ℕ → ℕ) : schemeToModelTransfer transferCost (schemeToModelInputSize transferCost) := by
  intro ackermannBound dyadicThreshold existsBound γ Φ B _ _ _ s 𝓜 k b m hs hk hb hGen
  have hResidueClosure : ∀ (p : ℕ) [Fact p.Prime], ChartTreeReductionBound p (PrimeCoordinates.PrimeFieldClosure p) := fun p _ =>
    auxiliary_from_reductions p _ (hCharP p _) (approximation_field_condition p _ weighted_homogenization) (approximation_over_prime_characteristic p _ (truncated_witt_normalization p) weighted_homogenization)
      (prime_characteristic_approximation_property p _ (truncated_witt_normalization p) weighted_homogenization) (filtered_space_exists _)
  have hSLeB : s ≤ b := by omega
  have hKLeB : k ≤ b := by omega
  have hB : Fintype.card B ≤ b := by omega
  have hg : 1 ≤ uniformChartDegreeBound b := by
    rw [uniformChartDegreeBound]
    omega
  have hc : 1 ≤ chartWeightParameter b := Nat.le_add_left 1 _
  have hSizeBound : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * uniformChartDegreeBound b ^ s) *
      (2000 * uniformChartDegreeBound b * s ^ 3) ^ s < 2 ^ chartWeightParameter b := by
    refine lt_of_le_of_lt ?_ (chart_size_lt_two_pow_exponent b (uniformChartDegreeBound b) b b)
    have hBPos : 0 < b := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hB)
      (Nat.mul_le_mul (Nat.succ_le_succ hGen.2.1.1) (Nat.pow_le_pow_right hg hSLeB)))
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSLeB 3)) s).trans
        (Nat.pow_le_pow_right (by positivity) hSLeB))
  obtain ⟨D₀, hD0Def⟩ : ∃ D₀, D₀ = 27 * uniformChartDegreeBound b * s ^ 2 * (4 * chartWeightParameter b) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ chartLevel b * s * (chartLevel b + 4 * chartWeightParameter b) + 4 * chartWeightParameter b :=
    ⟨_, rfl⟩
  have hD0Le : D₀ ≤ chartDegreeAllowance b := by
    rw [hD0Def, chartDegreeAllowance]
    gcongr
  have hWLe : W ≤ reductionBound3 b := by
    rw [hW, reductionBound3]
    gcongr
  have hn := stage_index_card_le (B := B) (s := s) hB hSLeB (le_refl (stageExponentBound transferCost b))
  rw [← stageCountBound] at hn
  have hsize : schemeToModelInputSize transferCost b = _ := schemeToModelInputSize.eq_1 transferCost b
  have hPowPos : 0 < 2 ^ chartLevel b := Nat.two_pow_pos _
  have hNonneg : 0 ≤ stageExponentBound transferCost b * b ^ 2 := Nat.zero_le _
  refine model_bound_of_scheme_bounds (valuation_bound_of_arithmetic_inputs normalized_order_int_of_inertia_fixed normalized_order_denominator_bound normalized_order_laws exists_bounded_rounding prime_class_multipliers exceptional_prime_log_bound (archimedean_scaling_of_rounding exists_bounded_rounding))
    prime_class_multipliers 𝓜 (c := 4 * chartWeightParameter b) (D₀ := D₀) (C₁ := modelHeightConstant2 b) (l := chartLevel b) (W := W) (dg := b)
    (C := transferCost b (2 ^ chartLevel b + 1)) (A := stageExponentBound transferCost b) (k' := modelTransferBound transferCost b)
    (J₀ := dyadicThreshold (schemeToModelInputSize transferCost b) m) hs hk (by omega) ?_ hKLeB ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ hIndexJ hκ ht hdl hLast => model_value_bounds_of_size 𝓜 hk hKLeB hSLeB hGen.1 hGen.2.1 hGen.2.2.1 hIndexJ hκ ht hdl hLast)
    (buildAuxiliaryModel 𝓜 _ (chartLevel b) (4 * chartWeightParameter b) W D₀) (fun _ => rfl) (build_auxiliary_model_spec 𝓜 _ _ _ _) ?_
    fun stage4 => existsBound b _ γ (Fin s) _ _ _ _ _ (4 * W) _ (schemeToModelInputSize transferCost b) m (Nat.succ_pos _) ?_
      (Polynomial.natDegree_map_le.trans hGen.2.1.1) ?_ ?_
      (built_auxiliary_scheme_bounded hGen hn (E := stageExponentBound transferCost b + reductionBound3 b + chartDegreeAllowance b + 1) (by omega)
        (by omega) stage4)
  · rw [chartLevel]
    gcongr
  · rw [stageExponentBound]
    gcongr
  · rw [modelTransferBound]
    omega
  · have hpos : 0 < schemeToModelInputSize transferCost b := by omega
    have hmul := Nat.le_mul_of_pos_right (dyadicThreshold (schemeToModelInputSize transferCost b) m) hpos
    rw [rescaledThreshold, add_one_mul]
    omega
  · intro stage4 cp hcp p _ hp hA
    subst hD0Def hW
    exact exists_weighted_coordinate_duals hResidueClosure 𝓜 hs (chart_degree_le_uniform_bound hGen) hc hSizeBound _ (build_auxiliary_model_spec 𝓜 _ _ _ _ stage4) cp hcp p hp hA
  · rw [modelTransferBound]
    omega
  · rintro f (_ | i)
    · exact Polynomial.natDegree_X_le.trans (by omega)
    · exact Polynomial.natDegree_map_le.trans (hGen.2.2.2.1 _).1
  · rw [Fintype.card_prod (PrimeClassIndex B s (stageExponentBound transferCost b)) Bool, Fintype.card_bool, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_option, Fintype.card_unit, Fintype.card_fin]
    omega

end ArithmeticCore.UniformSelection.Height4
