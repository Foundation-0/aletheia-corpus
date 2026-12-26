/- Reading edition
Combines modular-form approximation with exponential decay off bounded sets to show
products of approximations are approximated within exp(−κ) by forms of higher weight.
-/

import P.PureShimura.W.WeightedNormAlgebraAndExpBounds
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
open Siegel2 (CoordinateFamily MatrixFamily EventuallyOnPositiveMultiples)
theorem product_approx_reduction_holds : productApproxReduction := by
  intro hS hD η hη D₀ y₀ t₀ hTZero n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ hTZero n
  obtain ⟨cD, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (cD + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec k k₀ κ f u₀ hk₀ hB hT hMain hAux hUZeroEstimate
  have hAbsDetLeX : |(killingMatrix2 D.L ℤ).det| ≤ (X : ℤ) := by unfold AdmissibleExtension at hBC; exact hBC.2.2.2.2.1
  have hDetSpec := hD' D X hn hDimX hAbsDetLeX
  have hSc := hS' D ι X t hDimX hn hBC hExistsE Γ Y B hYSpec
  have hCSAddOneLeBound : cS + 1 ≤ (2 * cS + 10) * (cD + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hKZeroPos : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have hCSLeKSum : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have hSectionEstimate : ∀ (K κ' : ℕ) (C : ℝ) (w : Vec2 D.n ℝ → ℂ), 0 < K → 1 ≤ C → coefficientSpace D Γ 1 K w →
      (∀ y ∈ D.X, norm2 D K w y ≤ C) → ∀ y ∈ D.X, ¬ IsReduced2 D ((X + Y + 1 + K + κ' + 2) ^ cD) y →
        norm2 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy hCase5
    have hCPos : 0 < C := by linarith
    have hNormInvC : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hCPos.le]
    have hb : ∀ y ∈ IsTrivialOn D (realSquareMatrix 1), norm2 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [normFromZero_smul, hNormInvC]
      exact (inv_mul_le_iff₀ hCPos).mpr (by linarith [hwb y (mem_fixedSet_one_iff.mp hy)])
    have := hDetSpec Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) hYSpec (isEquivariant_one D) (mul_one _) denomBound_one hK0
      (coefficientSpace_smul hw _) hb y (mem_fixedSet_one_iff.mpr hy) hCase5
    rw [normFromZero_smul, hNormInvC] at this
    exact (inv_mul_le_iff₀ hCPos).mp this
  have hOutsideEstimate : ∀ y, ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cD) y →
      ¬ IsReduced2 D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ cD) y := by
    intro y h h'
    exact h (hasUniformSpreadGain_mono (Nat.pow_le_pow_left (by omega) _) h')
  have hFLeOne : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D k (f i l) y ≤ 1 := by
    unfold normBoundedBy everyAtom at hMain; exact hMain
  have hUZeroMulFLeOne : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [normFromZero_mul]
    have a := hUZeroEstimate y (mem_domain_of_mem_fixedSet hy)
    have b := hFLeOne i l hl y hy
    have c0 := normFromZero_nonneg D k₀ u₀ y
    have c1 := normFromZero_nonneg D k (f i l) y
    nlinarith
  have hProductEstimate : ∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l),
      ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cD) y →
        norm2 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy hCase5
    rw [normFromZero_mul]
    have a := hSectionEstimate k₀ (2 * κ + 2 * cS + 3) 1 u₀ hKZeroPos le_rfl hAux hUZeroEstimate y (mem_domain_of_mem_fixedSet hy) (hOutsideEstimate y hCase5)
    have b := hFLeOne i l hl y hy
    have c1 := normFromZero_nonneg D k (f i l) y
    rw [one_mul] at a
    calc norm2 D k₀ u₀ y * norm2 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have hProductFamily : ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    projTorusParam_mul_left (projTorusParam_antitone hT (Nat.pow_le_pow_right hsB (by omega))) hAux
  have hParamPowLeB : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cD + 2) ^ cS ≤ B :=
    le_trans (exponent_tower_le (X + Y) k k₀ κ cS cD) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  try have hEEq := PureShimuraBounds2.WeightedTensor.FieldInequalityAt.eq hE
  have hENonneg : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_tail_sum_le_half_pow cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, coefficientSpace D Γ 1 (k₀ + k) v ∧
      (∀ i l, HasCompatibleGaloisLift D B (t i) l → ∀ y ∈ IsTrivialOn D (realSquareMatrix l), norm2 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cD) y →
        norm2 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, coefficientSpace_zero, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact hUZeroMulFLeOne i l hl y hy
      · rw [normFromZero_zero]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, hWitness, hv1, hVEstimate⟩ := ih (by omega)
      have hScaledDiffSpec := projTorusParam_smul_sub hProductFamily hWitness ((2 : ℂ) ^ j)
      have hScaledDiffBound : normBoundedBy D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold normBoundedBy everyAtom
        intro i l hl y hy
        rw [normFromZero_smul, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * norm2 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, hUBound, hu2⟩ := hSc (k₀ + k) _ _ hCSLeKSum hParamPowLeB hScaledDiffSpec hScaledDiffBound
      unfold everyAtom at hu2
      have hOutsideXEstimate : ∀ y ∈ D.X, ¬ IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cD) y →
          norm2 D (k₀ + k) u y ≤ E := by
        intro y hy hCase5
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact hSectionEstimate (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [hUBound y hy]) y hy hCase5
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, coefficientSpace_add hWitness (coefficientSpace_smul hu _), fun i l hl y hy => ?_,
        fun y hy hCase5 => ?_⟩
      · by_cases hCase5 : IsReduced2 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ cD) y
        · have h2 : norm2 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy hCase5
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : norm2 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * norm2 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold norm2; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := hProductEstimate i l hl y hy hCase5
          have b := hVEstimate y (mem_domain_of_mem_fixedSet hy) hCase5
          have c := hOutsideXEstimate y (mem_domain_of_mem_fixedSet hy) hCase5
          have s1 := normFromZero_sub_le D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := normFromZero_add_le D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [normFromZero_smul, hn2] at s2
          have hHalfPowLeSucc : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have cartanForm_map_one : (2⁻¹ : ℝ) ^ j * norm2 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have hHalfPowMulENonneg : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 hENonneg
          nlinarith
      · have b := hVEstimate y hy hCase5
        have c := hOutsideXEstimate y hy hCase5
        have s2 := normFromZero_add_le D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [normFromZero_smul, hn2] at s2
        have cartanForm_map_one : (2⁻¹ : ℝ) ^ j * norm2 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, hWitness, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, hWitness, ?_⟩
  unfold normBoundedBy everyAtom
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (half_pow_two_mul_le_exp_neg κ)
end PureShimura2.ModularFunctionBounds
