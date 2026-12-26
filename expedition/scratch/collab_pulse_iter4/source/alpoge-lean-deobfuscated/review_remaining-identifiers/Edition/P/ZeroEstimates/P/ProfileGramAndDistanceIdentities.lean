/- Reading edition
Defines scaled and truncated weight profiles and relates their logarithmic inner products,
block Gram expressions, masses, and squared distances through integral identities.
-/

module
public import P.ZeroEstimates.M.MeasurableStageSequenceBounds
public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.ZeroEstimates.B.BranchConfigurationsAndEnergyInputs
public import P.ZeroEstimates.B.BoundedMeasurableLogIntegration
public import P.ZeroEstimates.B.BoundedProfilesAndLogIntegralFormulas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Truncation3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels WeightParameters Cone WindowProfileIntegrals

def scaledShiftedProfile (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

def blockMinGram_split_bound (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

def truncatedProfile (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

def scaleProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then upperStageProfile t lam e om n i μ else 0

def rho2 (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

def identityProfile : ℝ → ℝ≥0 := fun μ => μ.toNNReal

def boundedXProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ZeroEstimates.upperThreshold2 (signedRampDifference t lam) e om

def sideLengthProfile (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := ZeroEstimates.lowerThreshold2 e om

def tauProfile (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - qStep t lam e om n i μ

def lamScaledTauSum (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (tauProfile t lam e om n i μ + boundedXProfile t lam e om i μ - sideLengthProfile e om i μ)

def shiftedProfile (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  blockMinGram p n (fun i μ => a i μ + c i μ) (qStep t lam e om n) +
    ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (c i)) (ZeroEstimates.cut2 p (tauProfile t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
private lemma identity_cut_bounded_growth (hw : StandardWindowConventions) : IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p identityProfile μ : ℝ)) := bounded_measurable_cut_id hw

omit [Fact p.Prime] in
private lemma rho_cut_bounded_growth (t : ℝ) : IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (rho2 t) μ : ℝ)) := (isBoundedMeasurable2.rho2 t).bounded_of_isBounded

private lemma coe_rho_of_pos (h : ProfileHypotheses t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) : (rho2 t μ : ℝ) = min μ t :=
  Real.coe_toNNReal _ (le_min hμ.le h.t_pos.le)

private lemma coe_identity_of_pos {μ : ℝ} (hμ : 0 < μ) : (identityProfile μ : ℝ) = μ := Real.coe_toNNReal _ hμ.le

private lemma coe_scaledShifted_of_lt (h : ProfileHypotheses t lam e S k i₀ n om) {i : ℕ} (hi : i < n) (μ : ℝ) :
    (scaledShiftedProfile t om n i μ : ℝ) = t * (WeightParameters.realProfile om μ i + 1) := by
  simp only [scaledShiftedProfile, hi, ite_true, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ h.t_pos.le]
  rfl

private lemma coe_gaussianMassFactor (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (blockMinGram_split_bound t om i μ : ℝ) = t * WeightParameters.realProfile om μ i := by
  simp only [blockMinGram_split_bound, NNReal.coe_mul, Real.coe_toNNReal _ h.t_pos.le]
  rfl

private lemma coe_perturbedUnits_of_lt {i : ℕ} (hi : i < n) (μ : ℝ) :
    (truncatedProfile om n i μ : ℝ) = WeightParameters.realProfile om μ i + 1 := by
  simp only [truncatedProfile, hi, ite_true, NNReal.coe_add, NNReal.coe_one]
  rfl

private lemma coe_heightThreshold_of_lt (h : ProfileHypotheses t lam e S k i₀ n om) {i : ℕ} (hi : i < n) {μ : ℝ} (hμ : 0 < μ) :
    (scaleProfile t lam e om n i μ : ℝ) =
      ExceptionRate.a' e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) n i := by
  simp only [scaleProfile, hi, ite_true]
  exact (WeightParameters.int_step_coe_eqs h hμ i).2.2.2 hi.le

private lemma coe_boundedXProfile (i : ℕ) (μ : ℝ) :
    (boundedXProfile t lam e om i μ : ℝ) = ExceptionRate.scaledThreshold e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i :=
  (WeightParameters.aux_profiles_coe_eq t lam e om i μ).1

private lemma coe_sideLengthProfile (i : ℕ) (μ : ℝ) : (sideLengthProfile e om i μ : ℝ) = ExceptionRate.sideLength3 e (WeightParameters.realProfile om μ) i :=
  (WeightParameters.aux_profiles_coe_eq 1 1 e om i μ).2

private lemma sideLength_le_boundedX (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    sideLengthProfile e om i μ ≤ boundedXProfile t lam e om i μ := by
  rw [← NNReal.coe_le_coe, coe_boundedXProfile, coe_sideLengthProfile]
  exact (ExceptionRate.average_interlacing (WeightParameters.profile_hypothesis_holds h hμ) i).1

private lemma coe_boundedX_sub_sideLength (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((boundedXProfile t lam e om i μ - sideLengthProfile e om i μ : ℝ≥0) : ℝ) =
      ExceptionRate.scaledThreshold e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i - ExceptionRate.sideLength3 e (WeightParameters.realProfile om μ) i := by
  rw [NNReal.coe_sub (sideLength_le_boundedX h i hμ), coe_boundedXProfile, coe_sideLengthProfile]

private lemma coe_tauProfile (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (tauProfile t lam e om n i μ : ℝ) = ExceptionRate.tau2 e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i := by
  obtain ⟨hp, hq, -⟩ := WeightParameters.int_step_coe_eqs h hμ i
  have hle := (ExceptionRate.cumulative_bounds_and_interlacing (WeightParameters.profile_hypothesis_holds h hμ) i).2.1
  unfold tauProfile
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, hp, hq]; exact hle), hp, hq]
  unfold ExceptionRate.p
  ring

private lemma coe_lamScaledTauSum (h : ProfileHypotheses t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (lamScaledTauSum t lam e om n i μ : ℝ) = lam * (ExceptionRate.tau2 e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i +
      ExceptionRate.scaledThreshold e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i - ExceptionRate.sideLength3 e (WeightParameters.realProfile om μ) i) := by
  unfold lamScaledTauSum
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (lam_pos2 h).le,
    NNReal.coe_sub ((sideLength_le_boundedX h i hμ).trans le_add_self), NNReal.coe_add, coe_tauProfile h i hμ, coe_boundedXProfile, coe_sideLengthProfile]

theorem profiles_isDecreasing (h : ProfileHypotheses t lam e S k i₀ n om) :
    IsDecreasingProfile n (scaledShiftedProfile t om n) ∧ IsDecreasingProfile n (blockMinGram_split_bound t om) ∧ IsDecreasingProfile n (truncatedProfile om n) ∧ IsDecreasingProfile n (scaleProfile t lam e om n) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := h.toBoundedStep
  have hAux := start_index_le_depth h
  obtain ⟨-, -, -, ⟨hMainCond, ⟨hBCond, hBA⟩, hAa, -⟩⟩ := WeightParameters.second_profiles_decreasing h
  refine ⟨⟨fun m => ?_, ⟨t.toNNReal * (B + 1), fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨t.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨B + 1, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨hBCond, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩⟩
  · have := hm m; unfold scaledShiftedProfile; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [scaledShiftedProfile]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [scaledShiftedProfile]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [scaledShiftedProfile, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hm m; unfold blockMinGram_split_bound; fun_prop
  · have := hB m μ; dsimp only [blockMinGram_split_bound]; gcongr
  · have := ha m μ; dsimp only [blockMinGram_split_bound]; gcongr
  · funext μ; simp [blockMinGram_split_bound, hz m (hAux.trans hnm)]
  · have := hm m; unfold truncatedProfile; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [truncatedProfile]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [truncatedProfile]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [truncatedProfile, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hMainCond m; unfold scaleProfile; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [scaleProfile]; split_ifs <;> first | exact bot_le | exact hBA m μ
  · simp only [scaleProfile]; split_ifs <;> first | omega | exact bot_le | exact hAa m μ
  · funext μ; simp only [scaleProfile, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem model_integral_pos (hw : StandardWindowConventions) (h : ProfileHypotheses t lam e S k i₀ n om) :
    (k : ℝ) * (blockMinGram p n (fun i μ => scaledShiftedProfile t om n i μ + blockMinGram_split_bound t om i μ) (sideLengthProfile e om) +
        ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (fun μ => blockMinGram_split_bound t om i μ + rho2 t μ))
          (ZeroEstimates.cut2 p (fun μ => boundedXProfile t lam e om i μ - sideLengthProfile e om i μ))) -
      ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (fun μ => boundedXProfile t lam e om i μ - sideLengthProfile e om i μ)) (ZeroEstimates.cut2 p identityProfile) -
      lam * ExceptionRate.exceptionRateNNReal e * (mass2 p n (boundedXProfile t lam e om) + mass2 p n (sideLengthProfile e om)) =
    lam * (blockMinGram p n (boundedXProfile t lam e om) (boundedXProfile t lam e om) + blockMinGram p n (sideLengthProfile e om) (sideLengthProfile e om)) := by
  obtain ⟨hA, hC, -, -⟩ := profiles_isDecreasing h
  obtain ⟨hbx, hby⟩ : IsDecreasingProfile n (boundedXProfile t lam e om) ∧ IsDecreasingProfile n (sideLengthProfile e om) := WeightParameters.aux_profiles_decreasing h
  have hStepBx := fun i => (isBoundedMeasurable2.toBoundedStep hbx i).bounded_of_isBounded (p := p)
  have hStepBy := fun i => (isBoundedMeasurable2.toBoundedStep hby i).bounded_of_isBounded (p := p)
  have hGrowthAC := fun i => ((isBoundedMeasurable2.toBoundedStep hA i).add (isBoundedMeasurable2.toBoundedStep hC i)).bounded_of_isBounded (p := p)
  have hSumProp : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (fun μ => blockMinGram_split_bound t om i μ + rho2 t μ) μ : ℝ)) :=
    fun i => ((isBoundedMeasurable2.toBoundedStep hC i).add (isBoundedMeasurable2.rho2 t)).bounded_of_isBounded
  have hStepBxBy := fun i => ((isBoundedMeasurable2.toBoundedStep hbx i).sub2 (isBoundedMeasurable2.toBoundedStep hby i)).bounded_of_isBounded (p := p)
  unfold blockMinGram
  rw [sum_log_inner_eq_integral hGrowthAC hStepBy, sum_log_inner_eq_integral hSumProp hStepBxBy, sum_log_inner_eq_integral hStepBxBy (fun _ => identity_cut_bounded_growth hw), lattice_unitDim_eq hStepBx, lattice_unitDim_eq hStepBy,
    sum_log_inner_eq_integral hStepBx hStepBx, sum_log_inner_eq_integral hStepBy hStepBy, integral_sub_logMeasure (bounded_measurable_sum_cut_products hGrowthAC hStepBy) (bounded_measurable_sum_cut_products hSumProp hStepBxBy), isDecreasingProfile_smul2 p (k : ℝ),
    integral_sub_logMeasure (bounded_measurable_sum_cut_weights hStepBx) (bounded_measurable_sum_cut_weights hStepBy), isDecreasingProfile_smul2 p (lam * ExceptionRate.exceptionRateNNReal e),
    blockPairingValue (((bounded_measurable_sum_cut_products hGrowthAC hStepBy).add (bounded_measurable_sum_cut_products hSumProp hStepBxBy)).const_mul2 _) (bounded_measurable_sum_cut_products hStepBxBy (fun _ => identity_cut_bounded_growth hw)),
    blockPairingValue ((((bounded_measurable_sum_cut_products hGrowthAC hStepBy).add (bounded_measurable_sum_cut_products hSumProp hStepBxBy)).const_mul2 _).sub2 (bounded_measurable_sum_cut_products hStepBxBy (fun _ => identity_cut_bounded_growth hw)))
      (((bounded_measurable_sum_cut_weights hStepBx).add (bounded_measurable_sum_cut_weights hStepBy)).const_mul2 _),
    integral_sub_logMeasure (bounded_measurable_sum_cut_products hStepBx hStepBx) (bounded_measurable_sum_cut_products hStepBy hStepBy), isDecreasingProfile_smul2 p lam]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
  · have h0 := window_pos hw hμ
    have hs := ExceptionRate.weighted_average_sum_eq_sum_squares (WeightParameters.profile_hypothesis_holds h h0)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hs
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero lam, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [NNReal.coe_add]
    rw [coe_boundedX_sub_sideLength h i h0, coe_scaledShifted_of_lt h hi', coe_gaussianMassFactor h, coe_rho_of_pos h h0, coe_identity_of_pos h0, coe_boundedXProfile, coe_sideLengthProfile]
    have hAuxH := t_mul_normalized_cap_eq_min h h0
    have hph := lam_mul_normalized_weight_eq_self h h0
    have hl := h.logBalancedWordCount_eq_sum
    generalize ExceptionRate.scaledThreshold e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i = X
    generalize ExceptionRate.sideLength3 e (WeightParameters.realProfile om μ) i = Y
    generalize WeightParameters.complementWeight t μ = A at hAuxH ⊢
    generalize WeightParameters.lamShift lam μ = F at hph ⊢
    generalize WeightParameters.realProfile om μ i = W
    generalize min μ t = m at hAuxH ⊢
    linear_combination (-((2 * W + 1) * Y + W * (X - Y) + A * (X - Y))) * hl - ((k : ℝ) * (X - Y)) * hAuxH +
      (X - Y) * hph
  · simp [ZeroEstimates.cut2, hμ]

theorem upperRay (hw : StandardWindowConventions) (h : ProfileHypotheses t lam e S k i₀ n om) :
    shiftedProfile p t lam e om n (scaleProfile t lam e om n) (lowerStageProfile t lam e om n) - shiftedProfile p t lam e om n (truncatedProfile om n) om =
      blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n) ∧
    blockMinGram p n (pS t lam e om n) (pS t lam e om n) = logDistanceSq p n (lowerStageProfile t lam e om n) om ∧
    blockMinGram p n (qStep t lam e om n) (qStep t lam e om n) = logDistanceSq p n (scaleProfile t lam e om n) (truncatedProfile om n) := by
  obtain ⟨hp, hq, -, -⟩ := WeightParameters.first_profiles_decreasing h
  obtain ⟨-, -, hc, -⟩ := WeightParameters.second_profiles_decreasing h
  obtain ⟨-, -, hO, hA⟩ := profiles_isDecreasing h
  have hT : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (tauProfile t lam e om n i) μ : ℝ)) := fun i =>
    (isBoundedMeasurable2.sub2 (isBoundedMeasurable2.toBoundedStep hp i) (isBoundedMeasurable2.toBoundedStep hq i)).bounded_of_isBounded
  have modifiedWeights := fun i => (isBoundedMeasurable2.toBoundedStep hp i).bounded_of_isBounded (p := p)
  have bQ := fun i => (isBoundedMeasurable2.toBoundedStep hq i).bounded_of_isBounded (p := p)
  have hStepC := fun i => (isBoundedMeasurable2.toBoundedStep hc i).bounded_of_isBounded (p := p)
  have hStepH := fun i => (isBoundedMeasurable2.toBoundedStep h.toBoundedStep i).bounded_of_isBounded (p := p)
  have hStepA := fun i => (isBoundedMeasurable2.toBoundedStep hA i).bounded_of_isBounded (p := p)
  have hStepO := fun i => (isBoundedMeasurable2.toBoundedStep hO i).bounded_of_isBounded (p := p)
  have hGrowthAC := fun i => ((isBoundedMeasurable2.toBoundedStep hA i).add (isBoundedMeasurable2.toBoundedStep hc i)).bounded_of_isBounded (p := p)
  have hStepOAddH := fun i => ((isBoundedMeasurable2.toBoundedStep hO i).add (isBoundedMeasurable2.toBoundedStep h.toBoundedStep i)).bounded_of_isBounded (p := p)
  refine ⟨?_, ?_, ?_⟩
  · unfold shiftedProfile blockMinGram
    rw [sum_log_inner_eq_integral hGrowthAC bQ, sum_log_inner_eq_integral hStepC hT, sum_log_inner_eq_integral hStepOAddH bQ, sum_log_inner_eq_integral hStepH hT, sum_log_inner_eq_integral modifiedWeights modifiedWeights, sum_log_inner_eq_integral bQ bQ,
      integral_sub_logMeasure (bounded_measurable_sum_cut_products hGrowthAC bQ) (bounded_measurable_sum_cut_products hStepC hT), integral_sub_logMeasure (bounded_measurable_sum_cut_products hStepOAddH bQ) (bounded_measurable_sum_cut_products hStepH hT), integral_sub_logMeasure (bounded_measurable_sum_cut_products modifiedWeights modifiedWeights) (bounded_measurable_sum_cut_products bQ bQ),
      blockPairingValue ((bounded_measurable_sum_cut_products hGrowthAC bQ).add (bounded_measurable_sum_cut_products hStepC hT)) ((bounded_measurable_sum_cut_products hStepOAddH bQ).add (bounded_measurable_sum_cut_products hStepH hT))]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
    · have h0 := window_pos hw hμ
      obtain ⟨hp', hq', hx, -⟩ := WeightParameters.int_step_coe_eqs h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_add]
      rw [coe_heightThreshold_of_lt h hi' h0, hc', hq', hp', coe_tauProfile h i h0, coe_perturbedUnits_of_lt hi']
      unfold ExceptionRate.a' ExceptionRate.c' ExceptionRate.p; rw [show WeightParameters.realProfile om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [ZeroEstimates.cut2, hμ]
  · unfold blockMinGram
    rw [sum_log_inner_eq_integral modifiedWeights modifiedWeights, profile_dist_sq_eq_integral hStepC hStepH]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
    · have h0 := window_pos hw hμ
      obtain ⟨hp', -, hx, -⟩ := WeightParameters.int_step_coe_eqs h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      rw [hc', hp']
      unfold ExceptionRate.c'; rw [show WeightParameters.realProfile om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [ZeroEstimates.cut2, hμ]
  · unfold blockMinGram
    rw [sum_log_inner_eq_integral bQ bQ, profile_dist_sq_eq_integral hStepA hStepO]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
    · have h0 := window_pos hw hμ
      obtain ⟨-, hq', -, -⟩ := WeightParameters.int_step_coe_eqs h h0 i
      simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
      rw [coe_heightThreshold_of_lt h hi' h0, hq', coe_perturbedUnits_of_lt hi']
      unfold ExceptionRate.a'; ring
    · simp [ZeroEstimates.cut2, hμ]

theorem logInner_rho_tau_eq_identity (hw : StandardWindowConventions) (h : ProfileHypotheses t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (rho2 t)) (ZeroEstimates.cut2 p (tauProfile t lam e om n i)) =
      ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (tauProfile t lam e om n i)) (ZeroEstimates.cut2 p identityProfile) := by
  obtain ⟨hp, hq, -, -⟩ := WeightParameters.first_profiles_decreasing h
  have hT : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (tauProfile t lam e om n i) μ : ℝ)) := fun i =>
    (isBoundedMeasurable2.sub2 (isBoundedMeasurable2.toBoundedStep hp i) (isBoundedMeasurable2.toBoundedStep hq i)).bounded_of_isBounded
  rw [sum_log_inner_eq_integral (fun _ => rho_cut_bounded_growth t) hT, sum_log_inner_eq_integral hT (fun _ => identity_cut_bounded_growth hw)]
  refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
  · have h0 := window_pos hw hμ
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
    rw [coe_rho_of_pos h h0, coe_identity_of_pos h0, mul_comm]
    rcases (NNReal.coe_nonneg (tauProfile t lam e om n i μ)).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have h2 := ExceptionRate.parameter_upper_bound (WeightParameters.profile_hypothesis_holds h h0) i
      rw [coe_tauProfile h i h0] at h1
      have h3 := t_mul_normalized_cap_eq_min h h0
      have ht := h.t_pos
      have h4 : min μ t < t := by rw [← h3]; nlinarith
      rw [min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl t)).le]
  · simp [ZeroEstimates.cut2, hμ]

theorem scaled_model_integral_eq (hw : StandardWindowConventions) (h : ProfileHypotheses t lam e S k i₀ n om) :
    (k : ℝ) * t * (blockMinGram p n (fun i μ => rStep t lam e om n i μ + sStep t lam e om n i μ) (qStep t lam e om n) +
        ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (rStep t lam e om n i)) (ZeroEstimates.cut2 p (tauProfile t lam e om n i))) -
      ∑ i ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (tauProfile t lam e om n i)) (ZeroEstimates.cut2 p identityProfile) =
    lam * (blockMinGram p n (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) (pS t lam e om n) +
      blockMinGram p n (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) (qStep t lam e om n)) := by
  obtain ⟨hp, hq, hx, hy⟩ := WeightParameters.first_profiles_decreasing h
  obtain ⟨hbx, hby⟩ : IsDecreasingProfile n (boundedXProfile t lam e om) ∧ IsDecreasingProfile n (sideLengthProfile e om) := WeightParameters.aux_profiles_decreasing h
  have hT : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (tauProfile t lam e om n i) μ : ℝ)) := fun i =>
    (isBoundedMeasurable2.sub2 (isBoundedMeasurable2.toBoundedStep hp i) (isBoundedMeasurable2.toBoundedStep hq i)).bounded_of_isBounded
  have modifiedWeights := fun i => (isBoundedMeasurable2.toBoundedStep hp i).bounded_of_isBounded (p := p)
  have bQ := fun i => (isBoundedMeasurable2.toBoundedStep hq i).bounded_of_isBounded (p := p)
  have scaledThreshold := fun i => (isBoundedMeasurable2.toBoundedStep hx i).bounded_of_isBounded (p := p)
  have hStepXAddY := fun i => ((isBoundedMeasurable2.toBoundedStep hx i).add (isBoundedMeasurable2.toBoundedStep hy i)).bounded_of_isBounded (p := p)
  have hGrowthPB := fun i => ((isBoundedMeasurable2.toBoundedStep hp i).add (isBoundedMeasurable2.toBoundedStep hbx i)).bounded_of_isBounded (p := p)
  have hGrowthQB := fun i => ((isBoundedMeasurable2.toBoundedStep hq i).add (isBoundedMeasurable2.toBoundedStep hby i)).bounded_of_isBounded (p := p)
  unfold blockMinGram
  rw [sum_log_inner_eq_integral hStepXAddY bQ, sum_log_inner_eq_integral scaledThreshold hT, sum_log_inner_eq_integral hT (fun _ => identity_cut_bounded_growth hw), sum_log_inner_eq_integral hGrowthPB modifiedWeights, sum_log_inner_eq_integral hGrowthQB bQ,
    integral_sub_logMeasure (bounded_measurable_sum_cut_products hStepXAddY bQ) (bounded_measurable_sum_cut_products scaledThreshold hT), integral_sub_logMeasure (bounded_measurable_sum_cut_products hGrowthPB modifiedWeights) (bounded_measurable_sum_cut_products hGrowthQB bQ), isDecreasingProfile_smul2 p ((k : ℝ) * t), isDecreasingProfile_smul2 p lam,
    blockPairingValue (((bounded_measurable_sum_cut_products hStepXAddY bQ).add (bounded_measurable_sum_cut_products scaledThreshold hT)).const_mul2 _) (bounded_measurable_sum_cut_products hT (fun _ => identity_cut_bounded_growth hw))]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
  · have h0 := window_pos hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := WeightParameters.int_step_coe_eqs h h0 i
    obtain ⟨hxMem, hYMem13, -, -, -⟩ := hxy hi'
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_add]
    have hτ := NNReal.coe_nonneg (tauProfile t lam e om n i μ)
    rw [hxMem, hYMem13, hq', hp', coe_tauProfile h i h0, coe_identity_of_pos h0, coe_boundedXProfile, coe_sideLengthProfile]
    rw [coe_tauProfile h i h0] at hτ
    have hk : ExceptionRate.tau2 e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i *
        ExceptionRate.cappedThreshold e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i =
        ExceptionRate.tau2 e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i * WeightParameters.lamShift lam μ := by
      rcases hτ.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, zero_mul]
      · rw [(ExceptionRate.kappa_eq_and_d_le_of_tau_pos (WeightParameters.profile_hypothesis_holds h h0) i hi' h1).1]
    have hph := lam_mul_normalized_weight_eq_self h h0
    have hl := h.logBalancedWordCount_eq_sum
    unfold ExceptionRate.upperExcess ExceptionRate.lowerExcess ExceptionRate.p
    generalize ExceptionRate.tau2 e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i = T at hk ⊢
    generalize ExceptionRate.cappedThreshold e (WeightParameters.complementWeight t μ) (WeightParameters.lamShift lam μ) (WeightParameters.realProfile om μ) i = K at hk ⊢
    generalize WeightParameters.lamShift lam μ = F at hk hph ⊢
    generalize ExceptionRate.q e (WeightParameters.complementWeight t μ) F (WeightParameters.realProfile om μ) n i = Q
    generalize ExceptionRate.scaledThreshold e (WeightParameters.complementWeight t μ) F (WeightParameters.realProfile om μ) i = X
    generalize ExceptionRate.sideLength3 e (WeightParameters.realProfile om μ) i = Y
    linear_combination ((k : ℝ) * t) * hk - (T * F + ((Q + T + X) * (Q + T) + (Q + Y) * Q)) * hl + T * hph
  · simp [ZeroEstimates.cut2, hμ]

theorem mul_integral_logMeasure (hw : StandardWindowConventions) (h : ProfileHypotheses t lam e S k i₀ n om) :
    blockMinGram p n (fun i μ => lam.toNNReal * (rStep t lam e om n i μ + sStep t lam e om n i μ))
        (fun i μ => lam.toNNReal * (rStep t lam e om n i μ + sStep t lam e om n i μ)) / 2 +
      blockMinGram p n (lamScaledTauSum t lam e om n) (lamScaledTauSum t lam e om n) / 2 =
    lam ^ 2 * (blockMinGram p n (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + boundedXProfile t lam e om i μ) +
      blockMinGram p n (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ) (fun i μ => qStep t lam e om n i μ + sideLengthProfile e om i μ)) := by
  obtain ⟨hp, hq, hx, hy⟩ := WeightParameters.first_profiles_decreasing h
  obtain ⟨hbx, hby⟩ : IsDecreasingProfile n (boundedXProfile t lam e om) ∧ IsDecreasingProfile n (sideLengthProfile e om) := WeightParameters.aux_profiles_decreasing h
  have bG : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p (lamScaledTauSum t lam e om n i) μ : ℝ)) := fun i =>
    (((isBoundedMeasurable2.sub2 (isBoundedMeasurable2.toBoundedStep hp i) (isBoundedMeasurable2.toBoundedStep hq i)).add (isBoundedMeasurable2.toBoundedStep hbx i)).sub2 (isBoundedMeasurable2.toBoundedStep hby i)).const_mul2 _ |>.bounded_of_isBounded
  have bL : ∀ i, IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p
      (fun μ => lam.toNNReal * (rStep t lam e om n i μ + sStep t lam e om n i μ)) μ : ℝ)) :=
    fun i => (((isBoundedMeasurable2.toBoundedStep hx i).add (isBoundedMeasurable2.toBoundedStep hy i)).const_mul2 _).bounded_of_isBounded
  have hGrowthPB := fun i => ((isBoundedMeasurable2.toBoundedStep hp i).add (isBoundedMeasurable2.toBoundedStep hbx i)).bounded_of_isBounded (p := p)
  have hGrowthQB := fun i => ((isBoundedMeasurable2.toBoundedStep hq i).add (isBoundedMeasurable2.toBoundedStep hby i)).bounded_of_isBounded (p := p)
  unfold blockMinGram
  rw [sum_log_inner_eq_integral bL bL, sum_log_inner_eq_integral bG bG, sum_log_inner_eq_integral hGrowthPB hGrowthPB, sum_log_inner_eq_integral hGrowthQB hGrowthQB, div_eq_inv_mul, div_eq_inv_mul,
    isDecreasingProfile_smul2 p (2 : ℝ)⁻¹, isDecreasingProfile_smul2 p (2 : ℝ)⁻¹,
    integral_sub_logMeasure ((bounded_measurable_sum_cut_products bL bL).const_mul2 _) ((bounded_measurable_sum_cut_products bG bG).const_mul2 _), integral_sub_logMeasure (bounded_measurable_sum_cut_products hGrowthPB hGrowthPB) (bounded_measurable_sum_cut_products hGrowthQB hGrowthQB),
    isDecreasingProfile_smul2 p (lam ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p
  · have h0 := window_pos hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := WeightParameters.int_step_coe_eqs h h0 i
    obtain ⟨hxMem, hYMem13, -, -, -⟩ := hxy hi'
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, NNReal.coe_add, NNReal.coe_mul]
    rw [coe_lamScaledTauSum h i h0, hxMem, hYMem13, hq', hp', coe_boundedXProfile, coe_sideLengthProfile, Real.coe_toNNReal _ (lam_pos2 h).le]
    unfold ExceptionRate.upperExcess ExceptionRate.lowerExcess ExceptionRate.p; ring
  · simp [ZeroEstimates.cut2, hμ]

end ZeroEstimates.Truncation3
