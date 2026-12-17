/- Reading edition
Develops the upper and lower threshold operators driving the iteration, proving
monotonicity, vanishing beyond a stage, measurability, real-valued transfer identities,
and that the iterates form decreasing profiles.
-/

module
public import P.AuxiliaryBounds.I.IntegerShearBranchingData
public import P.ZeroEstimates.T.ThresholdIterateBasicProperties
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates

namespace ThresholdIteration

theorem succ_le_clampedPred {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ shiftedProfile2 γ om i := by
  unfold shiftedProfile2
  split_ifs with h
  · subst h
    have h1 := hom (Nat.zero_le 1)
    have h2 := le_max_right γ 0
    linarith
  · exact hom (by omega)

theorem lowerThreshold_le_upperThreshold {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : lowerThreshold2 e om i ≤ upperThreshold2 γ e om i := by
  have h := succ_le_clampedPred (γ := γ) hom i
  unfold lowerThreshold2 upperThreshold2
  exact max_le_max (by linarith) le_rfl

theorem upperThreshold_succ_le2 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : upperThreshold2 γ e om (i + 1) ≤ upperThreshold2 γ e om i := by
  have h1 : shiftedProfile2 γ om (i + 1) = om i := by simp [shiftedProfile2]
  have h := succ_le_clampedPred (γ := γ) hom i
  unfold upperThreshold2
  rw [h1]
  exact max_le_max (by linarith) le_rfl

theorem lowerThreshold_succ_le2 {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : lowerThreshold2 e om (i + 1) ≤ lowerThreshold2 e om i := by
  have h := hom (show i ≤ i + 2 by omega)
  unfold lowerThreshold2
  exact max_le_max (by linarith) le_rfl

theorem upperThreshold_eq_zero2 {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : upperThreshold2 γ e om i = 0 := by
  have h1 : shiftedProfile2 γ om i = 0 := by
    have hINeZero : i ≠ 0 := by omega
    simp only [shiftedProfile2, hINeZero, ↓reduceIte]
    exact hz _ (by omega)
  unfold upperThreshold2
  rw [h1, hz i (by omega)]
  exact max_eq_right (by linarith)

theorem lowerThreshold_eq_zero2 {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : lowerThreshold2 e om i = 0 := by
  unfold lowerThreshold2
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem profile_le_add_one {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (hCNonneg : 0 ≤ C) (i : ℕ) :
    upperThreshold2 γ e om i ≤ C + 1 := by
  have hp : shiftedProfile2 γ om i ≤ C + 1 := by
    unfold shiftedProfile2
    split_ifs
    · have h1 := hC 0
      have h2 : max γ 0 ≤ 1 := max_le hγ zero_le_one
      linarith
    · have h1 := hC (i - 1)
      linarith
  have h3 := hC i
  unfold upperThreshold2
  exact max_le (by linarith) (by linarith)

theorem baseProfile_le_add_one {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (hCNonneg : 0 ≤ C) (i : ℕ) :
    lowerThreshold2 e om i ≤ C + 1 := by
  have h1 := hC i
  have h2 := hC (i + 1)
  unfold lowerThreshold2
  exact max_le (by linarith) (by linarith)

theorem iterate_succ_eq (γ e : ℝ) (N : ℕ) : thresholdIterate γ e (N + 1) = doubleLowerThreshold γ e (thresholdIterate γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem iterate_succ_eq_zero {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → thresholdIterate γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : thresholdIterate γ e (r + 1) i = 0 := by
  rw [iterate_succ_eq]
  unfold doubleLowerThreshold
  rw [upperThreshold_eq_zero2 he hz hi, lowerThreshold_eq_zero2 he hz (by omega)]
  norm_num

end ThresholdIteration

theorem coe_iterate_apply (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((thresholdProfile γ e N i μ : ℝ≥0) : ℝ) = ThresholdIteration.thresholdIterate (γ μ) e N i :=
  Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)

theorem coe_iterate_eq (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) (μ : ℝ) :
    (fun j => ((thresholdProfile γ e N j μ : ℝ≥0) : ℝ)) = ThresholdIteration.thresholdIterate (γ μ) e N := by
  funext j
  exact coe_iterate_apply γ e N j μ

theorem upperThreshold_iterate_eq (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    upperThreshold2 γ e (thresholdProfile γ e N) = fun i μ => (ThresholdIteration.upperThreshold2 (γ μ) e (ThresholdIteration.thresholdIterate (γ μ) e N) i).toNNReal := by
  funext i μ
  show (ThresholdIteration.upperThreshold2 (γ μ) e (fun j => ((thresholdProfile γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [coe_iterate_eq]

theorem lowerThreshold_iterate_eq (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    lowerThreshold2 e (thresholdProfile γ e N) = fun i μ => (ThresholdIteration.lowerThreshold2 e (ThresholdIteration.thresholdIterate (γ μ) e N) i).toNNReal := by
  funext i μ
  show (ThresholdIteration.lowerThreshold2 e (fun j => ((thresholdProfile γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [coe_iterate_eq]

theorem coe_upperThreshold_iterate (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((upperThreshold2 γ e (thresholdProfile γ e N) i μ : ℝ≥0) : ℝ) = ThresholdIteration.upperThreshold2 (γ μ) e (ThresholdIteration.thresholdIterate (γ μ) e N) i := by
  rw [upperThreshold_iterate_eq]
  exact Real.coe_toNNReal _ (by unfold ThresholdIteration.upperThreshold2; exact le_max_right _ _)

theorem coe_lowerThreshold_iterate (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((lowerThreshold2 e (thresholdProfile γ e N) i μ : ℝ≥0) : ℝ) = ThresholdIteration.lowerThreshold2 e (ThresholdIteration.thresholdIterate (γ μ) e N) i := by
  rw [lowerThreshold_iterate_eq]
  exact Real.coe_toNNReal _ (by unfold ThresholdIteration.lowerThreshold2; exact le_max_right _ _)

theorem threshold_midpoint_eq_iterate_succ (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (upperThreshold2 γ e (thresholdProfile γ e N) i μ + lowerThreshold2 e (thresholdProfile γ e N) i μ) / 2) = thresholdProfile γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, coe_upperThreshold_iterate, coe_lowerThreshold_iterate, coe_iterate_apply, ThresholdIteration.iterate_succ_eq]
  simp [ThresholdIteration.doubleLowerThreshold]

theorem gain_iterate_zero (γ : ℝ → ℝ) (e : ℝ) : thresholdProfile γ e 0 = 0 := by
  funext i μ
  show (0 : ℝ).toNNReal = 0
  simp

theorem lower_le_upper_iterate {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    lowerThreshold2 e (thresholdProfile γ e N) ≤ upperThreshold2 γ e (thresholdProfile γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, coe_upperThreshold_iterate, coe_lowerThreshold_iterate]
  exact ThresholdIteration.lowerThreshold_le_upperThreshold (ThresholdIteration.iterate_antitone he N) i

theorem isDecreasingProfile_toNNReal {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    IsDecreasingProfile n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem measurable_upperThreshold2 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => ThresholdIteration.upperThreshold2 (γ μ) e (ThresholdIteration.thresholdIterate (γ μ) e N) i := by
  have hr := fun j => ThresholdIteration.measurable_iterate hγ e N j
  by_cases h : i = 0
  · subst h
    simp only [ThresholdIteration.upperThreshold2, ThresholdIteration.shiftedProfile2, ↓reduceIte]
    exact ((((hr 0).add (hγ.max measurable_const)).add (hr 0)).div_const 2 |>.sub_const e).max measurable_const
  · simp only [ThresholdIteration.upperThreshold2, ThresholdIteration.shiftedProfile2, h, ↓reduceIte]
    exact ((((hr (i - 1)).add (hr i)).div_const 2).sub_const e).max measurable_const

theorem measurable_lowerThreshold2 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => ThresholdIteration.lowerThreshold2 e (ThresholdIteration.thresholdIterate (γ μ) e N) i := by
  have hr := fun j => ThresholdIteration.measurable_iterate hγ e N j
  simp only [ThresholdIteration.lowerThreshold2]
  exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const

theorem iterate_eq_zero_pointwise {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → ThresholdIteration.thresholdIterate (γ μ) e r j = 0 := by
  intro j hj
  rw [← coe_iterate_apply, hz j hj μ, NNReal.coe_zero]

theorem isDecreasingProfile_upperThreshold {γ : ℝ → ℝ} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0) : IsDecreasingProfile n (upperThreshold2 γ e (thresholdProfile γ e r)) := by
  rw [upperThreshold_iterate_eq]
  exact isDecreasingProfile_toNNReal (C := r / 4 + 1) (fun i => measurable_upperThreshold2 hGammaMeasurable2 e r i)
    (fun i μ => ThresholdIteration.profile_le_add_one (fun j => ThresholdIteration.iterateBound_le_quarter (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => ThresholdIteration.upperThreshold_succ_le2 (ThresholdIteration.iterate_antitone he r) i)
    (fun μ i hi => ThresholdIteration.upperThreshold_eq_zero2 he (iterate_eq_zero_pointwise hz μ) (by omega))

theorem isDecreasingProfile_lowerThreshold {γ : ℝ → ℝ} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0) : IsDecreasingProfile n (lowerThreshold2 e (thresholdProfile γ e r)) := by
  rw [lowerThreshold_iterate_eq]
  exact isDecreasingProfile_toNNReal (C := r / 4 + 1) (fun i => measurable_lowerThreshold2 hGammaMeasurable2 e r i)
    (fun i μ => ThresholdIteration.baseProfile_le_add_one (fun j => ThresholdIteration.iterateBound_le_quarter (hγ μ) he r j) he (by positivity) i)
    (fun μ i => ThresholdIteration.lowerThreshold_succ_le2 (ThresholdIteration.iterate_antitone he r) i)
    (fun μ i hi => ThresholdIteration.lowerThreshold_eq_zero2 he (iterate_eq_zero_pointwise hz μ) (by omega))

theorem iterate_admissible_of_measurable {γ : ℝ → ℝ} (hGammaMeasurable2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → ThresholdIteration.thresholdIterate (γ μ) e N j = 0) : IsDecreasingProfile n (thresholdProfile γ e N) :=
  isDecreasingProfile_toNNReal (C := N / 4) (fun i => ThresholdIteration.measurable_iterate hGammaMeasurable2 e N i)
    (fun i μ => ThresholdIteration.iterateBound_le_quarter (hγ μ) he N i)
    (fun μ i => ThresholdIteration.iterate_antitone he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem iterate_succ_vanishes {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, thresholdProfile γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → ThresholdIteration.thresholdIterate (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact ThresholdIteration.iterate_succ_eq_zero he (iterate_eq_zero_pointwise (hz r (by omega)) μ) hj

end ZeroEstimates
