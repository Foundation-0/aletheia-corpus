/- Reading edition
Proves measurability, unit bounds, antitonicity and eventual vanishing of bounded step
profiles, expresses the total indicator profile as a sum, and shows tilted weights and
slices are decreasing profiles.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.P.ProfileSlicingAndMass

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.SliceAssembly.ProfileRegularity
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

theorem measurable_toBoundedStep3 (P : WeightSystem) (h η : ℝ) (j : ℕ) : Measurable (WeightSystem.toBoundedStep P h η j) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

theorem indicatorStep_le_one2 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ ≤ 1 := by
  unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs <;> simp

theorem toBoundedStep_antitone (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η (j + 1) μ ≤ WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ := by
  unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs <;> first | omega | simp

theorem toBoundedStep_eq_zero_of_le (g : ℤ → ℕ) (h η : ℝ) {j : ℕ} (hj : ∀ t, g t ≤ j) (μ : ℝ) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ = 0 := by
  unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.2 (hj _))
  · rfl
  · rfl

theorem totalIndicatorProfile_eq_sum {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    totalIndicatorProfile (n := n) f h η t j μ = ∑ k' : Fin n, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f t k - k') h η j μ := by
  simp [totalIndicatorProfile, Finset.sum_apply]

theorem profile_of_height_apply {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    totalIndicatorProfile (n := n) f h η t j μ ≤ n := by
  rw [totalIndicatorProfile_eq_sum]
  calc ∑ k' : Fin n, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f t k - k') h η j μ
      ≤ ∑ idx10 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => indicatorStep_le_one2 _ _ _ _ _
    _ = n := by simp

theorem shiftedProfile_support_le {N n M k : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (β : Fin N × Fin n × Fin M) (hAdmissible22 : isAdmissibleProfile β₀ η k (f β.1)) (hβ₀ : β₀ ≤ 1 / 100) (j : ℕ) (μ : ℝ)
    (hNonzero : profile2 f h η β j μ ≠ 0) : 0 < μ ∧ μ ≤ 3 * h := by
  unfold profile2 WeightSystem.toBoundedStep WeightSystem.indicatorBelow at hNonzero
  split_ifs at hNonzero with hμ hj
  · refine ⟨hμ, ?_⟩
    have hft : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
      dsimp only at hj
      omega
    have h1 := (hAdmissible22.2 _ hft).2
    have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
      have := Int.le_ceil (Real.log (μ / h) / η)
      push_cast
      linarith
    have h3 : Real.log (μ / h) ≤ 1 / 100 := by
      rw [div_le_iff₀ hη] at h2
      linarith
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hμ hh)
    rw [inv_div] at h4
    have hHDivMuLower : 99 / 100 ≤ h / μ := by linarith
    rw [le_div_iff₀ hμ] at hHDivMuLower
    linarith
  · simp at hNonzero
  · simp at hNonzero

theorem rho_weight_to_nnreal_le (r : ℕ) (i : Fin (r + 1)) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (hMuLeThreeH : μ ≤ 3 * h) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hICastNonneg : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc1 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ 2 * μ / (3 * h) := by positivity
  unfold ZetaTheory.ProjectiveLineShells.rho2
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc0) (sub_nonneg.2 hICastNonneg),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hi)]

theorem tiltedWeights_decreasing {ω : PrimeWeights2} {n k N M r : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hW : ZeroEstimates.StandardWindowConventions)
    (hw : UnitIntervalModel ω n k f β₀ h η) (hk : 1 ≤ k) (hr : r = 50 * k) {P : Nat.Primes} (hP : P ∈ ω.S)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) :
    IsDecreasingProfile n (tiltedProfileWeights (n := k) f h η r h β i) ∧ ∀ m μ, (tiltedProfileWeights (n := k) f h η r h β i m μ : ℝ) ≤ 51 * k := by
  obtain ⟨hh, hη, -, hWidthCondition, hAdmissible22, hβ₀, -, -⟩ := hw
  have hb1 : ∀ j μ, profile2 f h η β j μ ≤ 1 := fun j μ => indicatorStep_le_one2 _ _ _ _ _
  have hbound : ∀ m μ, tiltedProfileWeights (n := k) f h η r h β i m μ ≤ ((51 * k : ℕ) : ℝ≥0) := by
    intro m μ
    unfold tiltedProfileWeights tiltedStageWeights
    have hc := profile_of_height_apply (n := k) f h η β.1 m μ
    have hcb : ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal * profile2 f h η β m μ ≤
        (r : ℝ≥0) := by
      by_cases hz : profile2 f h η β m μ = 0
      · simp [hz]
      · obtain ⟨hμ, hMuLeThreeH⟩ := shiftedProfile_support_le hh hη β (hAdmissible22 β.1) hβ₀ m μ hz
        calc _ ≤ (r : ℝ≥0) * 1 := mul_le_mul' (rho_weight_to_nnreal_le r i hh hμ hMuLeThreeH) (hb1 m μ)
          _ = r := mul_one _
    calc _ ≤ (k : ℝ≥0) + (r : ℝ≥0) := add_le_add hc hcb
      _ = ((51 * k : ℕ) : ℝ≥0) := by rw [hr]; push_cast; ring
  refine ⟨⟨fun m => ?_, ⟨_, hbound⟩, fun m μ => ?_, fun m hm => ?_⟩, fun m μ => ?_⟩
  · unfold tiltedProfileWeights tiltedStageWeights
    have hBetaValMeasurable : Measurable (totalIndicatorProfile (n := k) f h η β.1 m) := by
      have : totalIndicatorProfile (n := k) f h η β.1 m =
          fun μ => ∑ k' : Fin k, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun t => f β.1 t - k') h η m μ := by
        funext μ
        exact totalIndicatorProfile_eq_sum _ _ _ _ _ _
      rw [this]
      exact Finset.measurable_sum _ fun _ _ => measurable_toBoundedStep3 _ _ _ _
    have hWeightMeasurable : Measurable (profile2 f h η β m) := measurable_toBoundedStep3 _ _ _ _
    have hAffineToNNRealMeasurable : Measurable fun μ : ℝ =>
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ZetaTheory.ProjectiveLineShells.rho2 r i).toNNReal :=
      (measurable_const.add ((measurable_const.sub
        ((measurable_const.mul measurable_id).div_const _)).mul_const _)).real_toNNReal
    exact hBetaValMeasurable.add (hAffineToNNRealMeasurable.mul hWeightMeasurable)
  · unfold tiltedProfileWeights tiltedStageWeights
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (toBoundedStep_antitone _ _ _ _ _) (zero_le))
    rw [totalIndicatorProfile_eq_sum, totalIndicatorProfile_eq_sum]
    exact Finset.sum_le_sum fun _ _ => toBoundedStep_antitone _ _ _ _ _
  · funext μ
    unfold tiltedProfileWeights tiltedStageWeights
    have hz : ∀ c : ℕ, ∀ t, f β.1 t - c ≤ m := fun c t =>
      le_trans (Nat.sub_le _ _) (le_trans ((hAdmissible22 β.1).1 t) (le_trans hWidthCondition hm))
    have hWeightZero : profile2 f h η β m μ = 0 := toBoundedStep_eq_zero_of_le _ _ _ (hz _) _
    have hc0 : totalIndicatorProfile (n := k) f h η β.1 m μ = 0 := by
      rw [totalIndicatorProfile_eq_sum]
      exact Finset.sum_eq_zero fun c _ => toBoundedStep_eq_zero_of_le _ _ _ (hz c) _
    simp [hWeightZero, hc0]
  · have := hbound m μ
    have h' : (tiltedProfileWeights (n := k) f h η r h β i m μ : ℝ) ≤ ((51 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'

theorem slice_decreasing_and_le_one {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (D : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (α : ℕ) :
    IsDecreasingProfile n (slice D Θ a α) ∧ ∀ m μ, slice D Θ a α m μ ≤ 1 := by
  obtain ⟨hm, -, hanti, hASpec⟩ := ha
  have hle : ∀ m μ, slice D Θ a α m μ ≤ 1 := fun m μ => min_le_left _ _
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm' => ?_⟩, hle⟩
  · unfold slice
    exact measurable_const.min
      (((measurable_const.mul (hm m).coe_nnreal_real).div_const Θ).sub_const _).real_toNNReal
  · unfold slice
    refine min_le_min_left _ (Real.toNNReal_le_toNNReal ?_)
    have h1 : (a (m + 1) μ : ℝ) ≤ a m μ := by exact_mod_cast hanti m μ
    have h2 : (D : ℝ) * a (m + 1) μ ≤ D * a m μ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 := div_le_div_of_nonneg_right h2 hΘ.le
    linarith
  · funext μ
    simp [slice, hASpec m hm']

end ZetaTheory.GridApproximation.SliceAssembly.ProfileRegularity
