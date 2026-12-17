/- Reading edition
Proves measurability and unit bounds for step profiles and slices, bounds the logarithmic
measure of the short window by β0, and estimates summed subspace distances and masses of
tilted slices.
-/

module

public import P.Zeta.P.ProfileSlicingAndMass
public import P.Zeta.S.SliceAndIndicatorIdentities
public import P.Zeta.T.TiltedProfileSliceEstimates
public import P.PrimeCoordinates.L.LogCircleMeasureUniqueness

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Preliminaries10

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem measurable_toBoundedStep2 (P : WeightSystem) (h η : ℝ) (j : ℕ) : Measurable (WeightSystem.toBoundedStep P h η j) := by
  unfold WeightSystem.toBoundedStep
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hg : Measurable fun μ : ℝ => Real.log (μ / h) / η :=
    (Real.measurable_log.comp (measurable_id.div_const h)).div_const η
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp (Int.measurable_ceil.comp hg)

theorem measurable_slice_tilted {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α j : ℕ) :
    Measurable (slice D Θ (tiltedProfileWeights (n := k) f h η r h β i) α j) := by
  have hc : Measurable (totalIndicatorProfile (n := k) f h η β.1 j) := by
    have : totalIndicatorProfile (n := k) f h η β.1 j = fun μ => ∑ k' : Fin k, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k'' => f β.1 k'' - k') h η j μ := by
      funext μ
      simp [totalIndicatorProfile, Finset.sum_apply]
    rw [this]
    exact Finset.measurable_sum _ fun k' _ => measurable_toBoundedStep2 _ _ _ _
  have hb : Measurable (profile2 f h η β j) := measurable_toBoundedStep2 _ _ _ _
  have hAffineMeasurable : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal := by
    fun_prop
  have hSliceInputMeasurable : Measurable (tiltedProfileWeights (n := k) f h η r h β i j) := by
    show Measurable fun μ => totalIndicatorProfile (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal * profile2 f h η β j μ
    exact hc.add (hAffineMeasurable.mul hb)
  unfold slice
  exact measurable_const.min (measurable_real_toNNReal.comp
    (((measurable_const.mul (measurable_coe_nnreal_real.comp hSliceInputMeasurable)).div_const Θ).sub_const _))

theorem slice_le_one (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α j : ℕ) (μ : ℝ) : (slice D Θ a α j μ : ℝ) ≤ 1 := by
  unfold slice
  exact_mod_cast min_le_left _ _

theorem indicatorStep_le_onePrime (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ : ℝ) ≤ 1 := by
  unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs <;> simp

theorem logMeasure_window_le2 (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ : 0 ≤ β₀) :
    (logMeasure p).real (Set.Ioc h (h * Real.exp β₀)) ≤ β₀ := by
  have hsub : Set.Ioc h (h * Real.exp β₀) ⊆ Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀) := by
    intro μ hμ
    have hμ0 : 0 < μ := hh.trans hμ.1
    refine ⟨Real.log_lt_log hh hμ.1, ?_⟩
    calc Real.log μ ≤ Real.log (h * Real.exp β₀) := Real.log_le_log hμ0 hμ.2
      _ = Real.log h + β₀ := by rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hLogPreimageMeasureLe : logMeasure p (Real.log ⁻¹' Set.Ioc (Real.log h) (Real.log h + β₀)) ≤ ENNReal.ofReal β₀ := by
    rw [← Measure.map_apply Real.measurable_log measurableSet_Ioc, AuxiliaryTheory.PrimeCoordinates.LogCircle.map_logMeasure_log (p := p)]
    calc (volume.restrict (Set.Ico 0 (0 + Real.log p))) (Set.Ioc (Real.log h) (Real.log h + β₀))
        ≤ volume (Set.Ioc (Real.log h) (Real.log h + β₀)) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal β₀ := by rw [Real.volume_Ioc]; ring_nf
  have h1 : logMeasure p (Set.Ioc h (h * Real.exp β₀)) ≤ ENNReal.ofReal β₀ := (measure_mono hsub).trans hLogPreimageMeasureLe
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hβ h1

theorem logMeasure_window_le_small (p : ℕ) [Fact p.Prime] (hh : 0 < h) (hβ₀ : β₀ ≤ 1 / 100) :
    (logMeasure p).real (Set.Ioc h (h * Real.exp β₀)) ≤ 1 / 100 := by
  rcases le_or_gt 0 β₀ with hβ | hβ
  · exact (logMeasure_window_le2 p hh hβ).trans hβ₀
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ < 1 := (Real.exp_lt_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    rw [hW]
    simp

theorem sum_slice_subspaceDist_bound (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (hEtaLeInvD : η ≤ 1 / D) (p n : ℕ) [Fact p.Prime] (hUpper13 : k ≤ n) :
    ∑ α ∈ Finset.range D, ZeroEstimates.Cone.logDistanceSq p n (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α)
        (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η) ≤
      4 * k ∧
    ∀ α, isAdmissibleProfile β₀ η k (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n) := by
  refine ⟨?_, fun α => TiltedProfileSlices.full_slice_count_admissible f hAdmissible22 hβ₀ hh hη hr hk β i hD hEtaLeInvD n hUpper13 α⟩
  classical
  have hWindowMeasurable : MeasurableSet (AuxiliaryTheory.CoordinateModels.admissibleWindow p) := by unfold AuxiliaryTheory.CoordinateModels.admissibleWindow; exact measurableSet_Ioo
  let F : ℕ → ℕ → ℝ → ℝ := fun α j μ =>
    ((ZeroEstimates.cut2 p ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j) μ : ℝ) -
      (ZeroEstimates.cut2 p (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j) μ : ℝ)) ^ 2
  have hCutWeightIf : ∀ (g : ℝ → ℝ≥0) (μ : ℝ), (ZeroEstimates.cut2 p g μ : ℝ) = if μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p then (g μ : ℝ) else 0 := by
    intro g μ
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p <;> simp [ZeroEstimates.cut2, Set.indicator, hμ]
  have hFBounds : ∀ α j μ, 0 ≤ F α j μ ∧ F α j μ ≤ 1 := by
    intro α j μ
    have ha := slice_le_one D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α j μ
    have hb := indicatorStep_le_onePrime (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n) h η j μ
    have ha0 : (0 : ℝ) ≤ ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
    have hStepNonneg : (0 : ℝ) ≤ (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) := NNReal.coe_nonneg _
    refine ⟨sq_nonneg _, ?_⟩
    simp only [F, hCutWeightIf]
    split_ifs <;> nlinarith
  have hFMeas : ∀ α j, Measurable (F α j) := by
    intro α j
    have h1 := ((measurable_slice_tilted (h := h) (η := η) f β i D (64 * k) α j).indicator hWindowMeasurable)
    have h2 := ((measurable_toBoundedStep2 (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j).indicator hWindowMeasurable)
    exact ((measurable_coe_nnreal_real.comp h1).sub (measurable_coe_nnreal_real.comp h2)).pow_const 2
  have hFIntegrable : ∀ α j, Integrable (F α j) (logMeasure p) := fun α j =>
    Integrable.mono' (integrable_const (1 : ℝ)) (hFMeas α j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hFBounds α j μ).1]; exact (hFBounds α j μ).2)
  have hCoeffBound15 : ∀ j, j < n → ∀ μ, ∑ α ∈ Finset.range D, F α j μ ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
    intro j hj μ
    refine le_trans (Finset.sum_le_sum fun α _ => ?_) (TiltedProfileSlices.sum_tilted_slice_discrepancy f hAdmissible22 hβ₀ hh hη hr hk β i hD hEtaLeInvD n hUpper13 hj μ)
    simp only [F, hCutWeightIf]
    split_ifs
    · exact le_rfl
    · simp only [sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
  have hW := logMeasure_window_le_small (h := h) (β₀ := β₀) p hh hβ₀
  have hSumIntegralBound : ∀ j, j < n → ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂logMeasure p ≤
      (if j < k then 1 else 0) * (2 / 100) := by
    intro j hj
    have hg : (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0)) =
        if j < k then (Set.Ioc h (h * Real.exp β₀)).indicator (fun _ => (2 : ℝ)) else 0 := by
      funext μ
      by_cases hjk : j < k <;> by_cases hμ : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [hjk, hμ, Set.indicator]
    have hIndicatorIntegrable : Integrable (fun μ => 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0))
        (logMeasure p) := by
      rw [hg]
      split_ifs
      · exact (integrable_const (2 : ℝ)).indicator measurableSet_Ioc
      · exact integrable_zero _ _ _
    refine (integral_mono (integrable_finset_sum _ fun α _ => hFIntegrable α j) hIndicatorIntegrable (hCoeffBound15 j hj)).trans ?_
    rw [hg]
    split_ifs
    · rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
      nlinarith
    · simp
  calc ∑ α ∈ Finset.range D, ZeroEstimates.Cone.logDistanceSq p n (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α)
          (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η)
        = ∑ j ∈ Finset.range n, ∫ μ, (∑ α ∈ Finset.range D, F α j μ) ∂logMeasure p := by
          simp only [ZeroEstimates.Cone.logDistanceSq]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun α _ => hFIntegrable α j]
          rfl
      _ ≤ ∑ j ∈ Finset.range n, (if j < k then 1 else 0) * (2 / 100 : ℝ) :=
          Finset.sum_le_sum fun j hj => hSumIntegralBound j (Finset.mem_range.1 hj)
      _ = ((Finset.range n).filter (· < k)).card * (2 / 100 : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
      _ ≤ k * (2 / 100 : ℝ) := by
          gcongr
          exact (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
      _ ≤ 4 * k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith

theorem window_length_mul (hh : 0 < h) (t : ℝ) : (h * Real.exp β₀ - h) * (t * 2 / h) = t * (2 * (Real.exp β₀ - 1)) := by
  field_simp

theorem sum_sliceMass_bound (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (hEtaLeInvD : η ≤ 1 / D) (n : ℕ) (hUpper13 : k ≤ n) :
    ∑ α ∈ Finset.range D, integratedMass (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h β₀ n ≤
      ∑ α ∈ Finset.range D,
        WeightSystem.wt (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) η n 0
          (levelCount2 β₀ η) + 4 * k := by
  classical
  have hWeightNonneg : ∀ α, 0 ≤ WeightSystem.wt (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) η n 0 (levelCount2 β₀ η) := by
    intro α
    unfold WeightSystem.wt
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k' _ => mul_nonneg (NNReal.coe_nonneg _) ?_
    have : Real.exp (k' * η) ≤ Real.exp ((k' + 1) * η) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases le_or_gt β₀ 0 with hβ | hβ
  · have hW : Set.Ioc h (h * Real.exp β₀) = ∅ := by
      refine Set.Ioc_eq_empty fun hlt => ?_
      have : Real.exp β₀ ≤ 1 := (Real.exp_le_exp.2 hβ).trans_eq Real.exp_zero
      nlinarith
    have h0 : ∀ α, integratedMass (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h β₀ n = 0 := fun α => by simp [integratedMass, hW]
    simp only [h0, Finset.sum_const_zero]
    have := Finset.sum_nonneg fun α (_ : α ∈ Finset.range D) => hWeightNonneg α
    linarith
  have hst : ∀ α, integratedMass (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η) h β₀ n =
      WeightSystem.wt (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) η n 0 (levelCount2 β₀ η) := fun α =>
    sliceMass_toBoundedStep_eq_wt _ hh hη hβ n fun j k' hContra => by
      refine (TiltedProfileSlices.full_slice_count_admissible f hAdmissible22 hβ₀ hh hη hr hk β i hD hEtaLeInvD n hUpper13 α).2 k' fun h0 => hContra ?_
      simp [WeightSystem.indicatorBelow, h0]
  simp only [← hst]
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hMeasurableUnitBound : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, (g μ : ℝ) ≤ 1) →
      Integrable (fun μ => (g μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := by
    intro g hg hg1
    refine Integrable.mono' (integrable_const (1 / h)) ((measurable_coe_nnreal_real.comp hg).div_const h).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) hh.le)]
    exact div_le_div_of_nonneg_right (hg1 μ) hh.le
  have hia : ∀ α j, Integrable (fun μ => ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    hMeasurableUnitBound _ (measurable_slice_tilted (h := h) (η := η) f β i D (64 * k) α j) (slice_le_one _ _ _ α j)
  have hib : ∀ α j, Integrable (fun μ => (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)
      (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun α j =>
    hMeasurableUnitBound _ (measurable_toBoundedStep2 _ h η j) (indicatorStep_le_onePrime _ h η j)
  have hvol : volume.real (Set.Ioc h (h * Real.exp β₀)) = h * Real.exp β₀ - h :=
    Real.volume_real_Ioc_of_le (le_mul_of_one_le_right hh.le (Real.one_le_exp hβ.le))
  have hSliceIntegralBound : ∀ j, j < n → ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) / h) ≤
      (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
        (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
    intro j hjn
    have hc : Integrable (fun _ : ℝ => (if j < k then (1 : ℝ) else 0) * 2 / h) (volume.restrict (Set.Ioc h (h * Real.exp β₀))) :=
      integrable_const _
    calc ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) / h)
        ≤ ∫ μ in Set.Ioc h (h * Real.exp β₀), ((∑ α ∈ Finset.range D,
            (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h) + (if j < k then (1 : ℝ) else 0) * 2 / h) := by
          refine integral_mono (integrable_finset_sum _ fun α _ => hia α j)
            ((integrable_finset_sum _ fun α _ => hib α j).add hc) fun μ => ?_
          have hCoeffBound15 := TiltedProfileSlices.val_sum_le_log_card f hAdmissible22 hβ₀ hh hη hr hk β i hD hEtaLeInvD n hUpper13 hjn μ
          have hind : 2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then (1 : ℝ) else 0) ≤ (if j < k then (1 : ℝ) else 0) * 2 := by
            by_cases h1 : j < k
            · by_cases h2 : μ ∈ Set.Ioc h (h * Real.exp β₀) <;> simp [h1, h2]
            · simp [h1]
          simp only [← Finset.sum_div]
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hh.le
      _ = (∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
            (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
            (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1)) := by
          rw [integral_add (integrable_finset_sum _ fun α _ => hib α j) hc, setIntegral_const, hvol, smul_eq_mul]
          rw [window_length_mul hh]
  have hExpBetaLeThree : Real.exp β₀ ≤ 3 := by
    have := Real.exp_one_lt_d9
    have h1 : Real.exp β₀ ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    linarith
  have he1 : 1 ≤ Real.exp β₀ := Real.one_le_exp hβ.le
  calc ∑ α ∈ Finset.range D, integratedMass (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h β₀ n
      = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D, ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) / h) := by
        simp only [integratedMass]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hia α j]
    _ ≤ ∑ j ∈ Finset.range n, ((∫ μ in Set.Ioc h (h * Real.exp β₀), (∑ α ∈ Finset.range D,
          (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) / h)) +
          (if j < k then 1 else 0) * (2 * (Real.exp β₀ - 1))) :=
        Finset.sum_le_sum fun j hj => hSliceIntegralBound j (Finset.mem_range.1 hj)
    _ = ∑ α ∈ Finset.range D, integratedMass (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η) h β₀ n +
          ((Finset.range n).filter (· < k)).card * (2 * (Real.exp β₀ - 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole]
        congr 1
        simp only [integratedMass]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finset_sum _ fun α _ => hib α j]
    _ ≤ ∑ α ∈ Finset.range D, integratedMass (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η) h β₀ n + 4 * k := by
        have hcard : (((Finset.range n).filter (· < k)).card : ℝ) ≤ k := by
          exact_mod_cast (Finset.card_le_card (t := Finset.range k) fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2).trans (Finset.card_range k).le
        have hc0 : (0 : ℝ) ≤ 2 * (Real.exp β₀ - 1) := by linarith
        have : (((Finset.range n).filter (· < k)).card : ℝ) * (2 * (Real.exp β₀ - 1)) ≤ k * 4 :=
          mul_le_mul hcard (by linarith) hc0 hKNonneg
        linarith

end Preliminaries10

end ZetaTheory.GridApproximation
