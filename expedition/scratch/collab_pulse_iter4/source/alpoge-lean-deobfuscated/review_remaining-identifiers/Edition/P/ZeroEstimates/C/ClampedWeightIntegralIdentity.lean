/- Reading edition
Basic properties of the clamped weight together with an identity rewriting a quadratic
combination of the weight and its clamp as a one-dimensional integral over the window.
-/

module
public import P.ZeroEstimates.R.ResidueApproximationDefinitions
public import P.CoordinateModels.W.WindowStepApproximationOnUnitToPRange
public import P.PrimeCoordinates.A.AdmissibleFieldsOrthogonalCone

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroEstimates.WeightProfileAndTransport
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem shaveStep_le (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : reduceProfile k f μ ≤ f μ :=
  max_le tsub_le_self (half_le_self (f μ).2)

theorem measurable_shaveStep (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (reduceProfile k f) := by
  have hc : Continuous fun q : ℝ≥0 × ℝ => max (q.1 - Real.toNNReal q.2 / k) (q.1 / 2) := by fun_prop
  exact hc.measurable.comp (hf.prodMk measurable_id)

variable {p : ℕ} [Fact p.Prime]

theorem admissible_shave_step (k : ℕ) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) : isAdmissibleWeight p (reduceProfile k f) := by
  refine ⟨measurable_shaveStep k hf.1, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (shaveStep_le k f μ).trans (hC ⟨μ, hμ, rfl⟩)⟩

theorem admissible_sub_shave_step (k : ℕ) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) : isAdmissibleWeight p (f - reduceProfile k f) :=
  hf.sub2 (measurable_shaveStep k hf.1)

theorem shave_step_product_identity (k : ℕ) (f : ℝ → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) :
    (k : ℝ) ^ 2 * (((f μ : ℝ) - reduceProfile k f μ) * (2 * (reduceProfile k f μ : ℝ) - f μ)) =
      k * (μ * (2 * (reduceProfile k f μ : ℝ) - f μ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have key : 2 * (reduceProfile k f μ : ℝ) - f μ = 0 ∨ (f μ : ℝ) - reduceProfile k f μ = μ / k := by
    unfold reduceProfile
    rcases le_total (f μ - Real.toNNReal μ / k) (f μ / 2) with h | h
    · left
      rw [max_eq_right h]
      push_cast
      ring
    · rw [max_eq_left h]
      by_cases hle : Real.toNNReal μ / k ≤ f μ
      · right
        rw [NNReal.coe_sub hle]
        push_cast [Real.coe_toNNReal _ hμ.le]
        ring
      · left
        have h0 : f μ - Real.toNNReal μ / k = 0 := tsub_eq_zero_of_le (le_of_not_ge hle)
        rw [h0] at h ⊢
        have hFZero : f μ = 0 := by
          have : f μ / 2 = 0 := le_antisymm h (by positivity)
          simpa using this
        simp [hFZero]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  rcases key with h | h
  · rw [h]
    ring
  · rw [h]
    field_simp

theorem integral_log_measure_eq (g : ℝ → ℝ) :
    ∫ μ, g μ ∂logMeasure p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : logMeasure p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (by exact measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

theorem shave_step_energy_identity (k : ℕ) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) :
    (k : ℝ) * ((k : ℝ) * ∫ μ, (f μ : ℝ) * reduceProfile k f μ ∂logMeasure p) -
        (k : ℝ) ^ 2 * (∫ μ, (reduceProfile k f μ : ℝ) ^ 2 ∂logMeasure p + ∫ μ, ((f - reduceProfile k f) μ : ℝ) ^ 2 ∂logMeasure p) =
      k * ∫ μ in Set.Ico (1 : ℝ) p, (2 * (reduceProfile k f μ : ℝ) - f μ) := by
  have he := admissible_shave_step k hf
  have hr := admissible_sub_shave_step k hf
  have h0 := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.log_measure_compl_Ico_eq_zero (p := p)
  have hProductIntegrable : Integrable (fun μ => (f μ : ℝ) * reduceProfile k f μ) (logMeasure p) := ImportedGap.integrable_mul_comp hf he h0
  have hApproxSqIntegrable : Integrable (fun μ => (reduceProfile k f μ : ℝ) ^ 2) (logMeasure p) := by
    simpa [sq] using ImportedGap.integrable_mul_comp he he h0
  have hDiffSqIntegrable : Integrable (fun μ => ((f - reduceProfile k f) μ : ℝ) ^ 2) (logMeasure p) := by
    simpa [sq] using ImportedGap.integrable_mul_comp hr hr h0
  rw [← integral_add hApproxSqIntegrable hDiffSqIntegrable, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have hScaledProductIntegrable : Integrable (fun a => (k : ℝ) * ((k : ℝ) * ((f a : ℝ) * reduceProfile k f a))) (logMeasure p) :=
    (hProductIntegrable.const_mul _).const_mul _
  have hScaledSumSqIntegrable : Integrable (fun a => (k : ℝ) ^ 2 * ((reduceProfile k f a : ℝ) ^ 2 + ((f - reduceProfile k f) a : ℝ) ^ 2))
      (logMeasure p) := (hApproxSqIntegrable.add hDiffSqIntegrable).const_mul _
  rw [← integral_sub hScaledProductIntegrable hScaledSumSqIntegrable, integral_log_measure_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
  have hsub : ((f - reduceProfile k f) μ : ℝ) = f μ - reduceProfile k f μ := by
    rw [Pi.sub_apply, NNReal.coe_sub (shaveStep_le k f μ)]
  simp only [hsub]
  have hPointwiseIdentity := shave_step_product_identity k f hμ0
  field_simp
  linear_combination hPointwiseIdentity

end ZeroEstimates.WeightProfileAndTransport
