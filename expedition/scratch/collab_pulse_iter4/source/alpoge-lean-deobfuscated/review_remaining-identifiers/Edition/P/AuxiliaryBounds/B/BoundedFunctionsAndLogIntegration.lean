/- Reading edition
Proves closure and logarithmic integrability of bounded measurable real functions and
establishes integral identities for arithmetic operations and finite sums.
-/

module
public import Mathlib
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
import P.AuxiliaryBounds.D.DyadicWindowApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.LogIntegration
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

def IsBoundedMeasurable (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C : ℝ, ∀ μ, |f μ| ≤ C

variable {f g : ℝ → ℝ}

theorem IsBoundedMeasurable.add (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) : IsBoundedMeasurable (fun μ => f μ + g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  exact ⟨hf.add hg, C + D, fun μ => (abs_add_le _ _).trans (add_le_add (hC μ) (hD μ))⟩

theorem IsBoundedMeasurable.sub2 (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) : IsBoundedMeasurable (fun μ => f μ - g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.sub hg, C + D, fun μ => ?_⟩
  show |f μ - g μ| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (add_le_add (hC μ) (by rw [abs_neg]; exact hD μ))

theorem IsBoundedMeasurable.mul (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) : IsBoundedMeasurable (fun μ => f μ * g μ) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, fun μ => ?_⟩
  show |f μ * g μ| ≤ C * D
  rw [abs_mul]
  exact mul_le_mul (hC μ) (hD μ) (abs_nonneg _) ((abs_nonneg _).trans (hC μ))

theorem IsBoundedMeasurable.const_mul2 (hf : IsBoundedMeasurable f) (c : ℝ) : IsBoundedMeasurable (fun μ => c * f μ) :=
  IsBoundedMeasurable.mul ⟨measurable_const, |c|, fun _ => le_rfl⟩ hf

theorem IsBoundedMeasurable.sum2 {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurable (F i)) :
    IsBoundedMeasurable (fun μ => ∑ i ∈ s, F i μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun μ => by simp⟩
  | insert a s ha ih =>
    have hs : IsBoundedMeasurable (fun μ => ∑ i ∈ s, F i μ) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hF : IsBoundedMeasurable (F a) := h a (Finset.mem_insert_self a s)
    simpa [Finset.sum_insert ha] using hF.add hs

theorem IsBoundedMeasurable.integrable2 {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurable f) : Integrable f (logMeasure p) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun μ => by rw [Real.norm_eq_abs]; exact hC μ)

theorem bounded_measurable_cut_weight {p : ℕ} {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, γ μ ≤ B) :
    IsBoundedMeasurable (fun μ => (ZeroEstimates.cut2 p γ μ : ℝ)) := by
  refine ⟨(measurable_coe_nnreal_real.comp (hm.indicator measurableSet_Ioo)), B, fun μ => ?_⟩
  simp only [ZeroEstimates.cut2]
  by_cases h : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p
  · rw [Set.indicator_of_mem h, NNReal.abs_eq]; exact_mod_cast hB μ h
  · simp [h]

theorem integral_sub_logMeasure {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    (∫ μ, f μ ∂logMeasure p) + ∫ μ, g μ ∂logMeasure p = ∫ μ, f μ + g μ ∂logMeasure p :=
  (integral_add hf.integrable2 hg.integrable2).symm

theorem blockPairingValue {p : ℕ} [Fact p.Prime] (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    (∫ μ, f μ ∂logMeasure p) - ∫ μ, g μ ∂logMeasure p = ∫ μ, f μ - g μ ∂logMeasure p :=
  (integral_sub hf.integrable2 hg.integrable2).symm

theorem isDecreasingProfile_smul2 (p : ℕ) [Fact p.Prime] (c : ℝ) (f : ℝ → ℝ) :
    c * ∫ μ, f μ ∂logMeasure p = ∫ μ, c * f μ ∂logMeasure p :=
  (integral_const_mul c f).symm

theorem sum_log_integrals_eq_integral_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBoundedMeasurable (F i)) :
    ∑ i ∈ s, ∫ μ, F i μ ∂logMeasure p = ∫ μ, ∑ i ∈ s, F i μ ∂logMeasure p :=
  (integral_finset_sum s fun i hi => (h i hi).integrable2).symm

end ZeroEstimates.LogIntegration
