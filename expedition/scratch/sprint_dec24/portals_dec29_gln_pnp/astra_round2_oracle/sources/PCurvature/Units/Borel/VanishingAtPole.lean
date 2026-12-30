import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

namespace PCurvatureTheory.Diag.Borel
open Finset Filter Topology PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem hasSum_zero {D : K⟦X⟧} (hD : Tendsto (coeff · D) atTop (𝓝 0)) {β : K} (hβ : ‖β‖ = 1)
    (h : ∀ ε > 0, ∃ u : K⟦X⟧, (∀ m, ‖coeff m u - β ^ m‖ ≤ ε) ∧ Tendsto (coeff · (D * u)) atTop (𝓝 0)) :
    HasSum (fun i => coeff i D * β⁻¹ ^ i) 0 := by
  have h0 : β ≠ 0 := by rintro rfl; simp at hβ
  obtain ⟨z, hz⟩ : Summable fun i => coeff i D * β⁻¹ ^ i := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    simpa [hβ] using hD.norm
  obtain ⟨C, C0, hC⟩ := (Metric.isBounded_range_of_tendsto _ hD).exists_pos_norm_le
  suffices z = 0 from this ▸ hz
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
  obtain ⟨u, hu, lim⟩ := h (ε / C) (by positivity)
  have lim' : Tendsto (fun m => coeff m (D * u) * β⁻¹ ^ m) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by simpa [hβ] using lim.norm)
  rw [← sub_zero z]
  refine le_of_tendsto' (((tendsto_add_atTop_iff_nat 1).2 hz.tendsto_sum_nat).sub lim').norm fun m => ?_
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  calc _ = ‖coeff i D * (β ^ j - coeff j u) * β⁻¹ ^ (i + j)‖ := by congr 1; simp [pow_add]; field_simp
    _ = ‖coeff i D‖ * ‖coeff j u - β ^ j‖ := by simp [hβ, norm_sub_rev]
    _ ≤ C * (ε / C) := mul_le_mul (hC _ ⟨i, rfl⟩) (hu j) (norm_nonneg _) C0.le
    _ = ε := by field_simp

end PCurvatureTheory.Diag.Borel
