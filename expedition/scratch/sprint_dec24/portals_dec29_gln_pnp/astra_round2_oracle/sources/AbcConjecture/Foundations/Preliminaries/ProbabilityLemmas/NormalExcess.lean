module

public import AbcConjecture.Foundations.Models.PartiesVariablesAndSystems

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
namespace AbcFoundations

theorem normalExcess_nonneg (d ϑ : ℝ) : 0 ≤ normalExcess d ϑ :=
  integral_nonneg fun _ => le_max_right _ _

theorem normalExcess_le_exp (d ϑ : ℝ) :
    normalExcess d ϑ ≤ (∫ z, Real.exp (d * z) ∂gaussianReal 0 1) * Real.exp (-ϑ) := by
  rw [normalExcess, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (.of_forall fun z => ?_)
  refine max_le ?_ (by positivity)
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  linarith [Real.add_one_le_exp (d * z - ϑ)]

theorem tendsto_normalExcess (d : ℝ) : Tendsto (normalExcess d) atTop (𝓝 0) := by
  refine squeeze_zero (normalExcess_nonneg d) (normalExcess_le_exp d) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1)

theorem integrableOn_of_le_normalExcess {g : ℝ → ℝ} (anti : Antitone g) (h₀ : ∀ r, 0 ≤ g r) {d : ℝ}
    (h : ∀ r, g r ≤ normalExcess d r) : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (∫ z, Real.exp (d * z) ∂gaussianReal 0 1))
    anti.measurable.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (normalExcess_le_exp d r)

end AbcFoundations
