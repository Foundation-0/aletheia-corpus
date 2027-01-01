import Ising.Shared.Foundations.Prelude

/-!
# A symmetric probability measure on the circle is determined by its cosine moments
-/

open MeasureTheory ComplexConjugate

open scoped BoundedContinuousFunction Pointwise

namespace Ising3D

/-- The coordinate function `z ↦ (z : ℂ)` on the unit circle, as a bounded continuous
function. -/
noncomputable def circleCoord : Circle →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact
    (⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩ : C(Circle, ℂ))

/-- For an inversion-invariant finite measure on the circle, the integral of `z ^ k` is the
real number `∫ Re z ^ |k|`. -/
lemma integral_coe_zpow_of_map_inv (μ : Measure Circle) [IsFiniteMeasure μ]
    (hμ : μ.map (fun z ↦ z⁻¹) = μ) (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k ∂μ = ((∫ z : Circle, ((z : ℂ) ^ k.natAbs).re ∂μ : ℝ) : ℂ) := by
  have hinv : ∀ j : ℤ, ∫ z : Circle, (z : ℂ) ^ (-j) ∂μ = ∫ z : Circle, (z : ℂ) ^ j ∂μ := by
    intro j
    conv_rhs => rw [← hμ]
    rw [integral_map (f := fun z : Circle ↦ (z : ℂ) ^ j) measurable_inv.aemeasurable
      (continuous_subtypeVal.zpow₀ j fun z ↦ Or.inl (Circle.coe_ne_zero z)).aestronglyMeasurable]
    simp [zpow_neg]
  have hreal : ∀ n : ℕ, ∫ z : Circle, (z : ℂ) ^ n ∂μ =
      ((∫ z : Circle, ((z : ℂ) ^ n).re ∂μ : ℝ) : ℂ) := by
    intro n
    have hint : Integrable (fun z : Circle ↦ (z : ℂ) ^ n) μ :=
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun z ↦ by simp)
    have hconj : conj (∫ z : Circle, (z : ℂ) ^ n ∂μ) = ∫ z : Circle, (z : ℂ) ^ n ∂μ := by
      rw [← integral_conj]
      have hpt : ∀ z : Circle, conj ((z : ℂ) ^ n) = (z : ℂ) ^ (-(n : ℤ)) := by
        intro z
        rw [zpow_neg, zpow_natCast, ← Circle.coe_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
      simp_rw [hpt]
      rw [hinv]
      simp
    have hre : ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = (∫ z : Circle, (z : ℂ) ^ n ∂μ).re :=
      integral_re hint
    rw [hre]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using hreal n
  · rw [hinv]
    simpa using hreal n

/-- Two inversion-invariant probability measures on the unit circle with the same moments
`∫ Re zⁿ` for all `n ≥ 1` are equal. -/
theorem circle_measure_eq_of_re_moments (μ ν : Measure Circle) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : μ.map (fun z ↦ z⁻¹) = μ) (hν : ν.map (fun z ↦ z⁻¹) = ν)
    (h : ∀ n : ℕ, 1 ≤ n →
      ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = ∫ z : Circle, ((z : ℂ) ^ n).re ∂ν) :
    μ = ν := by
  have hmom : ∀ k : ℤ, ∫ z : Circle, (z : ℂ) ^ k ∂μ = ∫ z : Circle, (z : ℂ) ^ k ∂ν := by
    intro k
    rw [integral_coe_zpow_of_map_inv μ hμ, integral_coe_zpow_of_map_inv ν hν]
    rcases Nat.eq_zero_or_pos k.natAbs with h0 | hpos
    · simp [h0]
    · rw [h _ hpos]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (A := StarAlgebra.adjoin ℂ {circleCoord}) ?_ ?_
  · intro x y hxy
    refine ⟨_, ⟨_, ⟨circleCoord, StarAlgebra.subset_adjoin ℂ _ rfl, rfl⟩, rfl⟩, ?_⟩
    exact fun hc ↦ hxy (Circle.ext hc)
  · intro f hf
    have hf' : f ∈ Subalgebra.toSubmodule
        (Algebra.adjoin ℂ ({circleCoord} ∪ star {circleCoord})) := by
      rw [← StarAlgebra.adjoin_toSubalgebra]
      exact hf
    rw [Algebra.adjoin_eq_span, Set.star_singleton, Set.singleton_union] at hf'
    clear hf
    induction hf' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, n, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hx
      have hpt : ∀ z : Circle, (circleCoord ^ m * star circleCoord ^ n) z =
          (z : ℂ) ^ ((m : ℤ) - n) := by
        intro z
        rw [← Circle.coe_zpow, zpow_sub, zpow_natCast, zpow_natCast, Circle.coe_mul,
          Circle.coe_inv_eq_conj, Circle.coe_pow, Circle.coe_pow, map_pow]
        rfl
      simp_rw [hpt]
      exact hmom _
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [FunLike.coe_add, Pi.add_apply]
      rw [integral_add (x.integrable μ) (y.integrable μ),
        integral_add (x.integrable ν) (y.integrable ν), hx, hy]
    | smul a x _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply]
      rw [integral_smul, integral_smul, hx]

end Ising3D
