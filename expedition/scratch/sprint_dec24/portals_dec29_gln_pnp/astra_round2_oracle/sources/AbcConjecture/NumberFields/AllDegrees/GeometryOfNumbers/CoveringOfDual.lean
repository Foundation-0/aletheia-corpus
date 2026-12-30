import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.KorkineZolotarev
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.GramSchmidtUpper
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.BabaiNearestPlane

namespace AbcNumberFields.DegreeFree
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem exists_mem_span_int_norm_sub_le {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (ρ : ℝ)
    (hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → IsDualVector (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) :
    ∀ x ∈ span ℝ (Set.range b), ∃ u ∈ span ℤ (Set.range b), ‖x - u‖ ≤ d * √d * ρ / 2 := by
  intro x hx
  obtain ⟨b', hb', hspanZ, hKZ⟩ := existsKorkineZolotarev E d b hb
  have hspanR : span ℝ (Set.range b') = span ℝ (Set.range b) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hspanZ, Submodule.span_span_of_tower]
  have hρ' : ∀ y ∈ span ℝ (Set.range b'), y ≠ 0 → IsDualVector (span ℤ (Set.range b')) y → 1 ≤ ρ * ‖y‖ := by
    rw [hspanR, hspanZ]
    exact hρ
  have hgs := gramSchmidtUpper E d b' ρ hb' hKZ hρ'
  obtain ⟨u, hu, hxu⟩ := nearestPlane E d b' hb' x (by rw [hspanR]; exact hx)
  refine ⟨u, by rw [← hspanZ]; exact hu, ?_⟩
  have hc : 0 ≤ (d : ℝ) * ρ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (norm_nonneg _).trans (hgs ⟨0, hd⟩)
  have hsum : ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ d * ((d : ℝ) * ρ) ^ 2 := by
    calc ∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2 ≤ ∑ _i : Fin d, ((d : ℝ) * ρ) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hgs i) 2
      _ = d * ((d : ℝ) * ρ) ^ 2 := by simp
  have hR : 0 ≤ (d : ℝ) * √d * ρ / 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hc]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero]
  have hsq : (√(d : ℝ)) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  calc ‖x - u‖ ^ 2 ≤ (∑ i, ‖gramSchmidt ℝ b' i‖ ^ 2) / 4 := hxu
    _ ≤ d * ((d : ℝ) * ρ) ^ 2 / 4 := by gcongr
    _ = ((d : ℝ) * √d * ρ / 2) ^ 2 := by rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring

end AbcNumberFields.DegreeFree
