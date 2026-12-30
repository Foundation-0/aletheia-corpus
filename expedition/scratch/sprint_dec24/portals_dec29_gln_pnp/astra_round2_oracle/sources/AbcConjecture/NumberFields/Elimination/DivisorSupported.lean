import AbcConjecture.NumberFields.Elimination.Algebra

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination

theorem divisorSupported : DivisorSupported := by
  intro σ K _ S F R hR hRS hFR
  obtain ⟨G, rfl⟩ := hFR
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end AbcNumberFields.Elimination
