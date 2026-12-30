import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField IsDedekindDomain

namespace TruncatedShearOf

variable {F : Type} [Field F] [NumberField F]

theorem intValuation_add_nat_mul_le (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem max_intValuation_shear (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (intValuation_add_nat_mul_le v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := intValuation_add_nat_mul_le v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end TruncatedShearOf

open TruncatedShearOf in
theorem truncatedShearOf : TruncatedShearOf := by
  intro hS F _ _ q G j x y
  have hval := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold truncatedRadical
  simp only [hval, max_intValuation_shear]

end AbcNumberFields.BinaryForm
