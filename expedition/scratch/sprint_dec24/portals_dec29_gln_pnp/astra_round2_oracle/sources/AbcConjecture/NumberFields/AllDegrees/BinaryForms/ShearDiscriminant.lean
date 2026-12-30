import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Statement
import AbcConjecture.NumberFields.BinaryForm.NumberField.ShearAlgebra
import AbcConjecture.NumberFields.BinaryForm.NumberField.ShearSquarefree
import AbcConjecture.NumberFields.BinaryForm.NumberField.AffineCoefficients
import AbcConjecture.NumberFields.BinaryForm.NumberField.AffineSeparable
import AbcConjecture.NumberFields.BinaryForm.NumberField.Resultant
import AbcConjecture.NumberFields.BinaryForm.NumberField.DiscriminantData

noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

theorem shearDiscData : ShearDiscData := by
  intro F _ _ q j G B hq hG hsq h01 hB hcoef
  have hshear : shearForm j G = shear (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, hmap, -⟩ := shearAlgebra (𝓞 F) (j : 𝓞 F) G
  have hsq' : Squarefree (map (algebraMap (𝓞 F) F) (shearForm j G)) := by
    rw [hshear, hmap, map_natCast]
    exact shearSquarefreeOf shearAlgebra F _ _ hsq
  exact discDataOf affineCoeff affineSeparable resultantData F q (shearForm j G) B hq (hhom q hG) hsq' h01 hB hcoef

end AbcNumberFields.DegreeFree.Form
