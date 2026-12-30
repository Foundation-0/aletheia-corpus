import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial

namespace ShearSquarefreeOf

theorem shear_mul {R : Type} [CommRing R] (j : R) (a b : MvPolynomial (Fin 2) R) :
    shear j (a * b) = shear j a * shear j b := by
  unfold shear
  exact map_mul _ a b

theorem shear_dvd {R : Type} [CommRing R] (j : R) {a b : MvPolynomial (Fin 2) R} (h : a ∣ b) :
    shear j a ∣ shear j b := by
  unfold shear
  exact map_dvd _ h

theorem shear_isUnit {R : Type} [CommRing R] (j : R) {a : MvPolynomial (Fin 2) R} (h : IsUnit a) :
    IsUnit (shear j a) := by
  unfold shear
  exact h.map _

end ShearSquarefreeOf

open ShearSquarefreeOf in
theorem shearSquarefreeOf : ShearSquarefreeOf := by
  intro hA K _ j G hG x hx
  have hinv : shear j (shear (-j) x) = x := by
    simpa using (hA K (-j) x).2.2.2.2
  have hback : shear (-j) (shear j G) = G := (hA K j G).2.2.2.2
  have hd : shear (-j) x * shear (-j) x ∣ G := by
    rw [← shear_mul, ← hback]
    exact shear_dvd (-j) hx
  rw [← hinv]
  exact shear_isUnit j (hG _ hd)

end AbcNumberFields.BinaryForm
