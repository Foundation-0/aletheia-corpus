import AbcConjecture.NumberFields.RootDiscriminantBound.TwistedFibreInequality
import AbcConjecture.Foundations.HarderNarasimhan.FormLaws
import AbcConjecture.Foundations.HarderNarasimhan.HermiteInterpolation.CoefficientColumns
import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.LinearFormLeftInverse

open Polynomial Matrix

namespace AbcNumberFields.DegreeFree.Layer.Bounded

open AbcFoundations.HarderNarasimhan

private theorem formMat_succ_mul_mulLin {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    formMat g (e + 1) * mulLin α β e =
      mulLin (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * formMat g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * rowLinearForm g 0 + C β * rowLinearForm g 1 := by
    simp only [rowLinearForm, map_add, map_mul]
    ring
  ext i j
  have hc : (mulBy (C α * rowLinearForm g 0 + C β * rowLinearForm g 1) e (e + 1) * formMat g e) i j =
      (mulBy (C α * rowLinearForm g 0 + C β * rowLinearForm g 1) e (e + 1) *ᵥ
        HermiteInterpolation.cf e (rowLinearForm g 0 ^ (j : ℕ) * rowLinearForm g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [mulLin_eq (α * g 0 0 + β * g 1 0), hl, hc,
    HermiteInterpolation.mulBy_mulVec _ (HermiteInterpolation.degree_col_lt g j), mul_mulLin_apply]
  simp only [formMat, HermiteInterpolation.cf, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem moveToZero : MoveToZero := by
  intro R _ s Q hsQ
  obtain ⟨u, v, huv⟩ := hsQ
  refine ⟨fun e => formMat !![v, s; -u, Q] e, fun e => formMat !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← formMat_mul, hg, formMat_one]
  · rw [evRow_mul_formMat]
    simp
  · rw [formMat_succ_mul_mulLin]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end AbcNumberFields.DegreeFree.Layer.Bounded
