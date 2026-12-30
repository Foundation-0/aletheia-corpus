import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial

namespace ShearAlgebra

variable {R : Type} [CommRing R]

lemma shear_X_zero (j : R) : shear j (X 0) = X 0 - C j * X 1 := by
  simp [shear]

lemma shear_X_one (j : R) : shear j (X 1) = X 1 := by
  simp [shear]

lemma shear_C (j a : R) : shear j (C a) = C a := by
  simp [shear, algebraMap_eq]

lemma shear_add (j : R) (p q : MvPolynomial (Fin 2) R) : shear j (p + q) = shear j p + shear j q := by
  simp [shear]

lemma shear_mul (j : R) (p q : MvPolynomial (Fin 2) R) : shear j (p * q) = shear j p * shear j q := by
  simp [shear]

lemma eval_aeval (v : Fin 2 → R) (g : Fin 2 → MvPolynomial (Fin 2) R) (φ : MvPolynomial (Fin 2) R) :
    eval v (aeval g φ) = eval (fun i => eval v (g i)) φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma formEval_shear (j : R) (G : MvPolynomial (Fin 2) R) (x y : R) :
    formEval (shear j G) (x + j * y) y = formEval G x y := by
  unfold formEval shear
  rw [eval_aeval]
  congr 2
  funext i
  fin_cases i <;> simp

lemma formEval_shear_zero_one (j : R) (G : MvPolynomial (Fin 2) R) :
    formEval (shear j G) 0 1 = formEval G (-j) 1 := by
  have h := formEval_shear j G (-j) 1
  simpa using h

lemma isHomogeneous_shear (j : R) (G : MvPolynomial (Fin 2) R) (q : ℕ) (hG : G.IsHomogeneous q) :
    (shear j G).IsHomogeneous q := by
  have h := hG.aeval (![X 0 - C j * X 1, X 1] : Fin 2 → MvPolynomial (Fin 2) R) (n := 1) (fun i => by
    fin_cases i
    · simpa using (isHomogeneous_X R 0).sub ((isHomogeneous_C_mul_X j 1))
    · simpa using isHomogeneous_X R 1)
  rw [one_mul] at h
  unfold shear
  exact h

lemma map_shear {S : Type} [CommRing S] (f : R →+* S) (j : R) (G : MvPolynomial (Fin 2) R) :
    map f (shear j G) = shear (f j) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_C]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [shear_mul, map_mul, hp, map_mul, shear_mul, map_X]
    fin_cases n <;> simp [shear_X_zero, shear_X_one]

lemma shear_neg_shear_X_zero (j : R) : shear (-j) (shear j (X 0)) = X 0 := by
  rw [shear_X_zero]
  simp [shear, algebraMap_eq]

lemma shear_neg_shear (j : R) (G : MvPolynomial (Fin 2) R) : shear (-j) (shear j G) = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shear_C]
  | add p q hp hq => simp [shear_add, hp, hq]
  | mul_X p n hp =>
    rw [shear_mul, shear_mul, hp]
    fin_cases n
    · show p * shear (-j) (shear j (X 0)) = p * X 0
      rw [shear_neg_shear_X_zero]
    · simp [shear_X_one]

end ShearAlgebra

open ShearAlgebra in
theorem shearAlgebra : AbcNumberFields.BinaryForm.ShearAlgebra := by
  intro R _ j G
  exact ⟨isHomogeneous_shear j G, formEval_shear j G, formEval_shear_zero_one j G,
    fun S _ f => map_shear f j G, shear_neg_shear j G⟩

end AbcNumberFields.BinaryForm
