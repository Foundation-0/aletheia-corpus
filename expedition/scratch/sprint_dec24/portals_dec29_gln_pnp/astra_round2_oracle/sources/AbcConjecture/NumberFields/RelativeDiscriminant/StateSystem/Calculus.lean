import AbcConjecture.NumberFields.RelativeDiscriminant.Descent

noncomputable section
namespace AbcNumberFields.Relative.StateSystemCalculus
open MvPolynomial AbcNumberFields.V
open AbcNumberFields.V.EffSharp.Adjunction (subst)

variable {k : Type} [CommRing k]

theorem evalAt_eq_aeval {γ ι : Type} (c : γ → k) (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  rw [evalAt, aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_aeval {σ τ : Type} (y : τ → k) (Φ : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval y (aeval Φ P) = aeval (fun m => aeval y (Φ m)) P := by
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem pderiv_aeval {σ τ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] (Φ : σ → MvPolynomial τ R)
    (P : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval Φ P) = ∑ m, aeval Φ (pderiv m P) * pderiv j (Φ m) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial τ R) z = C (z : R) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm]
    exact Finset.sum_congr rfl fun _ _ => by ring

section Coordinates
variable {γ ι : Type} [Fintype ι]

def coordDeriv (c : γ → k) (x w : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : k :=
  ∑ l, evalAt c x (pderiv (.inr l) P) * w l

variable (c : γ → k) (x w : ι → k)

theorem coordDeriv_sub (P Q : MvPolynomial (γ ⊕ ι) ℤ) :
    coordDeriv c x w (P - Q) = coordDeriv c x w P - coordDeriv c x w Q := by
  simp [coordDeriv, sub_mul, Finset.sum_sub_distrib]

theorem coordDeriv_one : coordDeriv c x w (1 : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  simp [coordDeriv]

theorem coordDeriv_X_inl (g : γ) : coordDeriv c x w (X (.inl g) : MvPolynomial (γ ⊕ ι) ℤ) = 0 := by
  classical
  simp [coordDeriv, pderiv_X]

theorem coordDeriv_rename_inr [DecidableEq ι] (Q : MvPolynomial ι ℤ) :
    coordDeriv c x w (rename .inr Q : MvPolynomial (γ ⊕ ι) ℤ) = ∑ l, aeval x (pderiv l Q) * w l := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_rename Sum.inr_injective, evalAt_eq_aeval, aeval_rename]
  rfl

theorem coordDeriv_aeval {σ : Type} [Fintype σ] [DecidableEq σ] (Φ : σ → MvPolynomial (γ ⊕ ι) ℤ)
    (P : MvPolynomial σ ℤ) :
    coordDeriv c x w (aeval Φ P) = ∑ m, aeval (fun n => evalAt c x (Φ n)) (pderiv m P) * coordDeriv c x w (Φ m) := by
  simp only [coordDeriv, pderiv_aeval, map_sum, map_mul, evalAt_eq_aeval, aeval_aeval, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end Coordinates

section Substitution
variable {γ ι : Type} (c : γ → k)

theorem aeval_subst (x : ι → k) (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval x (subst c P) = evalAt c x P := by
  rw [subst, evalAt_eq_aeval]
  induction P using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, h]
    rcases m with g | l <;> simp

theorem pderiv_subst [DecidableEq ι] (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (.inr l) P) := by
  classical
  rw [subst, subst]
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [aeval_C, show algebraMap ℤ (MvPolynomial ι k) z = C (z : k) by simp, pderiv_C]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h =>
    rcases m with g | l'
    · simp [Derivation.leibniz, h, pderiv_X]
    · simp only [map_mul, aeval_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply, Sum.elim_inr, smul_eq_mul,
        Sum.inr.injEq]
      split_ifs <;> simp

end Substitution

end AbcNumberFields.Relative.StateSystemCalculus
