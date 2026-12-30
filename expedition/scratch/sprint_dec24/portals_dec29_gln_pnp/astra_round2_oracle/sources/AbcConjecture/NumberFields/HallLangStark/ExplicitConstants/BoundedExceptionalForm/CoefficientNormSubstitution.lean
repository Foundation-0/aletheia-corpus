module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Statements.CoefficientNorm

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open MvPolynomial

namespace CoeffNormBindOf

theorem coeffNorm_zero {σ : Type} : coeffNorm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [coeffNorm]

theorem coeffNorm_C {σ : Type} (c : ℤ) : coeffNorm (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [coeffNorm]
  · unfold coeffNorm
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem coeffNorm_sum_le (hA : CoeffNormAdd) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem coeffNorm_pow_le (hM : CoeffNormMul) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    coeffNorm (P ^ n) ≤ coeffNorm P ^ n := by
  induction n with
  | zero => simpa using (coeffNorm_C (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeffNorm_prod_le (hM : CoeffNormMul) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : coeffNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coeffNorm_C (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeffNorm_bind_monomial_le (hM : CoeffNormMul) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, coeffNorm (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    coeffNorm (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [coeffNorm_C]
  refine Nat.mul_le_mul_left _ ?_
  refine (coeffNorm_prod_le hM _ _).trans ?_
  calc ∏ v ∈ m.support, coeffNorm (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (coeffNorm_pow_le hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end CoeffNormBindOf

open CoeffNormBindOf in
theorem coeffNormBindOf : CoeffNormAdd → CoeffNormMul → CoeffNormBind := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (coeffNorm_sum_le hA _ _).trans ?_
  unfold coeffNorm
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    coeffNorm_bind_monomial_le hM f L hL hf m _ _ (le_totalDegree hm)

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
