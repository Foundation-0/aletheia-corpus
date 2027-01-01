import Ising.Shared.Foundations.Prelude

/-!
# Polynomial bookkeeping for statement C24

Generic commutative algebra used to split a transcendental summand off the jets of a series:

* `adeElem_eval_aeval`, `adeElem_coeff_aeval_mem` — substituting `y_i ↦ x_i + y_i * Y` into a
  polynomial in the `y_i` gives a polynomial in one variable `Y` whose value at `c` is the
  polynomial at `x_i + y_i * c`, and whose coefficients lie in every subring containing the
  coefficients, the `x_i` and the `y_i`;
* `adeElem_translate_eq_zero` — translating the variables by constants is injective;
* `adeElem_aeval_translate_map` — evaluating a translated polynomial after a change of the
  coefficient ring.

Part of the proof of statement C24 of `Challenge_full.lean`; see `ChallengeElemNoADE.lean`.
-/

namespace Ising3D

variable {σ R K A : Type*} [CommRing R] [CommRing K] [CommRing A] [Algebra R A]

/-- Substituting `y_i ↦ x_i + y_i * Y` and then `Y ↦ c` is substituting `y_i ↦ x_i + y_i * c`. -/
theorem adeElem_eval_aeval (x y : σ → A) (c : A) (P : MvPolynomial σ R) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) P :
      Polynomial A).eval c = MvPolynomial.aeval (fun i ↦ x i + y i * c) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp

/-- The coefficients of the one-variable polynomial obtained by substituting
`y_i ↦ x_i + y_i * Y` lie in every subring containing the coefficients of `P`, the `x_i` and
the `y_i`. -/
theorem adeElem_coeff_aeval_mem (S : Subring A) (hR : ∀ r : R, algebraMap R A r ∈ S)
    (x y : σ → A) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (P : MvPolynomial σ R) (k : ℕ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) P :
      Polynomial A).coeff k ∈ S := by
  have hmem : (MvPolynomial.aeval
      (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) P : Polynomial A) ∈
        Polynomial.lifts S.subtype := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply]
      exact Polynomial.C_mem_lifts S.subtype ⟨_, hR a⟩
    | add p q hp hq =>
      rw [map_add]
      exact Subsemiring.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact Subsemiring.mul_mem _ hp (Subsemiring.add_mem _
        (Polynomial.C_mem_lifts S.subtype ⟨_, hx i⟩)
        (Subsemiring.mul_mem _ (Polynomial.C_mem_lifts S.subtype ⟨_, hy i⟩)
          (Polynomial.X_mem_lifts _)))
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hmem k
  rw [← hc]
  exact c.2

/-- Translating the variables of a polynomial by constants is injective. -/
theorem adeElem_translate_eq_zero (κ : σ → K) (Q : MvPolynomial σ K)
    (h : MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (κ i)) Q = 0) : Q = 0 := by
  have h1 := congrArg (MvPolynomial.aeval
    (fun i ↦ (MvPolynomial.X i - MvPolynomial.C (κ i) : MvPolynomial σ K))) h
  rw [MvPolynomial.comp_aeval_apply, map_zero] at h1
  simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    sub_add_cancel] at h1
  rwa [show (fun i : σ ↦ (MvPolynomial.X i : MvPolynomial σ K)) = MvPolynomial.X from rfl,
    MvPolynomial.aeval_X_left, AlgHom.id_apply] at h1

/-- Evaluating a polynomial whose coefficients were moved along `f : R →+* K` and whose variables
were translated by constants `κ i ∈ K`. -/
theorem adeElem_aeval_translate_map [Algebra K A] (f : R →+* K)
    (hf : ∀ r, algebraMap K A (f r) = algebraMap R A r) (x : σ → A) (κ : σ → K)
    (P : MvPolynomial σ R) :
    MvPolynomial.aeval x (MvPolynomial.aeval
      (fun i ↦ MvPolynomial.X i + MvPolynomial.C (κ i)) (MvPolynomial.map f P)) =
      MvPolynomial.aeval (fun i ↦ x i + algebraMap K A (κ i)) P := by
  rw [MvPolynomial.comp_aeval_apply]
  simp only [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  congr 1
  ext r
  exact hf r

end Ising3D
