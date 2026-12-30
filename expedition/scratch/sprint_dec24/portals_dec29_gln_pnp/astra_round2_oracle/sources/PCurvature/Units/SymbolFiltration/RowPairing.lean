import PCurvature.Units.WeightedDegree
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Polynomial.Vieta

noncomputable section
namespace PCurvatureTheory.Diag.Micro
open MvPolynomial Matrix
open scoped PowerSeries
variable {R : Type*} [CommRing R] {k : ℕ} (θ : Matrix (Fin k) (Fin k) R⟦X⟧) (a : Fin k) (v : Fin k → R⟦X⟧)

def jet (n : ℕ) : (Fin k → R⟦X⟧) →ₗ[R] Fin k → R := (n.factorial : R) • (PowerSeries.coeff n).compLeft (Fin k)

theorem jet_apply (n b) : jet n v b = n.factorial * PowerSeries.coeff n (v b) := rfl

theorem pair_monomial (e r) : pair θ (monomial e r) = r * (of fun x => jet (e x) (θ x)).det := by
  have : monomial e r = r • basisMonomials (Fin k) R e := by simp [smul_monomial]
  rw [this, map_smul, pair, Module.Basis.constr_basis]; rfl

theorem pair_update {e e' : Fin k →₀ ℕ} (h : ∀ x ≠ a, e' x = e x) (r) :
    pair (updateRow θ a v) (monomial e' r) = r * (updateRow (of fun x => jet (e x) (θ x)) a (jet (e' a) v)).det := by
  rw [pair_monomial]; congr 2; ext x b
  by_cases hx : x = a <;> simp [hx, h]

def atRow : (Fin k → R⟦X⟧) →ₗ[R] MvPolynomial (Fin k) R →ₗ[R] R where
  toFun v := pair (updateRow θ a v)
  map_add' u v := (basisMonomials _ _).ext fun e => by simp [pair_update θ a _ (e := e) fun _ _ => rfl, det_updateRow_add]
  map_smul' c v := (basisMonomials _ _).ext fun e => by simp [pair_update θ a _ (e := e) fun _ _ => rfl, det_updateRow_smul]

theorem atRow_apply : atRow θ a v = pair (updateRow θ a v) := rfl

theorem atRow_self : atRow θ a (θ a) = pair θ := by rw [atRow_apply, updateRow_eq_self]

theorem atRow_mul_X (f) : atRow θ a v (f * X a) = atRow θ a (fun x => PowerSeries.derivative (v x)) f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [add_mul, map_add, hf, hg]
  | monomial e r =>
    rw [X, monomial_mul_monomial, mul_one, atRow_apply, atRow_apply, pair_update θ a v (e := e) fun x hx => by simp [hx.symm],
      pair_update θ a _ (e := e) fun _ _ => rfl]
    congr 3; ext b
    simp [jet_apply, PowerSeries.coeff_derivative, Nat.factorial_succ]; ring

theorem atRow_mul_pow (n : ℕ) (f) : atRow θ a v (f * X a ^ n) = atRow θ a (fun x => PowerSeries.derivative^[n] (v x)) f := by
  induction n generalizing v with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, atRow_mul_X, ih]; rfl

theorem atRow_X_smul (f) : atRow θ a ((PowerSeries.X : R⟦X⟧) • v) f = atRow θ a v (pderiv a f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial e r =>
    rw [pderiv_monomial, atRow_apply, atRow_apply, pair_update θ a v (e := e) fun x hx => by simp [hx.symm],
      pair_update θ a _ (e := e) fun _ _ => rfl, mul_assoc, ← det_updateRow_smul _ _ (e a : R)]
    congr 3; ext b
    rcases h : e a with _ | n <;> simp [jet_apply, h, Nat.factorial_succ, mul_assoc]

theorem pair_swap {a b : Fin k} (h : a ≠ b) (f) : pair (of fun _ => v) (rename (Equiv.swap a b) f) = -pair (of fun _ => v) f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg, neg_add]
  | monomial e r =>
    have := det_permute (Equiv.swap a b) (of fun x => jet (e x) v)
    simp only [Equiv.Perm.sign_swap h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at this
    rw [rename_monomial, pair_monomial, pair_monomial, ← mul_neg]
    simp only [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
    exact congrArg _ this

theorem rename_ell (σ : Equiv.Perm (Fin k)) : rename σ (ell R a) = ell R a := by simp [ell, rename_esymm]

theorem sum_ell : ∑ b : Fin k, ell R b * X a ^ b.rev.1 = X a ^ k := by
  have := congrArg (Polynomial.eval (X a)) (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map (X : Fin k → MvPolynomial (Fin k) R)))
  rw [← esymm_eq_multiset_esymm, Multiset.map_map, Finset.prod_map_val, Polynomial.eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ a) (by simp), Multiset.card_map, Finset.card_val, Finset.card_fin, Finset.sum_range_succ',
    Finset.sum_range] at this
  refine neg_add_eq_zero.1 (this.trans ?_).symm
  simp [Polynomial.eval_finsetSum, ell, pow_succ, mul_assoc]

end PCurvatureTheory.Diag.Micro
