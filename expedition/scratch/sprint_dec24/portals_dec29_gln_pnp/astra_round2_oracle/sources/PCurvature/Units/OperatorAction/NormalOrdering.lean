import PCurvature.Units.OperatorAction.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace PCurvatureTheory.Diag.Action
open MvPolynomial Finset
variable {K ι : Type*} [CommRing K] [Fintype ι]

theorem diffOp_apply_one (a b m : ι →₀ ℕ) : diffOp K a b (monomial m 1) = monomial (m - b + a) (∏ i, ((m i).descFactorial (b i) : K)) :=
  (basisMonomials ι K).constr_basis K _ m

theorem op_monomial_one (m : ι ⊕ ι →₀ ℕ) : op (monomial m (1 : K)) =
    diffOp K (Finsupp.equivFunOnFinite.symm fun i => m (.inl i)) (Finsupp.equivFunOnFinite.symm fun i => m (.inr i)) :=
  (basisMonomials _ K).constr_basis K _ m

@[simp] theorem op_one : op (1 : Symb K ι) = 1 := (basisMonomials ι K).ext fun m => by
  have : (Finsupp.equivFunOnFinite.symm fun _ : ι => 0) = 0 := by ext; simp
  rw [one_def, op_monomial_one]; simp [this, diffOp_apply_one]

theorem op_inl_mul (i : ι) (f : Symb K ι) : op (X (.inl i) * f) = LinearMap.mulLeft K (X i) * op f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g a b => simp only [mul_add, map_add, a, b]
  | monomial m c => ?_
  rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial]; simp only [mul_smul_comm, map_smul]
  refine congrArg (c • ·) ((basisMonomials ι K).ext fun n => ?_)
  simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply, X, monomial_mul_monomial, one_mul, op_monomial_one, diffOp_apply_one,
    Module.End.mul_apply]
  refine congrArg₂ (fun a (c : K) => monomial (σ := ι) a c) ?_ ?_
  · ext j; simp [Finsupp.single_apply]; omega
  · simp

theorem op_inr_mul (i : ι) (f : Symb K ι) : op (X (.inr i) * f) = op f * (pderiv i).toLinearMap := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g a b => simp only [mul_add, add_mul, map_add, a, b]
  | monomial m c => ?_
  rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial]; simp only [mul_smul_comm, smul_mul_assoc, map_smul]
  refine congrArg (c • ·) ((basisMonomials ι K).ext fun n => ?_)
  have : pderiv i (monomial n (1 : K)) = (n i : K) • monomial (n - Finsupp.single i 1) 1 := by simp [smul_monomial]
  simp only [coe_basisMonomials, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, X, monomial_mul_monomial, one_mul,
    op_monomial_one, diffOp_apply_one, Module.End.mul_apply, Derivation.coeFn_coe, this, map_smul]
  rw [smul_monomial]
  refine congrArg₂ (fun a (c : K) => monomial (σ := ι) a c) ?_ ?_
  · ext j; simp [Finsupp.single_apply]; omega
  · rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, smul_eq_mul, ← mul_assoc]
    refine congr($(?_) * $(prod_congr rfl fun j hj => ?_))
    · simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply, add_comm 1]
      cases n i
      · simp
      · rw [Nat.succ_descFactorial_succ]; simp
    · simp [show j ≠ i by simpa using hj]

theorem op_inl (i : ι) : op (X (.inl i) : Symb K ι) = LinearMap.mulLeft K (X i) := by simpa using op_inl_mul (K := K) i 1
theorem op_inr (i : ι) : op (X (.inr i) : Symb K ι) = (pderiv i).toLinearMap := by simpa using op_inr_mul (K := K) i 1
theorem op_C (c : K) : op (C c : Symb K ι) = c • 1 := by rw [C_eq_smul_one, map_smul, op_one]

omit [Fintype ι] in
theorem pderiv_swap (i j : ι) (f : MvPolynomial ι K) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add f g a b => simp [a, b]
  | mul_X f n a => simp [a, Pi.single_apply, apply_ite (pderiv _)]; ring

theorem inr_mul_op (i : ι) (f : Symb K ι) : op (X (.inr i)) * op f = op (X (.inr i) * f + pderiv (.inl i) f) := by
  classical
  rw [map_add, op_inr_mul, op_inr]; refine LinearMap.ext fun v => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, Derivation.coeFn_coe]
  induction f using MvPolynomial.induction_on generalizing v with
  | C => simp [op_C]
  | add f g a b => simp only [map_add, LinearMap.add_apply, a, b]; ring
  | mul_X f n a =>
    rw [mul_comm]
    obtain j | j := n
    · by_cases h : j = i <;> simp [op_inl_mul, a, h] <;> ring
    · simp [op_inr_mul, a, pderiv_swap i j]

theorem op_mul_inl (i : ι) (f : Symb K ι) : op f * op (X (.inl i)) = op (X (.inl i) * f + pderiv (.inr i) f) := by
  classical
  rw [map_add, op_inl_mul, op_inl]; refine LinearMap.ext fun v => ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply]
  induction f using MvPolynomial.induction_on generalizing v with
  | C => simp [op_C]
  | add f g a b => simp only [map_add, LinearMap.add_apply, a, b]; ring
  | mul_X f n a =>
    rw [mul_comm f]
    obtain j | j := n
    · simp [op_inl_mul, a]; ring
    · by_cases h : i = j
      · subst h; simp [op_inr_mul, a]; ring
      · simp [op_inr_mul, a, h, Ne.symm h]

end PCurvatureTheory.Diag.Action
