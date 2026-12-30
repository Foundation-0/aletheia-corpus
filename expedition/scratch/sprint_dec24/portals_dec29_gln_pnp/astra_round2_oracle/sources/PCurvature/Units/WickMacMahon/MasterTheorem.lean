import PCurvature.Units.WickMacMahon.NewtonIdentities
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace PCurvatureTheory.Diag.Wick
open Matrix MvPolynomial Finset Action
open scoped Nat
variable {S κ : Type*} [CommRing S] [Fintype κ] {k : ℕ}

def moment (m : κ ⊕ κ →₀ ℕ) : ℕ := ∏ a, if m (.inl a) = m (.inr a) then (m (.inl a))! else 0

def wick : MvPolynomial (κ ⊕ κ) S →ₗ[S] S := (basisMonomials _ S).constr S fun m => (moment m : S)

theorem wick_monomial (m : κ ⊕ κ →₀ ℕ) (c : S) : wick (monomial m c) = c * moment m := by
  have : monomial m c = c • basisMonomials _ S m := by simp [smul_monomial]
  rw [this, map_smul, wick, Module.Basis.constr_basis, smul_eq_mul]

theorem wick_C_mul (c : S) (f : MvPolynomial (κ ⊕ κ) S) : wick (C c * f) = c * wick f := by
  rw [C_mul', map_smul, smul_eq_mul]

theorem wick_one : wick (1 : MvPolynomial (κ ⊕ κ) S) = 1 := by
  simpa [moment] using wick_monomial (0 : κ ⊕ κ →₀ ℕ) (1 : S)

theorem wick_X_mul (a : κ) (f : MvPolynomial (κ ⊕ κ) S) : wick (X (.inl a) * f) = wick (pderiv (.inr a) f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]
  | monomial m c =>
    rw [X, monomial_mul_monomial, pderiv_monomial, wick_monomial, wick_monomial, one_mul, mul_assoc, ← Nat.cast_mul]
    congr 2
    simp only [moment, ← mul_prod_erase univ _ (mem_univ a), ← mul_assoc]
    congr 1
    · simp [add_comm 1, Nat.factorial_succ]; grind
    · exact prod_congr rfl fun b hb => by simp [(ne_of_mem_erase hb).symm]

def form (L : Matrix κ κ S) : MvPolynomial (κ ⊕ κ) S := ∑ a, ∑ b, C (L a b) * (X (.inl b) * X (.inr a))

def moments (L : Matrix κ κ S) (n : ℕ) : Matrix κ κ S := .of fun a b => wick (X (.inl a) * X (.inr b) * form L ^ n)

theorem moments_eq [DecidableEq κ] (L : Matrix κ κ S) (n : ℕ) : moments L n = (n : S) • (L * moments L (n - 1)) + wick (form L ^ n) • 1 := by
  ext a b
  have h : pderiv (.inr a) (form L) = ∑ c, C (L a c) * X (.inl c) := by simp [form, pderiv_X, Pi.single_apply]
  have : pderiv (.inr a) (X (.inr b) * form L ^ n) =
      C (n : S) * ∑ c, C (L a c) * (X (.inl c) * X (.inr b) * form L ^ (n - 1)) + C ((1 : Matrix κ κ S) a b) * form L ^ n := by
    rw [pderiv_mul, pderiv_pow, h, add_comm]
    congr 1
    · simp only [mul_sum, map_natCast]; exact sum_congr rfl fun _ _ => by ring
    · by_cases h : a = b <;> simp [pderiv_X, h, Matrix.one_apply]
  rw [moments, of_apply, mul_assoc, wick_X_mul, this]
  simp only [map_add, map_sum, wick_C_mul]
  simp [mul_apply, moments, mul_comm (wick _)]

theorem trace_moments (L : Matrix κ κ S) (n : ℕ) : (L * moments L n).trace = wick (form L ^ (n + 1)) := by
  rw [pow_succ']; nth_rw 1 [form]
  simp [trace, mul_apply, moments, sum_mul, mul_assoc, wick_C_mul]

variable [Algebra ℚ S]

theorem master (L : Matrix (Fin (k + 1)) (Fin (k + 1)) S) (n : ℕ) :
    wick (form L ^ n) = n ! * (rem L (k + n)).coeff k ∧ moments L n = (n ! : S) • grad L (k + n + 1) := by
  induction n with
  | zero => rw [moments_eq]; simp [grad, rem_small L le_rfl, wick_one]
  | succ n ih =>
    have : wick (form L ^ (n + 1)) = (n + 1)! * (rem L (k + n + 1)).coeff k := by
      rw [← trace_moments, ih.2, Matrix.mul_smul, trace_smul, newton, Nat.factorial_succ, smul_eq_mul]; push_cast; ring
    refine ⟨this, ?_⟩
    rw [moments_eq, this, Nat.add_sub_cancel, ih.2, grad.eq_2 L (k + (n + 1))]
    simp [Nat.factorial_succ, smul_smul, add_assoc]

theorem top_eq (L : Matrix (Fin (k + 1)) (Fin (k + 1)) S) (n : ℕ) : (rem L (k + n)).coeff k = (n ! : ℚ)⁻¹ • wick (form L ^ n) := by
  rw [(master L n).1, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]

theorem wick_mem {J : Type*} [Fintype J] (f : J → MvPolynomial (κ ⊕ κ) S) (N : Submodule ℚ (J → S))
    (h : ∀ x : κ ⊕ κ → ℚ, (fun j => eval (fun i => algebraMap ℚ S (x i)) (f j)) ∈ N) : (fun j => wick (f j)) ∈ N := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, ∀ j, f j = ∑ m ∈ T, monomial m ((f j).coeff m) := ⟨univ.biUnion fun j => (f j).support, fun j =>
    (f j).as_sum.trans (sum_subset (subset_biUnion_of_mem (fun j => (f j).support) (mem_univ j)) (by simp))⟩
  have key (m) (hm : m ∈ T) : (fun j => (f j).coeff m) ∈ N := by
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N _).1 fun u hu => ?_
    have : ∑ m ∈ T, monomial m (u fun j => (f j).coeff m) = 0 := MvPolynomial.funext fun x => by
      rw [map_zero, ← (N.mem_dualAnnihilator u).1 hu _ (h x), map_sum]
      simp only [eval_monomial, mul_comm (u _)]
      simp only [← smul_eq_mul, ← u.map_smul, ← map_sum]
      congr 1; ext j
      rw [hT j]
      simp [eval_monomial, Algebra.smul_def, mul_comm]
    simpa [coeff_sum, coeff_monomial, hm] using congrArg (·.coeff m) this
  convert N.sum_mem fun m hm => nsmul_mem (key m hm) (moment m) using 1
  ext j
  rw [hT j]
  simp [wick_monomial, mul_comm]

theorem moments_mem (L : Matrix κ κ S) (n : ℕ) : (wick (form L ^ n), (n : S) • moments L (n - 1)) ∈ rankOne L := by
  let F : (Option (κ × κ) → S) →ₗ[ℚ] S × Matrix κ κ S :=
    { toFun y := (y none, (n : S) • .of fun a b => y (some (a, b)))
      map_add' _ _ := by ext <;> simp [mul_add]
      map_smul' _ _ := by ext <;> simp }
  let f (o : Option (κ × κ)) := o.elim (form L ^ n) fun z => X (.inl z.1) * X (.inr z.2) * form L ^ (n - 1)
  suffices (fun j => wick (f j)) ∈ (rankOne L).comap F from this
  refine wick_mem f _ fun x => Submodule.mem_comap.2 (Submodule.subset_span ?_)
  refine ⟨n, x ∘ .inl, x ∘ .inr, ?_⟩
  have : ((vecMulVec (x ∘ .inl) (x ∘ .inr)).map (algebraMap ℚ S) * L).trace = eval (fun i => algebraMap ℚ S (x i)) (form L) := by
    rw [trace_mul_comm]; simp [trace, mul_apply, form, vecMulVec_apply]
  simp only [this]
  ext <;> simp [F, f, vecMulVec_apply]
  ring

end PCurvatureTheory.Diag.Wick
