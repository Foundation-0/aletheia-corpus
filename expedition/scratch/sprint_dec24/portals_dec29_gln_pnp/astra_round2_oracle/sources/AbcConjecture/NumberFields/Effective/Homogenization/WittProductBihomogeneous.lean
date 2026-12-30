import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

noncomputable section
namespace AbcNumberFields.E.Homog
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def wittWeight (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem isWeightedHomogeneous_C_mul_pow {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ) (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem isWeightedHomogeneous_wittSum {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i)) (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWeightedHomogeneous_C_mul_pow p w (f i) e i n hi' (hf i hi')

theorem isWeightedHomogeneous_rename_wittPolynomial (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (wittWeight p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := isWeightedHomogeneous_wittSum p (wittWeight p b) (fun i => X (c, i)) (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (wittWeight p b) (c, i) using 1
      simp only [wittWeight]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem wittMul_isWeightedHomogeneous (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (wittWeight p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hprop : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hprop
  have hA := isWeightedHomogeneous_rename_wittPolynomial p b 0 n
  have hB := isWeightedHomogeneous_rename_wittPolynomial p b 1 n
  have hAB : IsWeightedHomogeneous (wittWeight p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n)) (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (wittWeight p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWeightedHomogeneous_C_mul_pow p (wittWeight p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (wittWeight p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n) (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← hprop]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem wMulBihom : WittMulBihomogeneous := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have hv : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j hv
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := wittMul_isWeightedHomogeneous p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • wittWeight p b x) (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [wittWeight, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end AbcNumberFields.E.Homog
