import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace LowSumDegree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem dLe_of_le {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans hγ

theorem deg_single_constDepth (m : ℕ) (v : Var (constDepth 2 (m + 1))) (k : ℕ) :
    deg p 1 (Finsupp.single v k) = k * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [deg, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, dv]
  congr 1
  simp only [constDepth, pow_succ]
  field_simp

theorem ev_monomial_mem (m : ℕ) (x : Pt p (Fin 2) (O K dep)) (Λ : ℝ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightedDegreeLE p dep K ω (Λ * p ^ j / p ^ m)) (a : Mon (constDepth 2 (m + 1))) :
    ev K (constDepth 2 (m + 1)) x (monomial a 1) ∈ weightedDegreeLE p dep K ω (Λ * deg p 1 a) := by
  induction a using Finsupp.induction with
  | zero =>
    have h := dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω 0)) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    rw [monomial_zero', C_1, map_one, deg, map_zero, mul_zero]
    exact h
  | single_add v k a _ _ ih =>
    have hv : ev K (constDepth 2 (m + 1)) x (X v) ∈ weightedDegreeLE p dep K ω (Λ * p ^ v.1.2 / p ^ m) := by
      rw [ev, aeval_X]
      exact hx _ _ (Nat.lt_succ_iff.1 v.2)
    have h := dLe_mul (dLe_pow hv k) ih
    rw [← mul_one (1 : K), ← monomial_mul_monomial, ← X_pow_eq_monomial, map_mul, map_pow]
    rw [deg_add, deg_single_constDepth]
    refine dLe_of_le (le_of_eq ?_) h
    ring

theorem ev_mem (m : ℕ) (x : Pt p (Fin 2) (O K dep)) (Λ δ : ℝ) (hΛ : 0 ≤ Λ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightedDegreeLE p dep K ω (Λ * p ^ j / p ^ m)) (Q : O K (constDepth 2 (m + 1)))
    (hQ : Q ∈ weightedDegreeLE p _ K 1 δ) : ev K (constDepth 2 (m + 1)) x Q ∈ weightedDegreeLE p dep K ω (Λ * δ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _
    (dLe_of_le (mul_le_mul_of_nonneg_left (mem_dLe.1 hQ a ha) hΛ) (ev_monomial_mem m x Λ hx a))

end LowSumDegree

open LowSumDegree in
theorem lowSumDegree : LowSumDegree := by
  intro p _ K _ ι dep m ω P x e Λ D' hΛ _ hxe hP
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := dLe_mul
    (ev_mem m x Λ _ hΛ (fun i j hj => (hxe i j hj).1) _ (D_dLe I hP))
    (ev_mem m e Λ _ hΛ (fun i j hj => (hxe i j hj).2) (monomial I 1)
      (mem_dLe.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]))
  rw [← mul_add, sub_add_cancel] at h
  exact h

end AbcNumberFields.BinaryForm.AlgebraAtPrime
