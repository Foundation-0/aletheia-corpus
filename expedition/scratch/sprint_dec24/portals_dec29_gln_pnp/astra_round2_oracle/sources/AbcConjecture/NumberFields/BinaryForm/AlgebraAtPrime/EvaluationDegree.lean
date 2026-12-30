module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace EvalDegree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem mem_dLe_of_le {γ γ' : ℝ} (h : γ ≤ γ') {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω γ) :
    Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem prod_pow_mem_dLe {σ : Type} (s : Finset σ) (f : σ → O K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ weightedDegreeLE p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ weightedDegreeLE p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dLe_pow (p := p) (ω := ω) (γ := 0) (Q := (0 : O K dep)) (zero_mem _) 0
  | insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.sum_insert hv]
    exact dLe_mul (dLe_pow (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem varDegree_constDepth {n m : ℕ} (v : Var (constDepth n (m + 1))) : dv p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [dv]
  simp only [constDepth]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem deg_constDepth {n m : ℕ} (a : Mon (constDepth n (m + 1))) :
    deg p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, varDegree_constDepth]

end EvalDegree

open EvalDegree in
theorem evalDegree : EvalDegree := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (mem_dLe_of_le ?_ (prod_pow_mem_dLe a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * deg p 1 a := by
        rw [deg_constDepth, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (mem_dLe.1 hQ a ha) hΛ

end AbcNumberFields.BinaryForm.AlgebraAtPrime
