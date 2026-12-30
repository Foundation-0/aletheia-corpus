module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Statements.CoefficientNorm

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open MvPolynomial

namespace CoeffNormMul

private lemma coeffNorm_eq_sum_of_subset {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    coeffNorm P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold coeffNorm
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma coeffNorm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeffNorm_eq_sum_of_subset (P + Q) (MvPolynomial.support_add),
    coeffNorm_eq_sum_of_subset P hP, coeffNorm_eq_sum_of_subset Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma coeffNorm_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeffNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma coeffNorm_monomial_le {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    coeffNorm (monomial m c) ≤ c.natAbs := by
  classical
  unfold coeffNorm
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end CoeffNormMul

open CoeffNormMul in
theorem coeffNormMul : CoeffNormMul := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc coeffNorm (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, coeffNorm (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        coeffNorm_sum_le _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (coeffNorm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact coeffNorm_monomial_le _ _
    _ = coeffNorm P * coeffNorm Q := by
        rw [coeffNorm, coeffNorm, Finset.sum_mul_sum]

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
