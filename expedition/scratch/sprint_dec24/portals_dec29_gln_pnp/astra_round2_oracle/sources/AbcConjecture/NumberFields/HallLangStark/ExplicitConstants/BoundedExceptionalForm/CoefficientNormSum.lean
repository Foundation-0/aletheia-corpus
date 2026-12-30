module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Statements.CoefficientNorm

@[expose] public section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open MvPolynomial

private lemma coeffNorm_eq_sum_of_subset {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffNorm P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold coeffNorm
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem coeffNormAdd : CoeffNormAdd := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [coeffNorm_eq_sum_of_subset (P + Q) (MvPolynomial.support_add),
    coeffNorm_eq_sum_of_subset P hP, coeffNorm_eq_sum_of_subset Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
