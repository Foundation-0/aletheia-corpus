import Erdos1183.TreeFund
import Erdos1183.TreeRoots

/-! Split immediate primitive requests into a short menu shared
across all proposed children and a residual menu at each full
address. In the short part each named test is charged only once. -/

namespace Erdos1183.Tree.Catalogue
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {β κ Ω ι : Type*} {B k : ℕ}
    {C : Catalogue β κ Ω ι} {F : Profile B}
    {p : β → ℝ} {quick : Address → Finset β}

structure Funded (C : Catalogue β κ Ω ι) (F : Profile B)
    (p : β → ℝ) (quick : Address → Finset β) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  cheap : ∀ v, Valid F v → (∑ x ∈ quick v, p x) ≤ 1/8
  full : ∀ v, Valid F v → ∀ u ∈ children F v,
    (∑ x ∈ C.tests u \ quick v, p x) ≤ reserve F u / 2

theorem Funded.direct (h : C.Funded F p quick) (v : Address) :
    (∑ x ∈ (C.system F).direct v, p x) ≤ 1/4 := by
  by_cases hv : Valid F v
  · let D := fun u => C.tests u \ quick v
    have hs : (C.system F).direct v ⊆ quick v ∪ (children F v).biUnion D := by
      intro x hx
      obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
      by_cases hq : x ∈ quick v
      · exact mem_union_left _ hq
      exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨hx,hq⟩⟩)
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h.nonneg _)).trans ?_
    refine (Words.sum_union_bound h.nonneg _ _).trans ?_
    have h₁ := (Words.sum_biUnion_bound h.nonneg (children F v) D).trans
      (sum_le_sum (h.full v hv))
    simp only [div_eq_mul_inv,← sum_mul] at h₁
    rw [← div_eq_mul_inv] at h₁
    linarith only [h.cheap v hv,h₁,full_bill F v]
  · change (∑ x ∈ (children F v).biUnion C.tests, p x) ≤ 1/4
    simp [children,hv]

theorem Funded.costs (h : C.Funded F p quick) :
    (C.system F).toMenu.Costs p (reserve F) := by
  refine ⟨h.nonneg,reserve_nn F,?_⟩
  intro v
  by_cases hv : Valid F v
  · have he : reserve F v = 1 / 2^(arity F v.n) := ite_eq_left hv.1
    rw [he]
    change ((∑ x ∈ (C.system F).direct v, p x) + ∑ u ∈ children F v, reserve F u)^
      (arity F v.n) ≤ 1 / 2^(arity F v.n)
    rw [show (1:ℝ) / 2^(arity F v.n) = (1/2)^(arity F v.n) by rw [div_pow,one_pow]]
    exact pow_le_pow_left₀
      (add_nonneg (sum_nonneg fun _ _ => h.nonneg _) (sum_nonneg fun _ _ => reserve_nn _ _))
      (by linarith only [h.direct v,full_bill F v]) _
  · change ((∑ x ∈ (children F v).biUnion C.tests, p x) + ∑ u ∈ children F v, reserve F u)^
      (arity F v.n) ≤ reserve F v
    simp only [children,ite_eq_right hv,biUnion_empty,sum_empty,zero_add,zero_pow (arity_pos _ _).ne']
    exact reserve_nn _ _

end Erdos1183.Tree.Catalogue


