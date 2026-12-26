import Conjectures.Asides.Xkcd2529Crossings
import Conjectures.Asides.Xkcd2529Risk

/-! # Bernoulli sampling, as a finite sum over subsets -/

namespace MarbleWalk.Drawing
open Finset
open scoped Classical
noncomputable section

def wt (p : ℝ) (S U : Finset Pt) := p^U.card * (1-p)^(S \ U).card

variable {S T : Finset Pt} {E : Finset Edge}

theorem survives (p : ℝ) (h : T ⊆ S) :
    ∑ U ∈ S.powerset, wt p S U * bit (T ⊆ U) = p^T.card := by
  let g := fun a : Pt => if a ∈ T then 0 else 1-p
  have e : (∏ a ∈ S, (p + g a)) = p^T.card := by
    rw [← prod_sdiff h]
    have a : (∏ a ∈ S \ T, (p + g a)) = 1 := by
      exact prod_eq_one fun i hi => by simp [g,(mem_sdiff.mp hi).2]
    rw [a,one_mul,← prod_const]
    exact prod_congr rfl fun i hi => by simp [g,hi]
  rw [← e,prod_add (fun _ => p) g]
  refine sum_congr rfl fun U _ => ?_
  by_cases ht : T ⊆ U
  · rw [bit_true ht,mul_one,wt,prod_const]
    congr 1
    rw [← prod_const]
    exact prod_congr rfl fun a ha => by
      simp [g,show a ∉ T from fun hs => (mem_sdiff.mp ha).2 (ht hs)]
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp ht
  have a : ∏ i ∈ S \ U, g i = 0 :=
    prod_eq_zero (mem_sdiff.mpr ⟨h hx,hx'⟩) (by simp [g,hx])
  rw [bit_false ht,a,mul_zero,mul_zero]

theorem surviving_count {α : Type} (p : ℝ) (A : Finset α) (f : α → Finset Pt) (r : ℕ)
    (h : ∀ a ∈ A, f a ⊆ S ∧ (f a).card = r) :
    ∑ U ∈ S.powerset, wt p S U * ((A.filter fun a => f a ⊆ U).card:ℝ) =
      A.card * p^r := by
  simp_rw [← bit_sum,mul_sum]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun a ha => (survives p (h a ha).1).trans (by rw [(h a ha).2])

theorem singleton_count (S : Finset Pt) (p : ℝ) :
    ∑ U ∈ S.powerset, wt p S U * (U.card:ℝ) = S.card * p := by
  have e := surviving_count (S := S) p S (fun a => {a}) 1
    (fun a ha => ⟨singleton_subset_iff.mpr ha,card_singleton _⟩)
  rw [pow_one] at e
  apply Eq.trans _ e
  refine sum_congr rfl fun U hU => ?_
  have he : S.filter (fun a => ({a} : Finset Pt) ⊆ U) = U := by
    ext a
    rw [mem_filter,singleton_subset_iff,and_iff_right_of_imp (fun ha => mem_powerset.mp hU ha)]
  rw [he]

def endpoints (e : Edge) : Finset Pt := {e.a,e.b}

def four (d : Edge × Edge) := endpoints d.1 ∪ endpoints d.2

def keep (E : Finset Edge) (U : Finset Pt) := E.filter fun e => endpoints e ⊆ U

theorem cross_keep (E : Finset Edge) (U : Finset Pt) :
    crossings (keep E U) = (crossings E).filter fun d => four d ⊆ U := by
  ext d
  simp only [keep,mem_cross,mem_filter,four,union_subset_iff]
  tauto

theorem ends_ok {e : Edge} (he : Valid S e) : endpoints e ⊆ S ∧ (endpoints e).card = 2 := by
  have ne : e.a ≠ e.b := fun h => he.lt.ne (congrArg Prod.fst h)
  simp [endpoints,insert_subset_iff,he.left,he.right,ne]

theorem four_ok (h : ∀ e ∈ E, Valid S e) (d) (hd : d ∈ crossings E) :
    four d ⊆ S ∧ (four d).card = 4 := by
  obtain ⟨he,hf,c⟩ := mem_cross.mp hd
  obtain ⟨a,b,u,v⟩ := c.disjoint (h _ he) (h _ hf)
  obtain ⟨s₁,t₁⟩ := ends_ok (h _ he)
  obtain ⟨s₂,t₂⟩ := ends_ok (h _ hf)
  have hd' : Disjoint (endpoints d.1) (endpoints d.2) := by simp [endpoints,a.symm,b.symm,u.symm,v.symm]
  unfold four
  exact ⟨union_subset s₁ s₂,by rw [card_union_of_disjoint hd',t₁,t₂]⟩

end
end MarbleWalk.Drawing
