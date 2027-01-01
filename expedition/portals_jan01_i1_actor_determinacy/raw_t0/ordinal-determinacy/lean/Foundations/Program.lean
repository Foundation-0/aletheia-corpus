import Foundations.Instructions

/-! A name is an ordinal set coding a leaf or an instruction and
four child names. A certificate consists of evaluated rows. No
truth predicate for the full model is used. -/
namespace UniversalDet.Foundations.Names
noncomputable section
open ZFSet Search.Code OrdinalDefinition Join
variable {ι : Type} {M C F H G T x y : Z}

def Args (M H t a b : Z) :=
  ∃ i ∈ M, ∃ j ∈ M, Split M t i j ∧ pair i a ∈ H ∧ pair j b ∈ H

def Apply (M H t x : Z) :=
  ∃ u ∈ M, ∃ p ∈ M, Split M t u p ∧
    ∃ r ∈ M, ∃ s ∈ M, Split M p r s ∧
    ∃ a ∈ M, ∃ b ∈ M, ∃ c ∈ M, ∃ d ∈ M,
      Args M H r a b ∧ Args M H s c d ∧ only (action u) M a b c d x

def Line (M C F H T x : Z) :=
  ∃ k ∈ M, ∃ t ∈ M, Split M T k t ∧
    ((Numeral 0 k ∧ x = t) ∨ (Numeral 1 k ∧ x = C) ∨ (Numeral 2 k ∧ x = F) ∨
      (Numeral 3 k ∧ Apply M H t x))

def Valid (M C F H : Z) :=
  ∀ T ∈ M, ∀ x ∈ M, pair T x ∈ H → Line M C F H T x

def Eval (M C F T x : Z) :=
  ∃ H ∈ M, Valid M C F H ∧ pair T x ∈ H

theorem args_code (h t a b : ι) :
    Expressible (fun M v => Args M (v h) (v t) (v a) (v b)) := by
  unfold Args
  iterate 2 apply Expressible.bound
  apply Expressible.conj (split_code _ _ _)
  firstOrder

theorem apply_code (h t x : ι) :
    Expressible (fun M v => Apply M (v h) (v t) (v x)) := by
  unfold Apply
  iterate 2
    iterate 2 apply Expressible.bound
    apply Expressible.conj (split_code _ _ _)
  iterate 4 apply Expressible.bound
  iterate 2 apply Expressible.conj (args_code _ _ _ _)
  apply only_action

theorem line_code (c f h t x : ι) :
    Expressible (fun M v => Line M (v c) (v f) (v h) (v t) (v x)) := by
  unfold Line
  iterate 2 apply Expressible.bound
  apply Expressible.conj (split_code _ _ _)
  iterate 3
    apply Expressible.disj
    · apply Expressible.conj (numeral_code _ _)
      firstOrder
  apply Expressible.conj (numeral_code _ _)
  apply apply_code

theorem eval_code (c f t x : ι) :
    Expressible (fun M v => Eval M (v c) (v f) (v t) (v x)) := by
  unfold Eval Valid
  apply Expressible.bound
  apply Expressible.conj
  · iterate 2 apply Expressible.univ
    apply Expressible.impl
    · firstOrder
    apply line_code
  firstOrder

theorem Args.mono {t a b : Z} (r : Args M H t a b) (l : H ⊆ G) : Args M G t a b := by
  obtain ⟨_,i,_,j,s,h,k⟩ := r
  exact ⟨_,i,_,j,s,l h,l k⟩

theorem Apply.mono (r : Apply M H T x) (l : H ⊆ G) : Apply M G T x := by
  obtain ⟨_,u,_,p,s,_,i,_,j,k,_,a,_,b,_,c,_,d,v,w,t⟩ := r
  exact ⟨_,u,_,p,s,_,i,_,j,k,_,a,_,b,_,c,_,d,v.mono l,w.mono l,t⟩

theorem Line.mono (r : Line M C F H T x) (l : H ⊆ G) : Line M C F G T x := by
  obtain ⟨_,k,_,t,s,h⟩ := r
  exact ⟨_,k,_,t,s,h.imp_right (Or.imp_right (Or.imp_right (And.imp_right (fun a => a.mono l))))⟩

theorem Valid.union (r : Valid M C F H) (s : Valid M C F G) : Valid M C F (H ∪ G) := by
  intro T ht x hx e
  rcases mem_union.mp e with a|a
  · exact (r _ ht _ hx a).mono (fun _ k => mem_union.mpr (.inl k))
  exact (s _ ht _ hx a).mono (fun _ k => mem_union.mpr (.inr k))

theorem Valid.add (v : Valid M C F H) (r : Line M C F H T x) :
    Valid M C F (insert (pair T x) H) := by
  intro U hu y hy e
  rcases mem_insert_iff.mp e with k|k
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    exact r.mono (fun _ h => mem_insert_of_mem _ h)
  exact (v U hu y hy k).mono (fun _ h => mem_insert_of_mem _ h)

end
end UniversalDet.Foundations.Names
