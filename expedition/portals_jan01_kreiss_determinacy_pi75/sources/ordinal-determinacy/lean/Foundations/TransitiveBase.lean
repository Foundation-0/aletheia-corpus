import Foundations.StageTruth

/-! For a family of sets of ordinals there is an explicit finite
expression for the transitive closure of its singleton. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code.Listing
variable {M X C d x : Z} {ι : Type}

def base (C : Z) := insert C (C ∪ (⋃₀ C ∪ ⋃₀ ⋃₀ C))

def Base (M C X : Z) :=
  ∀ x ∈ M, x ∈ X ↔ x = C ∨ x ∈ C ∨ (∃ S ∈ C, x ∈ S) ∨ ∃ S ∈ C, ∃ a ∈ S, x ∈ a

theorem code_base (c x : ι) : Expressible (fun M v => Base M (v c) (v x)) := by
  unfold Base
  firstOrder

theorem mem_base : x ∈ base C ↔
    x = C ∨ x ∈ C ∨ (∃ S ∈ C, x ∈ S) ∨ ∃ S ∈ C, ∃ a ∈ S, x ∈ a := by
  rw [base,mem_insert_iff,mem_union,mem_union,mem_sUnion,mem_sUnion]
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨a,h,k⟩
    obtain ⟨S,s,l⟩ := mem_sUnion.mp h
    exact ⟨_,s,_,l,k⟩
  rintro ⟨S,s,a,l,k⟩
  exact ⟨_,mem_sUnion_of_mem l s,k⟩

theorem base_in (m : ModelsZF M) (hc : C ∈ M) : base C ∈ M :=
  m.adjoin hc (m.un hc (m.un (m.union _ hc) (m.union _ (m.union _ hc))))

theorem base_iff (m : ModelsZF M) (hc : C ∈ M) (hx : X ∈ M) :
    Base M C X ↔ X = base C := by
  constructor
  · intro k
    ext z
    exact ⟨fun h => mem_base.mpr ((k _ (m.trans _ hx h)).mp h),
      fun h => (k _ (m.trans _ (base_in m hc) h)).mpr (mem_base.mp h)⟩
  rintro rfl z _
  exact mem_base

theorem least (h : X.IsTransitive) (hc : C ∈ X) : base C ⊆ X := by
  intro x k
  rcases mem_base.mp k with rfl|a|⟨_,a,b⟩|⟨_,a,_,b,c⟩
  · exact hc
  · exact h _ hc a
  · exact h _ (h _ hc a) b
  exact h _ (h _ (h _ hc a) b) c

theorem base_trans (M d : Z) : (base (sets M d)).IsTransitive := by
  intro y hy z hz
  apply mem_base.mpr
  rcases mem_base.mp hy with rfl|a|⟨S,a,b⟩|⟨S,a,i,b,c⟩
  · exact .inr (.inl hz)
  · exact .inr (.inr (.inl ⟨_,a,hz⟩))
  · exact .inr (.inr (.inr ⟨_,a,_,b,hz⟩))
  have o := ordinal_iff.mp ((mem_sets.mp a).2.1 i b)
  exact .inr (.inr (.inr ⟨_,a,_,b,o.isTransitive _ c hz⟩))

end
end UniversalDet.Foundations.Berkeley
