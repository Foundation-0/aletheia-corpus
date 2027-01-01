import Erdos1183.AuxGap

/-! The witness can be chosen as a function of the main word alone,
including when the same actual row is represented in several ways. -/
namespace Erdos1183.Auxiliary
open Finset
open scoped Classical
noncomputable section

variable {B C : Type*} [DecidableEq B] [DecidableEq C]
    {s t : Finset ℕ} {b c d e : ℕ} {F : ℕ → B} {G : ℕ → C}


theorem restricted {i : ℕ} (h : i ∈ dup s F) : ∃ j ∈ s, F i = F j ∧ j ∉ dup s F := by
  let S := s.filter (fun j => F i = F j)
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨dup_sub s F h,rfl⟩⟩
  have hu := mem_filter.mp (min'_mem _ hn)
  refine ⟨S.min' hn,hu.1,hu.2,?_⟩
  intro he
  obtain ⟨_,j,hj,hmin,hh⟩ := mem_filter.mp he
  exact hmin.not_ge (min'_le _ j (mem_filter.mpr ⟨hj,hu.2.trans hh⟩))

structure Witness (s t : Finset ℕ) (F : ℕ → B) (b : ℕ) : Prop where
  sub : t ⊆ s
  size : t.card ≤ 2*b
  gain : (t.image F).card + b ≤ t.card

theorem witness (h : (s.image F).card + b ≤ s.card) : ∃ t, Witness s t F b := by
  have hv := deficit s F
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (s := dup s F) (n := b) (by omega)
  choose! f hf hfg hfn using (show ∀ i ∈ A, ∃ j ∈ s, F i = F j ∧ j ∉ dup s F from
    fun i hi => restricted (hA hi))
  have hf' : A.image f ⊆ s := image_subset_iff.mpr hf
  have he : Disjoint A (A.image f) := by
    apply disjoint_left.mpr
    intro i hi hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact hfn _ hj (hA hi)
  have hc : (A ∪ A.image f).image F ⊆ (A.image f).image F := by
    rw [image_union,union_subset_iff]
    exact ⟨image_subset_iff.mpr (fun i hi => mem_image.mpr
      ⟨f i,mem_image_of_mem _ hi,(hfg _ hi).symm⟩),Subset.rfl⟩
  have hk : (A.image f).card ≤ A.card := card_image_le
  have ht := card_union_of_disjoint he
  have hn := (card_le_card hc).trans card_image_le
  exact ⟨_,union_subset (hA.trans (dup_sub ..)) hf',by omega,by omega⟩

def pick (s : Finset ℕ) (F : ℕ → B) (b : ℕ) :=
  if h : (s.image F).card + b ≤ s.card then (witness h).choose else ∅

theorem picked (h : (s.image F).card + b ≤ s.card) : Witness s (pick s F b) F b := by
  rw [pick,dite_eq_left h]; exact (witness h).choose_spec

end
end Erdos1183.Auxiliary
