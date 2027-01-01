import Erdos1183.WordTwice

/-! A deterministic witness for a large deficit in main labels.
The cost depends only on the number of refined pairs and the number
of main labels among their later endpoints. -/
namespace Erdos1183.Auxiliary
open Finset
open scoped Classical
noncomputable section

variable {B C : Type*} [DecidableEq B] [DecidableEq C]
    {s t : Finset ℕ} {b c d e : ℕ} {F : ℕ → B} {G : ℕ → C}


def dup (s : Finset ℕ) (F : ℕ → B) :=
  s.filter fun j => ∃ k ∈ s, k < j ∧ F j = F k

theorem dup_sub (s : Finset ℕ) (F : ℕ → B) : dup s F ⊆ s := filter_subset .. 

theorem first_inj (s : Finset ℕ) (F : ℕ → B) : Set.InjOn F ↑(s \ dup s F) := by
  intro i hi j hj he
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact (hj' (mem_filter.mpr ⟨hj,_,hi,h,he.symm⟩)).elim
  · exact h
  · exact (hi' (mem_filter.mpr ⟨hi,_,hj,h,he⟩)).elim

theorem deficit (s : Finset ℕ) (F : ℕ → B) :
    s.card ≤ (s.image F).card + (dup s F).card := by
  have hc := card_le_card (image_mono (f := F) (sdiff_subset (s := s) (t := dup s F)))
  rw [card_image_of_injOn (first_inj ..),card_sdiff_of_subset (dup_sub ..)] at hc
  omega

theorem dup_inj (h : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i < j → j < k →
      G i = G j → G j = G k → False) : Set.InjOn G ↑(dup s G) := by
  have hn (i : ℕ) (hi : i ∈ dup s G) (j : ℕ) (hj : j ∈ dup s G) (he : G i = G j) :
      ¬ i < j := by
    obtain ⟨hi,k,hk,hki,he'⟩ := mem_filter.mp hi
    intro hij
    exact h _ hk _ hi _ (dup_sub s G hj) hki hij he'.symm he
  intro i hi j hj he
  exact le_antisymm (le_of_not_gt (hn _ hj _ hi he.symm)) (le_of_not_gt (hn _ hi _ hj he))

theorem compress (ht : t ⊆ s)
    (hr : ∀ i ∈ s, ∀ j ∈ s, G i = G j → F i = F j) :
    (s.image F).card + (t.image G).card ≤ (s.image G).card + (t.image F).card := by
  let Z := s.filter fun x => F x ∉ t.image F
  have hc : (s.image F).card ≤ (Z.image F).card + (t.image F).card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    by_cases hn : F x ∈ t.image F
    · exact mem_union_right _ hn
    exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hn⟩))
  have hu : Z.image G ⊆ s.image G \ t.image G := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_image_of_mem _ hx,?_⟩
    intro hv
    obtain ⟨z,hz,he⟩ := mem_image.mp hv
    exact hn (mem_image.mpr ⟨z,hz,hr z (ht hz) x hx he⟩)
  have he : (Z.image F).card ≤ (Z.image G).card := by
    apply Erdos1183.Row.Few.card
    exact (Erdos1183.Row.few_iff.mpr (show (Z.image G).card ≤ (Z.image G).card from le_rfl)).of_fibers
      (fun x hx y hy => hr _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1)
  have hv := card_le_card hu
  have hw := image_mono (f := G) ht
  rw [card_sdiff_of_subset hw] at hv
  have := card_le_card hw
  omega

theorem saved (he : (s.image F).card+d ≤ s.card)
    (hr : ∀ i ∈ s, ∀ j ∈ s, G i = G j → F i = F j)
    (hi : Set.InjOn G ↑(dup s G)) (hc : ((dup s G).image F).card ≤ c) :
    2*(s.image F).card + d ≤ 2*(s.image G).card + c := by
  have hh := compress (dup_sub s G) hr
  rw [card_image_of_injOn hi] at hh
  have := deficit s G
  omega

end
end Erdos1183.Auxiliary
