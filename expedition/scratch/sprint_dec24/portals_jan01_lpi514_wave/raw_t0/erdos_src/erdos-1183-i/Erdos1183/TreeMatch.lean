import Erdos1183.TreeNamed

/-! A deficit in distinct letters on the union of two internally
injective progressions forces two distinct-site cross matches at
one slot. The two pairs may use either orientation. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal
open scoped Classical BigOperators

variable {α β γ ι : Type*} [PartialOrder α] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ]
    {P : Node α} {wt : α → ℕ} {Q h b u k j r : ℕ} {v w : RunRow}
    {A B : Finset ℕ} {I : Finset ι} {G : ℕ → β} {W : ℕ → γ}

def deficit (G : ℕ → β) (v : RunRow) (j : ℕ) :=
  v.gaps + 1 - ((v.sites j).image G).card

theorem Named.clear (hv : Named P wt Q h b u k v) :
    deficit G v j = 0 ↔ Set.InjOn G ↑(v.sites j) := by
  unfold deficit
  rw [← hv.size j,Nat.sub_eq_zero_iff_le,← card_image_iff]
  exact ⟨(le_antisymm card_image_le ·), fun he => he.ge⟩

omit [DecidableEq β] [DecidableEq γ] in
theorem refined (hr : ∀ x y, W x = W y → G x = G y)
    (hg : Set.InjOn G ↑A) : Set.InjOn W ↑A :=
  fun x hx y hy h => hg hx hy (hr x y h)

def distinctLetters (W : ℕ → γ) (A B : Finset ℕ) :=
  (A.image W ∩ B.image W) \ (A ∩ B).image W

theorem distinct_count (ha : Set.InjOn W ↑A) (hb : Set.InjOn W ↑B) :
    A.card+B.card ≤ (A.image W ∪ B.image W).card +
      (A ∩ B).card+(distinctLetters W A B).card := by
  have hu := card_union_add_card_inter (A.image W) (B.image W)
  rw [card_image_iff.mpr ha,card_image_iff.mpr hb] at hu
  have hl := le_card_sdiff ((A ∩ B).image W) (A.image W ∩ B.image W)
  have hh : ((A ∩ B).image W).card ≤ (A ∩ B).card := card_image_le
  unfold distinctLetters
  omega

theorem twice {met : ι → ℕ → ℕ → Prop} (hc : I.card < (distinctLetters W A B).card)
    (hm : ∀ x ∈ A, ∀ y ∈ B, x ≠ y → W x = W y → ∃ i ∈ I, met i x y) :
    ∃ i ∈ I, ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ A, ∃ t ∈ B,
      x ≠ z ∧ y ≠ t ∧ x ≠ y ∧ z ≠ t ∧ met i x y ∧ met i z t := by
  have hh : ∀ c ∈ distinctLetters W A B, ∃ i ∈ I, ∃ x ∈ A, ∃ y ∈ B,
      x ≠ y ∧ W x = c ∧ W y = c ∧ met i x y := by
    intro c hc
    obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hc
    obtain ⟨ha,hb⟩ := mem_inter.mp h₀
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    have hn : x ≠ y := fun h => h₁ (mem_image_of_mem _ (mem_inter.mpr ⟨hx,h.symm ▸ hy⟩))
    obtain ⟨i,hi,hm⟩ := hm x hx y hy hn he.symm
    exact ⟨i,hi,x,hx,y,hy,hn,rfl,he,hm⟩
  obtain ⟨c,hc'⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hc)
  obtain ⟨i,hi,_⟩ := hh c hc'
  let _ : Nonempty ι := ⟨i⟩
  choose! f hf hk using hh
  obtain ⟨c₁,h₁,c₂,h₂,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  obtain ⟨x,hx,y,hy,hxy,h₃,h₄,h₅⟩ := hk c₁ h₁
  obtain ⟨z,hz,t,ht,hzt,h₆,h₇,h₈⟩ := hk c₂ h₂
  exact ⟨_,hf _ h₁,x,hx,y,hy,z,hz,t,ht,
    fun h => hn (h₃.symm.trans ((congrArg W h).trans h₆)),
    fun h => hn (h₄.symm.trans ((congrArg W h).trans h₇)),hxy,hzt,h₅,he.symm ▸ h₈⟩


def ManyLetters (W : ℕ → γ) (v w : RunRow) (j : ℕ) :=
  13*(v.gaps+1) ≤ 10*((v.sites j).image W ∪ (w.sites j).image W).card

theorem Coupled.repeat_slot (hp : Coupled P wt Q h b u k v w)
    {met : ι → ℕ → ℕ → Prop}
    (hu : k ≤ u+r) (hc : 10*(r+I.card+2) ≤ k)
    (hr : ∀ x y, W x = W y → G x = G y)
    (hv : deficit G v j = 0) (hw : deficit G w j = 0)
    (hf : ¬ManyLetters W v w j)
    (hm : ∀ x ∈ v.sites j, ∀ y ∈ w.sites j, x ≠ y → W x = W y → ∃ i ∈ I, met i x y) :
    ∃ i ∈ I, ∃ x ∈ v.sites j, ∃ y ∈ w.sites j, ∃ z ∈ v.sites j, ∃ t ∈ w.sites j,
      x ≠ z ∧ y ≠ t ∧ x ≠ y ∧ z ≠ t ∧ met i x y ∧ met i z t := by
  have ht := distinct_count (refined hr (hp.first.clear.mp hv)) (refined hr (hp.second.clear.mp hw))
  rw [hp.first.size,hp.second.size] at ht
  apply twice _ hm
  have h₁ := hp.first.2.1
  have h₂ := hp.second.1
  have h₃ := hp.small j
  unfold ManyLetters at hf
  omega

end Erdos1183.Tree.Incoming


