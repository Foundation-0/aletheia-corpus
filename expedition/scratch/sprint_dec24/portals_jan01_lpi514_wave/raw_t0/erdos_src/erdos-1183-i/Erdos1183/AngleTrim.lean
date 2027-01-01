import Erdos1183.AngleThin

/-! A short initial segment of either row may be excluded before
choosing the physical witness. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}

open Erdos1183.Terminal
variable {U : Frame ι M key} {u v : RunRow} {j : ℕ}


variable {a b c w n : ℕ}

def early (key : ℤ → β) (u : RunRow) (j c : ℕ) :=
  (range c).image fun t => key (point u j t)

theorem early_card (key : ℤ → β) (u : RunRow) (j c : ℕ) :
    (early key u j c).card ≤ c := card_image_le.trans_eq (card_range _)

theorem sites_union (u v : RunRow) (j : ℕ) :
    (u.sites j ∪ v.sites j).card = (u.sites 0 ∪ v.sites 0).card := by
  have eq (u : RunRow) : u.sites j = (u.sites 0).image (· + j) := by
    ext z
    simp only [RunRow.mem_sites,mem_image]
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,⟨_,ht,rfl⟩,by omega⟩
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨t,ht,by omega⟩
  rw [eq u,eq v,← image_union,card_image_of_injective _ (add_left_injective j)]

theorem trim_union
    (h1 : (u.sites j).card ≤ (letters key u j).card + a)
    (h2 : (v.sites j).card ≤ (letters key v j).card + b)
    (hh : ∀ t ≤ u.gaps, c ≤ t → ∀ i ≤ v.gaps, c ≤ i →
      key (point u j t) = key (point v j i) → point u j t = point v j i) :
    (u.sites 0 ∪ v.sites 0).card ≤ (letters key u j ∪ letters key v j).card+a+b+2*c := by
  let V := (u.sites j ∩ v.sites j).image (fun x : ℕ => key (x:ℤ))
  have hi : letters key u j ∩ letters key v j ⊆
      V ∪ (early key u j c ∪ early key v j c) := by
    rw [letters_eq,letters_eq]
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hx
    obtain ⟨y,hy,hf⟩ := mem_image.mp hy
    obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hx
    obtain ⟨i,ha,rfl⟩ := RunRow.mem_sites.mp hy
    rw [mem_union,mem_union]
    rcases lt_or_ge t c with ht'|ht'
    · exact Or.inr (Or.inl (mem_image.mpr ⟨t,mem_range.mpr ht',he⟩))
    rcases lt_or_ge i c with ha'|ha'
    · exact Or.inr (Or.inr (mem_image.mpr ⟨i,mem_range.mpr ha',hf⟩))
    have h := hh t ht ht' i ha ha' (he.trans hf.symm)
    exact Or.inl (mem_image.mpr ⟨point u j t,mem_inter.mpr ⟨site_mem ht,
      h.symm ▸ site_mem ha⟩,he⟩)
  have hb := (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le ((card_union_le _ _).trans
      (Nat.add_le_add (early_card ..) (early_card ..)))))
  have := card_union_add_card_inter (u.sites j) (v.sites j)
  have := card_union_add_card_inter (letters key u j) (letters key v j)
  rw [← sites_union u v j]
  omega

end
end Erdos1183.Angle
