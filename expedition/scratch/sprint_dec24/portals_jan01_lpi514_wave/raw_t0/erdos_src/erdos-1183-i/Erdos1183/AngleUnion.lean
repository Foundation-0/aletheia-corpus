import Erdos1183.AngleRows

/-! Compare the number of physical sites and the number of observed
letters in a translated pair of rows. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}

open Erdos1183.Terminal
variable {U : Frame ι M key} {u v : RunRow} {j : ℕ}


theorem letters_eq (key : ℤ → β) (u : RunRow) (j : ℕ) :
    letters key u j = (u.sites j).image (fun t : ℕ => key (t:ℤ)) := by
  unfold letters RunRow.sites row point
  rw [image_image]
  rfl

theorem site_mem {t : ℕ} (ht : t ≤ u.gaps) : point u j t ∈ u.sites j :=
  RunRow.mem_sites.mpr ⟨_,ht,rfl⟩

theorem overlap_union {a b c : ℕ}
    (hu : (u.gaps:ℤ) ≤ M) (hv : (v.gaps:ℤ) ≤ M) (hs : clear U u v j)
    (hm : u.gaps*u.step < (c+1)*v.step)
    (h1 : a ≤ (letters key u j).card)
    (h2 : b ≤ (letters key v j).card) :
    a+b ≤ (letters key u j ∪ letters key v j).card+2+c := by
  have hi := intersection hu hv hs
  have hh : (letters key u j ∩ letters key v j).card-2 < c+1 :=
    lt_of_mul_lt_mul_right (hi.trans_lt hm) (Nat.zero_le _)
  have := card_union_add_card_inter (letters key u j) (letters key v j)
  omega

theorem extra_union {a b : ℕ}
    (h1 : (u.sites j).card ≤ (letters key u j).card + a)
    (h2 : (v.sites j).card ≤ (letters key v j).card + b)
    (hh : ∀ x ∈ u.sites j, ∀ y ∈ v.sites j, key x = key y → x = y) :
    (u.sites j ∪ v.sites j).card ≤ (letters key u j ∪ letters key v j).card+a+b := by
  have hi : letters key u j ∩ letters key v j ⊆
      (u.sites j ∩ v.sites j).image (fun x : ℕ => key (x:ℤ)) := by
    rw [letters_eq,letters_eq]
    intro t ht
    obtain ⟨hx,hy⟩ := mem_inter.mp ht
    obtain ⟨x,hx,he⟩ := mem_image.mp hx
    obtain ⟨y,hy,hf⟩ := mem_image.mp hy
    have eq := hh x hx y hy (he.trans hf.symm)
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,eq.symm ▸ hy⟩,he⟩
  have hb := (card_le_card hi).trans card_image_le
  have := card_union_add_card_inter (u.sites j) (v.sites j)
  have := card_union_add_card_inter (letters key u j) (letters key v j)
  omega

end
end Erdos1183.Angle
