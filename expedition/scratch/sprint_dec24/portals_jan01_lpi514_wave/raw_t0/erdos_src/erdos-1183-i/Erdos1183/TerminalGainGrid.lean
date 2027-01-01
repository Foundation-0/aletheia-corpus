import Erdos1183.TerminalGainSheet

/-! A short horizontal progression gives disjoint vertical columns.
A deficient column supplies a repeated physical symbol. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ : Type*} {s : ℕ} {key : ℤ → γ}
variable {a x d i j t u : ℕ}

theorem site_injective (hx : 0 < x) (hd : 2*x < d) (hi : i ≤ 2) (hj : j ≤ 2)
    (he : a+i*x+t*d = a+j*x+u*d) : i = j ∧ t = u := by
  have h₁ := Nat.mul_le_mul_right x hi
  have h₂ := Nat.mul_le_mul_right x hj
  have ht : t = u := by
    rcases lt_trichotomy t u with h|h|h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · exact h
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  subst u
  exact ⟨Nat.eq_of_mul_eq_mul_right hx (by omega),rfl⟩

theorem short_disjoint (hx : 0 < x) (hd : 2*x < d) (hij : i < j) (hj : j ≤ 2) :
    Disjoint (column a x d s i) (column a x d s j) := by
  refine disjoint_left.mpr ?_
  intro y hi hj'
  obtain ⟨t,-,ht⟩ := mem_row.mp hi
  obtain ⟨u,-,hu⟩ := mem_row.mp hj'
  exact hij.ne (site_injective hx hd (hij.le.trans hj) hj (ht.trans hu.symm)).1

theorem symbol_mem (ht : t ≤ s) :
    key ((a+i*x+t*d:ℕ):ℤ) ∈ symbols key a x d s i :=
  mem_image.mpr ⟨_,mem_row.mpr ⟨_,ht,rfl⟩,rfl⟩

theorem symbol_cap (hd : 0 < d) :
    (symbols key a x d s i).card ≤ s+1 := by
  unfold symbols column
  exact card_image_le.trans_eq (row_card hd)

theorem vertical_alias (hd : 0 < d) (hi : i ≤ s)
    (hl : (symbols key a x d s i).card < s+1) :
    ∃ e, (grid a x d).Match s key e ∧
      (grid a x d).site e.1 ≠ (grid a x d).site e.2 ∧
      e.1.1 = e.2.1 ∧ e.1.2 ≠ e.2.2 := by
  let f (t : ℕ) := key ((a+i*x+t*d:ℕ):ℤ)
  have hf : ∀ t ∈ range (s+1), f t ∈ symbols key a x d s i :=
    fun _ ht => symbol_mem (Nat.le_of_lt_succ (mem_range.mp ht))
  rw [← card_range (s+1)] at hl
  obtain ⟨t,ht,u,hu,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hl hf
  have hb {j : ℕ} (hj : j ∈ range (s+1)) : Bounded s (i,j) := by
    have := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [Bounded,hi,this]
  refine ⟨((i,t),(i,u)),⟨hb ht,hb hu,?_⟩,?_,rfl,Int.ofNat_injective.ne hn⟩
  · simpa only [grid_site] using (show key ((a+i*x+t*d:ℕ):ℤ) =
      key ((a+i*x+u*d:ℕ):ℤ) from he)
  · simp only [grid_site]
    exact Int.ofNat_injective.ne (fun h =>
      hn (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)))

end Erdos1183.Terminal.Conic
