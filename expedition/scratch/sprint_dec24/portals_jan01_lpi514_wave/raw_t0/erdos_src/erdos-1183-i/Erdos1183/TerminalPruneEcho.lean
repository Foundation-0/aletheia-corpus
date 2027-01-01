import Erdos1183.TerminalPruneRows
import Erdos1183.WordDrift

/-! Repeated fair keys force a geometric echo at the primary step,
so their possible centres occupy a short prescribed list. -/

namespace Erdos1183.Terminal.Run
open Finset Word
open scoped Classical
noncomputable section

variable {β : Type*} {G : ℤ → β} {U : Layout} {v : RunRow}
variable {a l i H j M N Z : ℕ} {J : Finset ℕ}

def deficient (G : ℤ → β) (v : RunRow) (j : ℕ) :=
  keyCount G (v.sites j) < v.gaps+1

theorem deficient.repetition (h : deficient G v j) :
    ∃ r t : ℕ, r < t ∧ t ≤ v.gaps ∧
      G ((v.base+j+t*v.step:ℕ):ℤ) = G ((v.base+j+r*v.step:ℕ):ℤ) := by
  let f (r : ℕ) := G ((v.base+j+r*v.step:ℕ):ℤ)
  have hm : ∀ r ∈ range (v.gaps+1), f r ∈ (v.sites j).image fun x : ℕ => G x :=
    fun _ hr => mem_image.mpr ⟨_,RunRow.mem_sites.mpr
      ⟨_,Nat.le_of_lt_succ (mem_range.mp hr),rfl⟩,rfl⟩
  unfold deficient keyCount at h
  rw [← card_range (v.gaps+1)] at h
  obtain ⟨r,hr,t,ht,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h hm
  rcases lt_or_gt_of_ne hn with hh|hh
  · exact ⟨r,t,hh,Nat.le_of_lt_succ (mem_range.mp ht),he.symm⟩
  exact ⟨t,r,hh,Nat.le_of_lt_succ (mem_range.mp hr),he⟩

theorem deficient.echo (h : deficient (U.plus H a l) v j) (hl : l ≤ i+1) :
    U.echoes H a i v.gaps ((v.base+j:ℕ):ℤ) v.step := by
  obtain ⟨r,t,hrt,ht,he⟩ := h.repetition
  have hh := (Layout.key_eq (U := U) (H := H) (a := a) (b := l) (e := 0)).mp he
  refine ⟨r,t,hrt,ht,?_⟩
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add]
  exact Layout.key_eq.mpr (hh.mono le_rfl hl le_rfl)

theorem deficient_list (h : U.Moving H i v.gaps) (ha : a ≤ i) (hl : l ≤ i+1)
    (hd : U.Band i v.step) (hz : U.P i ≠ 1 → (U.slot i).Rare Z)
    (hn : v.step ≤ N) (hM : M ≤ N) (hj : ∀ j ∈ J, j ≤ M)
    (he : ∀ j ∈ J, deficient (U.plus H a l) v j) :
    J.card*Z ≤ (v.gaps+1)^2*((16+56*v.gaps)*N) := by
  let f (j : ℕ) := ((v.base+j:ℕ):ℤ)
  have hs : ∀ x ∈ J.image f, ∀ y ∈ J.image f, |x-y| ≤ (N:ℤ) := by
    intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    rw [abs_le]
    have := hj r hr
    have := hj t ht
    unfold f
    omega
  have hr := h.repeats_rare ha hd hz (show (v.step:ℤ) ≤ (N:ℤ) by exact_mod_cast hn)
    hs (fun _ hx => by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (he j hj).echo hl)
  rw [card_image_of_injective _ (show Function.Injective f by intro x y h;unfold f at h;omega)] at hr
  exact_mod_cast hr

end
end Erdos1183.Terminal.Run
