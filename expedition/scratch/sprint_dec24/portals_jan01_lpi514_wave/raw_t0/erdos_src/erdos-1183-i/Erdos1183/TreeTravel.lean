import Erdos1183.TreeShelf

/-! On a row with step in the indicated physical band, a nonzero
coarse-key deficit forces a nontrivial alias at that band. -/

namespace Erdos1183.Tree.Remote
open Finset Erdos1183.Angle Terminal Terminal.Giant Incoming Row Slot Word
open scoped Classical BigOperators
noncomputable section

variable {M : ℤ} {V : Channel M} {U : Layout} {H e a i l j x y m n : ℕ}
    {v : RunRow}

theorem row_bounds (hx : x ∈ v.sites j) (hy : y ∈ v.sites j) (hxy : x ≠ y) :
    (v.step:ℤ) ≤ |(y:ℤ)-x| ∧ |(y:ℤ)-x| ≤ (v.gaps:ℤ)*v.step := by
  constructor
  · rcases lt_or_gt_of_ne hxy with he|he
    · have := row_gap hx hy he
      rw [abs_of_pos (by omega : (0:ℤ)<(y:ℤ)-x)]
      omega
    · have := row_gap hy hx he
      rw [abs_of_neg (by omega : (y:ℤ)-x<0)]
      omega
  · obtain ⟨u,hu,rfl⟩ := RunRow.mem_sites.mp hx
    obtain ⟨t,ht,rfl⟩ := RunRow.mem_sites.mp hy
    have h1 := Nat.mul_le_mul_right v.step hu
    have h2 := Nat.mul_le_mul_right v.step ht
    rw [abs_le]
    omega

structure Travel (U : Layout) (H a l e i m : ℕ) (v : RunRow) : Prop where
  move : U.Moving H i m
  low : a ≤ i
  fine : l ≤ i
  seen : e ≤ i
  size : v.gaps ≤ m
  step : U.Band i v.step

theorem Travel.detect (h : Travel U H a l e i m v)
    (hd : deficit (fun x : ℕ => U.plus H a l x) v j ≠ 0) :
    ∃ x ∈ v.sites j, ∃ y ∈ v.sites j, x ≠ y ∧
      U.fine i y = U.fine i x ∧ U.Alias i y x := by
  let G := fun x : ℕ => U.plus H a l x
  have hp : 0 < v.step := by exact_mod_cast h.step.pos
  have hc : ((v.sites j).image G).card < (v.sites j).card := by
    rw [RunRow.sites,row_card hp]
    exact Nat.lt_of_not_ge (fun hu => hd (Nat.sub_eq_zero_of_le hu))
  obtain ⟨x,hx,y,hy,hxy,he⟩ := exists_ne_map_eq_of_card_image_lt hc
  have ht := Layout.key_eq.mp he.symm
  have hf := ht.fine i h.low (by have := h.move.room;omega) h.fine
  have hg : U.V H a i y = U.V H a i x :=
    Layout.key_eq.mpr (ht.mono le_rfl (h.fine.trans (Nat.le_succ _)) le_rfl)
  obtain ⟨h₁,h₂⟩ := row_bounds hx hy hxy
  refine ⟨x,hx,y,hy,hxy,hf,h.move.detect h.low (h.step.low.trans h₁) ?_ hg⟩
  exact h₂.trans (mul_le_mul (by exact_mod_cast h.size) h.step.high.le (by positivity) (by positivity))


variable {T : Shelf U H e}

theorem Travel.hidden (h : Travel U H a l e i m v)
    (hd : deficit (fun x : ℕ => U.plus H a l x) v j ≠ 0) : i ∈ U.hidden H e := by
  obtain ⟨_,_,_,_,_,_,ha⟩ := h.detect hd
  exact Layout.mem_hidden.mpr ⟨by have := h.move.room;omega,h.seen,ha.active⟩

theorem Travel.single (h : Travel U H a l e i m v)
    (hi : i ∈ U.hidden H e) (hm : (v.gaps:ℤ) ≤ T.M i) (hj : j < n)
    (hd : deficit (fun x : ℕ => U.plus H a l x) v j ≠ 0)
    (hp : j ∉ phase (T.channel ⟨i,hi⟩) (T.Y i) n v) {d : ℕ} (hl : d ≤ T.loss i) :
    Incoming.single (T.slots n) v j d := by
  obtain ⟨x,hx,y,hy,hxy,hf,ha⟩ := h.detect hd
  have hv := (T.models ⟨i,hi⟩).alias hf ha.nonwrap
  refine ⟨i,?_,hl,x,hx,y,hy,hxy,hi,slow_of_out hj hx hy hv hp⟩
  change T.cutoff i ≤ _
  rw [T.cutoff_eq hi]
  exact hv.cutoff ((row_bounds hx hy hxy).2.trans
    (mul_le_mul_of_nonneg_right hm (Int.natCast_nonneg _)))

end
end Erdos1183.Tree.Remote


