import Erdos1183.TerminalGridCover

/-! Every grid of many distinct physical sites exposes proportionally
many symbols at any earlier height that supports the small conic
test. The later key may be an arbitrary refinement. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N : ℕ} {M : ℤ} {key : ℤ → γ}
variable {a x d K : ℕ}

theorem grid_sites (H : Broad s N M) (U : Frame ι M key) (hd : 0 < d)
    (hs : 2^32*(K+1)^9 ≤ s) :
    (rectangle a x d K (s/2)).card ≤
      32*((rectangle a x d K (s/2)).image fun y : ℕ => key y).card := by
  obtain ⟨D,hD,hn,hdj,hsize⟩ := covered_columns a x d K (s/2)
  have hc : D.card ≤ K+1 := (card_le_card hD).trans_eq (card_range _)
  have hK : K ≤ s := le_trans (Nat.le_succ K) <|
    (Nat.le_self_pow (by decide : (9:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans hs)
  have hr := Nat.div_le_self s 2
  let L := symbols key a x d (s/2)
  let k := arcStep D.card
  have hk : 0 < k := arcStep_pos (card_pos.mpr hn)
  have ht : ∀ i ∈ D, ∀ j ∈ D, ∀ l ∈ D, i < j → j < l →
      (L i ∩ L j ∩ L l).card ≤ 4*budgetArc s k := by
    intro i hi j hj l hl hij hjl
    exact triples H U hk hij hjl
      ((Nat.le_of_lt_succ (mem_range.mp (hD hl))).trans hK) hr
      (hdj hi hj hij.ne) (hdj hi hl (hij.trans hjl).ne) (hdj hj hl hjl.ne)
  have hl : ∀ i ∈ D, (s/2+2)/2 ≤ (L i).card := by
    intro i _
    have := row_count (a := a+i*x) H U hd hr
    unfold L symbols column
    omega
  have hv := incidence ht hl
  have hv' : 32*(D.card^4*(4*budgetArc s k)) ≤ D.card*s :=
    packing (card_pos.mpr hn) ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 9)).trans hs)
  have hm : D.card*s ≤ 4*(D.card*((s/2+2)/2)) := by
    rw [mul_left_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hs' : 4 ≤ s := le_trans (by decide : 4 ≤ 2^32)
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))).trans hs)
  have hh : (rectangle a x d K (s/2)).card ≤ 2*(D.card*s) := by
    rw [mul_left_comm 2]
    exact hsize.trans (Nat.mul_le_mul_left _ (by omega))
  have hu : D.biUnion L ⊆ (rectangle a x d K (s/2)).image fun y : ℕ => key y := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨i,hD hi,hy⟩,rfl⟩
  have := card_le_card hu
  omega

end Erdos1183.Terminal.Conic
