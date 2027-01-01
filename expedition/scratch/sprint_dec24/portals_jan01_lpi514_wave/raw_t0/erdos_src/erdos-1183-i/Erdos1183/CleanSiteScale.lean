import Erdos1183.TreeRectangleBill
import Erdos1183.CleanLidExact

/-! Distinguish all physical sites used in a local square, even
after enlarging the window by the entire d-th place value. -/

namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open scoped Classical
noncomputable section

variable {P : World} {S Y : Finset ℕ} {t C H J N B L x n i k d : ℕ}
    {v : Kit H} {w : ℕ → Bool} {b : Bool}

open Erdos1183.Tree Erdos1183.Tree.Compare.Clock

def squareTime (d : ℕ) := d^2/64

structure SquareStep (B d : ℕ) : Prop where
  large : 20 ≤ lg d
  active : B < squareTime d

theorem square_step (B : ℕ) : ∀ᶠ d in atTop, SquareStep B d := by
  filter_upwards [lg_large.eventually (eventually_ge_atTop 20),
    eventually_ge_atTop (64*(B+1))] with d hd hg
  have hs := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) d
  exact ⟨hd,by unfold squareTime; omega⟩

theorem SquareStep.positive (h : SquareStep B d) : 0 < d :=
  (show 0 < lg d by have := h.large; omega).trans_le (Nat.log_le_self ..)

theorem SquareStep.reaches (h : SquareStep B d) (hb : 100 ≤ B) :
    d+2 ≤ exacted (epoch B (squareTime d)) := by
  let J := epoch B (squareTime d)
  have hv : 100 ≤ J := hb.trans (epoch_gt _ _).le
  have he : d^2/64 < nextEpoch J := epoch_end _ _
  have hh := next_small hv
  have hm : 2^(lg d+lg d) ≤ 2^(7+(lg J+1)) := by
    rw [pow_add,pow_add,← sq]
    exact (Nat.pow_le_pow_left (lg_lo h.positive) _).trans <|
      (show d^2 ≤ 2^7*J by omega).trans (Nat.mul_le_mul_left _ (lg_hi J).le)
  have hl := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp hm
  have hd := h.large
  have hk : d+2 ≤ 2^(lg d+1+1) := by
    rw [pow_succ]
    have := lg_hi d
    omega
  exact hk.trans (Nat.pow_le_pow_right (by decide)
    (show lg d+1+1 ≤ 4*lg J/5 by omega))

theorem place_grow (v : Kit H) (hd : 0 < d) : 4*v.book.D d < v.book.D (d+2) := by
  have hp := Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := d)
  have hs : 2+(2^d+1) ≤ 2^(d+2) := by rw [pow_add]; omega
  refine lt_of_lt_of_le ?_ ((Nat.pow_le_pow_right (by decide) hs).trans
    (v.place (show 0 < d+2 by omega)).1)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_left (v.place hd).2 (by decide)

theorem place_local (v : Kit H) (hd : idx n+1 ≤ d) :
    n ≤ v.book.D d := by
  have hl : lg n+1 ≤ 2^d :=
    le_trans (show lg n+1 ≤ 2^(idx n+1) from lg_hi _) (Nat.pow_le_pow_right (by decide) hd)
  exact (lg_hi n).le.trans ((Nat.pow_le_pow_right (by decide) hl).trans
    (v.place (show 0 < d by omega)).1)

theorem SquareStep.distinct (h : SquareStep B d) (hb : 100 ≤ B)
    (v : Kit H) (m : ℕ)
    (hy : ∀ a ∈ Y, ∀ b ∈ Y, |(a:ℤ)-b| ≤ 4*(v.book.D d:ℤ)) :
    Set.InjOn (fun y : ℕ => v.book.W m (exacted (epoch B (squareTime d))) y) ↑Y := by
  intro a ha b hb' he
  have hh : (a:ℤ) = b := Lid.early_digits he (h.reaches hb)
    ((hy a ha b hb').trans_lt (by exact_mod_cast place_grow v h.positive))
  exact_mod_cast hh

end
end Erdos1183.World.Scan
