import Erdos1183.TreeChannel
import Erdos1183.TreeSignalPoint
import Erdos1183.TerminalRelayTree

/-! All active angular witnesses are also seen by a fixed channel
depending only on the physical slot. In particular their displacement
scale fits the fixed threshold. -/

namespace Erdos1183.Tree.Sweep
open Finset Terminal.Giant Remote Growth Growth.Design Word Slot
open scoped Classical BigOperators
noncomputable section

variable {H m e M Z J K T x y d z w : ℕ} {v : Kit H}
    {a : Erdos1183.Angle.Pair} {L : ℤ} {V : Erdos1183.Angle.Channel L}

theorem below_cut (h : V.Seen d a) : d ≤ Threshold.cutoff V := by
  have hp := V.control.mpos
  have hd : (0:ℤ) ≤ d := by positivity
  have h₁ : 2*L ≤ 3*L^2 := by nlinarith only [hp]
  have h₂ := (mul_le_mul h₁ (le_add_of_nonneg_right (Int.natCast_nonneg V.D)) hd
    (by positivity)).trans (h.extent.le.trans (Threshold.fits V).2)
  exact_mod_cast le_of_mul_le_mul_left h₂ (by positivity : 0 < 2*L)

theorem static_seen (t : v.book.Ready m e M Z) (i : ↥(v.book.hidden m e))
    (hz : Z ≤ mag i) (h : (t.frame.data i).Seen d a) :
    (openChannel v (Layout.mem_hidden.mp i.property).2.2).Seen d a := by
  have hi := (v.hidden_iff _).mp (Layout.mem_hidden.mp i.property).2.2
  let W := openChannel v (Layout.mem_hidden.mp i.property).2.2
  refine ⟨?_,?_,?_,h.pos,h.scale⟩
  · have hh := h.agree
    change joint (v.pane i).b (v.pane i).L (v.pane i).B (a.v/(v.book.D i:ℤ)) =
      joint (v.pane i).b (v.pane i).L (v.pane i).B (a.u/(v.book.D i:ℤ)) ∧
      Erdos1183.Angle.Gaps.Still (v.book.D i) (radix (v.pane i).p) (v.book.R i) a at hh
    rw [v.opened hi] at hh
    exact hh
  · intro hb
    have hs := h.small
    change ((d:ℤ)+v.book.D i)*|a.drift (v.book.D i)
      (radix (v.pane i).p) (phaseNum (v.pane i).b)| ≤
      (v.book.D i:ℤ)*((Z:ℤ)*(v.pane i).B) at hs
    rw [v.opened hi] at hs
    exact hb.2.not_ge (hs.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show (Z:ℤ) ≤ (mag i:ℤ) by exact_mod_cast hz) W.control.bpos.le)
      (Int.natCast_nonneg W.D)))
  · have hh := h.move
    change (v.book.D i:ℤ)*a.p (v.book.D i) (radix (v.pane i).p) ≠ 0 at hh
    rw [v.opened hi] at hh
    exact hh

theorem static_match (t : v.book.Ready m e M Z) (i : ↥(v.book.hidden m e))
    (hz : Z ≤ mag i) (hj : J ≤ K) (h : Match (t.frame.data i) J T x y) :
    let V := openChannel v (Layout.mem_hidden.mp i.property).2.2
    Match V K (Threshold.cutoff V) x y := by
  obtain ⟨d,_,z,w,hh,hx,hy⟩ := h
  have ht := static_seen t i hz hh
  have hu := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (J:ℤ) ≤ K) (Int.natCast_nonneg d)
  exact ⟨d,below_cut ht,z,w,ht,hx.trans hu,hy.trans hu⟩

end
end Erdos1183.Tree.Sweep

