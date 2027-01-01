import Erdos1183.TreeRivals
import Erdos1183.TreeKitMenu
import Erdos1183.GrowthGeometry

/-! Convert the terminal angular frame to the common remote payment
at the same slot. The choice of the gap parameter in the terminal
frame is irrelevant to a slow match. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run Remote Growth Growth.Design Word Slot
open scoped Classical BigOperators
noncomputable section

variable {H m e i M Z x y N : ℕ} {v : Kit H} {P : Recipe}

def broadY (v : Kit H) (m e : ℕ) (i : ↥(v.book.hidden m e)) := scaleY i.val

theorem slow_slot (T : v.book.Ready m e M Z) (i : ↥(v.book.hidden m e))
    (h : Slow (T.frame.data i) (broadY v m e i) N (reading x y)) :
    Slow (openChannel v (Layout.mem_hidden.mp i.property).2.2) (scaleY i) N (reading x y) := by
  have hn := (Layout.mem_hidden.mp i.property).2.2
  have hu := (v.hidden_iff _).mp hn
  refine ⟨(open_reads v hn).alias h.agree h.clear,?_⟩
  have hs := h.step
  change ((N:ℤ)+v.book.D i)*|(reading x y).drift (v.book.D i)
    (radix (v.pane i).p) (phaseNum (v.pane i).b)| ≤
      (v.book.D i:ℤ)*(scaleY i*(v.pane i).B) at hs
  rw [v.opened hu] at hs
  exact hs

theorem angular_budget (H : P.Valid) : 128*P.F^128*P.F^3 ≤ P.F^200 := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (le_trans (by decide : 128 ≤ 256) H.bits))).trans ?_
  rw [show P.F*P.F^128*P.F^3 = P.F^132 by ring]
  exact P.power (by decide)

theorem broad_scale (i : ℕ) : mag i*mag i+1 ≤ scaleY i := by
  have he : 2 ≤ Design.size i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (stretch_pos i)
  have ht : mag i ≤ Design.size i := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  have hh : (Design.size i)^2 < (Design.size i)^8 :=
    pow_lt_pow_right₀ (by omega) (by decide)
  exact (Nat.succ_le_succ (Nat.mul_le_mul ht ht)).trans
    ((show Design.size i*Design.size i+1 ≤ seed i by simpa only [seed,sq] using Nat.succ_le_of_lt hh).trans
      (Nat.le_self_pow (by decide) _))

theorem reserve_ready (T : v.book.Ready m e M Z) (h : P.Valid)
    (hm : P.F^200 ≤ M) (hu : Reach e M) (hz : Reach e Z) :
    Reserve T.frame (broadY v m e) (P.F^3) (P.F^128) := by
  have hb := (angular_budget h).trans hm
  refine ⟨Nat.pow_pos P.positive,Nat.pow_pos P.positive,by exact_mod_cast hb,?_⟩
  intro i
  have hd := (Layout.mem_hidden.mp i.property).2.1
  have h₂ : 128*P.F^128*P.F^3*Z + 1 ≤ scaleY i :=
    (Nat.succ_le_succ (Nat.mul_le_mul (hb.trans (hu.later hd))
      (hz.later hd))).trans (broad_scale i)
  change 128*((P.F^128:ℕ):ℤ)*((P.F^3:ℕ):ℤ)*(Z:ℤ)+1 ≤ (scaleY i:ℤ)
  exact_mod_cast h₂

end
end Erdos1183.Tree.Compare


