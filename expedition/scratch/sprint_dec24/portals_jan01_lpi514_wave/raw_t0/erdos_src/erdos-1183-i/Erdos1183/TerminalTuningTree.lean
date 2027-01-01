import Erdos1183.TerminalTuningValid
import Erdos1183.TreeNative
import Erdos1183.TreeNoRemote

/-! Room for the carried stop, including the loss parameter in the
two remote terms. The padded rectangle cap may be exponential in u. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning.Large
open _root_.Erdos1183.Tree
open scoped Classical
noncomputable section

variable {R : Tuning} {n u w l K E B t : ℕ}
variable (h : R.Large n u w l)
include h

theorem room (hb : B ≤ u) (hk : K ≤ 2^u) (he : E ≤ u) :
    2*(Remote.activeBound B n*K)+1+2^E ≤ (R.atSize n u w l).q := by
  have hh : B*Nat.log 2 n*K ≤ 2^(u+u+u) := by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hb.trans Nat.lt_two_pow_self.le) h.visible.le) hk
  have hc : 2^E ≤ 2^(u+u+u) := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 1 ≤ 2^(u+u+u) := Nat.pow_pos (by decide)
  have hs : 2^(3+(u+u+u)) ≤ 2^(8*u) :=
    Nat.pow_le_pow_right (by decide) (by have := h.pos;omega)
  refine le_trans ?_ hs
  rw [pow_add]
  unfold Remote.activeBound
  rw [mul_assoc 2 (B*Nat.log 2 n)]
  omega

theorem loss_cost (he : E ≤ u) :
    Within u (Remote.lossAt R.Q E (u^6) (u^7)) 50 := by
  have hu : 2 ≤ u := le_trans (by decide) h.big
  have hg : E+2 ≤ u^2 :=
    (show E+2 ≤ 2*u by omega).trans (by rw [sq]; exact Nat.mul_le_mul_right _ hu)
  have hp : u^7 ≤ u^10 := Nat.pow_le_pow_right h.pos (by decide)
  obtain ⟨ha,hb⟩ := Within.cost (le_trans (by decide) h.big) h.Q hg hp
  have hv : Within u (E+2) 2 := hg
  have hh := hv.add hb hu
  have ht := (Within.unit (le_trans (by decide : 12 ≤ 2^32) h.big)).mul
    ((ha.add hh hu).add (Within.unit (le_trans (by decide : 8 ≤ 2^32) h.big)) hu)
  have hs := ht.add (Within.unit (by omega : 1 ≤ u)) hu
  exact ht.add (hs.mul ht) hu

theorem loss (he : E ≤ u) :
    Remote.lossAt R.Q E (u^6) (u^7) ≤ w :=
  (h.loss_cost he).small h.pos (by decide) h.slow

theorem many (hp : 0 < t) (ht : t ≤ u) (he : E ≤ u) (hb : Remote.limit B n ≤ u) :
    10*(Remote.lossAt R.Q E (u^6) (u^7)+Remote.limit B n+2) ≤ Nat.log 2 n/t := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  have hu : 2 ≤ u := le_trans (by decide) h.big
  have hh := ((h.loss_cost he).add (Within.unit hb) hu).add (Within.unit hu) hu
  have hs := (Within.unit (le_trans (by decide : 10 ≤ 2^32) h.big)).mul hh
  exact ((hs.mul (Within.unit ht)).small h.pos (by decide) h.slow).trans
    ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _).trans h.width)

end
end Erdos1183.Terminal.Run.Recipe.Tuning.Large
