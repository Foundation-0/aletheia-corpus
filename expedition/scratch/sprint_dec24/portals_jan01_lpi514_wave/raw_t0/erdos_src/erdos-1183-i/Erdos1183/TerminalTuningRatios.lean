import Erdos1183.TerminalTuning
import Erdos1183.TerminalRecursion
import Erdos1183.TerminalOpening

/-! Exact estimates for the fixed order cutoff, the refinement
height, and the reserved dyadic gap. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {R : Tuning} {n u w l a b : ℕ}

theorem twice_floor (hb : 0 < b) (hs : b ≤ a) : a ≤ b*(2*(a/b)) :=
  (Nat.lt_mul_div_succ a hb).le.trans (Nat.mul_le_mul_left _ (by
    have := Nat.div_pos hs hb;omega))

namespace Large
variable (h : R.Large n u w l)
include h

theorem flat_size : u^64 ≤ Nat.log 2 n/R.A :=
  h.slow.trans ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) w).trans h.enough)

theorem floor : u ≤ Nat.log 2 n/R.A :=
  (Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) _).trans h.flat_size

theorem approx : Nat.log 2 n ≤ R.A*(2*(Nat.log 2 n/R.A)) :=
  twice_floor R.threshold (h.A.trans (h.floor.trans (Nat.div_le_self _ _)))

theorem gap : 2*(R.B*Nat.log 2 n) ≤ (Nat.log 2 n/R.A/8+1)*2^R.C := by
  have ht : 32*R.A*R.B ≤ R.C :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 32 ≤ 8192))).trans R.room
  calc
    _ ≤ 2*(R.B*(R.A*(2*(8*(Nat.log 2 n/R.A/8+1))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (h.approx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))))
    _ = (Nat.log 2 n/R.A/8+1)*(32*R.A*R.B) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (ht.trans Nat.lt_two_pow_self.le)

theorem height : R.Q*R.Q ≤ Nat.log 2 n/R.A/R.H := by
  apply (Nat.le_div_iff_mul_le R.height_pos).mpr
  exact (Nat.mul_le_mul (Nat.mul_le_mul h.Q h.Q) h.H).trans
    ((le_of_eq (by ring : u*u*u = u^3)).trans
      ((Nat.pow_le_pow_right h.pos (by decide : 3 ≤ 64)).trans h.flat_size))

theorem need : initialNeed R.Q (u^6) (Nat.log 2 n/R.A/R.H) ≤ 2*(Nat.log 2 n/R.A) := by
  let t := Nat.log 2 n/R.A
  have hi : R.Q*R.Q*u^6 ≤ t :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul h.Q h.Q)).trans
      ((le_of_eq (by ring : u*u*u^6 = u^8)).trans
        ((Nat.pow_le_pow_right h.pos (by decide : 8 ≤ 64)).trans h.flat_size))
  have hq : 2^R.Q * 2 ≤ R.H := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : Terminal.need (t/R.H) R.Q ≤ t := by
    rw [Terminal.need,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hq).trans (Nat.mul_div_le _ _)
  exact (Nat.add_le_add hi hh).trans (by rw [← two_mul])

theorem slope : 2*((64*u+1)*(32*(64*u))*(20*R.Q*(64*u))) ≤ u^6 := by
  calc
    _ ≤ 2*((128*u)*(32*(64*u))*(20*u*(64*u))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (by have := h.pos;omega)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.Q)))
    _ = 671088640*u^4 := by ring
    _ ≤ u*u^4 := Nat.mul_le_mul_right _ (le_trans (by decide) h.big)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right h.pos (by decide)

end Large
end
end Erdos1183.Terminal.Run.Recipe.Tuning
