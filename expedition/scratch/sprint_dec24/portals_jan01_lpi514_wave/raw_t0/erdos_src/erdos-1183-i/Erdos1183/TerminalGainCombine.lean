import Erdos1183.TerminalGainSeparate

/-! A finite family of individually separable directions can all
be separated by one integral quadratic. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

namespace Form

def combine (Q R : Form) (m : ℤ) : Form :=
  ⟨Q.A+m*R.A,Q.B+m*R.B,Q.C+m*R.C,Q.D+m*R.D,Q.E+m*R.E⟩

theorem combine_pure (Q R : Form) (m x y : ℤ) :
    (Q.combine R m).pure x y = Q.pure x y + m*R.pure x y := by
  unfold pure combine
  dsimp
  ring

theorem combine_val (Q R : Form) (m x y : ℤ) :
    (Q.combine R m).val x y = Q.val x y + m*R.val x y := by
  unfold val
  rw [combine_pure]
  unfold combine
  dsimp
  ring

def charge (Q : Form) (e : Line) := Q.pure (direction e).1 (direction e).2

end Form

variable {ok : Line → Prop} {W : Finset Line}

theorem together (hh : ∀ e ∈ W, ∃ Q, ConstantOn ok Q ∧ Q.charge e ≠ 0) :
    ∃ Q, ConstantOn ok Q ∧ ∀ e ∈ W, Q.charge e ≠ 0 := by
  induction W using Finset.induction with
  | empty =>
    exact ⟨⟨0,0,0,0,0⟩,by simp [ConstantOn,Form.val,Form.pure],by simp⟩
  | @insert a S ha ih =>
    obtain ⟨Q,hq,hQ⟩ := ih fun e he => hh e (mem_insert_of_mem he)
    obtain ⟨R,hr,hR⟩ := hh a (mem_insert_self _ _)
    let m := (∑ e ∈ insert a S, |Q.charge e|) + 1
    refine ⟨Q.combine R m,?_,?_⟩
    · intro e he
      rw [Form.combine_val,Form.combine_val,hq e he,hr e he]
    intro e he
    unfold Form.charge
    rw [Form.combine_pure]
    change Q.charge e + m * R.charge e ≠ 0
    by_cases hz : R.charge e = 0
    · rw [hz,mul_zero,add_zero]
      rcases mem_insert.mp he with rfl|he
      · exact False.elim (hR hz)
      exact hQ e he
    have hm : |Q.charge e| < m := Int.lt_add_one_iff.mpr
      (single_le_sum (f := fun p => |Q.charge p|) (fun p _ => abs_nonneg _) he)
    have hn : 1 ≤ |R.charge e| := by
      have := abs_pos.mpr hz
      omega
    intro hu
    have hb := le_mul_of_one_le_right (abs_nonneg m) hn
    have hx := congrArg (fun z : ℤ => |z|) (eq_neg_of_add_eq_zero_left hu)
    simp only [abs_neg,abs_mul] at hx
    exact hm.not_ge ((le_abs_self m).trans (hb.trans_eq hx.symm))

end Erdos1183.Terminal.Conic
