import Erdos1183.CleanJointState
import Erdos1183.CleanFreshFee

/-! At an epoch with distinct slow labels, the last trial alone
pays for any deterministic colour pattern at the given bit rate. -/

namespace Erdos1183.World.Scan
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open scoped Classical
noncomputable section

variable {P : World} {S Y : Finset ℕ} {t C H J N B L x n i k d : ℕ}
    {v : Kit H} {w : ℕ → Bool} {b : Bool}

theorem site_saving (hj : P.B < J) :
    (2:ℝ)/2^J ≤ finalRate (budget J) J / 2 - 1/(4*2^J) := by
  have hv := (P.ready _ hj).scale J le_rfl (2^J)
    (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide))
  have he : (4096:ℝ) ≤ budget J * (J:ℝ)^8 :=
    (le_trans (by linarith only [hv.one]) hv.mass).trans
      (le_mul_of_one_le_right hv.pos.le (one_le_pow₀ hv.one))
  unfold finalRate
  field_simp
  linarith only [he]

theorem site_bits (z : P.State S C (t+1)) (hf : Solvent P.B)
    (hj : P.B < J) (ht : J < P.day (t+1)) (he : epoch P.B J = J)
    (hs : Y ⊆ S) (hw : Set.InjOn (P.phase.slow J) ↑Y)
    (hd : 2^J*d ≤ 2*Y.card) :
    z.law.P {a | ∀ x ∈ Y, (z.read a).output P (P.day t) x = w x} * 2^d ≤ 1 := by
  have hl := joint_state z hf hj ht (w := w) hs (empty_subset _)
    (by simp) hw he.symm ((horizon_ge J).trans (Nat.le_succ _))
  simp only [card_empty,pow_zero,mul_one,tsub_zero] at hl
  refine (mul_le_mul hl (pow_two_exp d) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  have hd' : (d:ℝ) ≤ 2/2^J*(Y.card:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hd
  linarith only [hd', mul_le_mul_of_nonneg_right (site_saving hj) (Nat.cast_nonneg (α := ℝ) Y.card)]

theorem site_quote (z : P.State S C (t+1)) (hf : Solvent P.B) (hz : P.shift = 0)
    (hi : P.B < i) (ht : i < P.day (t+1))
    (hs : Y ⊆ S)
    (hw : Set.InjOn (fun x : ℕ => P.book.W P.top (exacted (epoch P.B i)) x) ↑Y)
    (hd : 2^i*d ≤ 2*Y.card) :
    z.law.P {a | ∀ x ∈ Y, (z.read a).output P (P.day t) x = w x} * 2^d ≤ 1 := by
  refine site_bits z hf (epoch_gt P.B i) ((epoch_le hi).trans_lt ht)
    (epoch_idem _ _) hs ?_ ((Nat.mul_le_mul_right d
      (Nat.pow_le_pow_right (by decide) (epoch_le hi))).trans hd)
  intro x hx y hy hxy
  apply hw hx hy
  change P.book.W P.top (exacted (epoch P.B (epoch P.B i))) (P.shift+x) =
    P.book.W P.top (exacted (epoch P.B (epoch P.B i))) (P.shift+y) at hxy
  rwa [epoch_idem,hz,zero_add,zero_add] at hxy

end
end Erdos1183.World.Scan
