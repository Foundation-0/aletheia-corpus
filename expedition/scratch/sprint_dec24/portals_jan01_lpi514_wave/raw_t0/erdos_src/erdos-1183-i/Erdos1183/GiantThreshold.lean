import Erdos1183.GiantSignal

/-! Exact integer split between cases. The threshold is at least
the lower digit place, and at most that place times the radix. -/
namespace Erdos1183.Terminal.Giant
open Finset Angle
open scoped Classical
noncomputable section

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {M : ℤ}
variable {U : Frame ι M key} {d E W X N Z w z J L R Q : ℕ} {i : ι}

namespace Threshold
variable {V : Channel M} {n A : ℕ}

def Fits (V : Channel M) (n : ℕ) : Prop := V.D ≤ n ∧ V.size ≤ 2*M*n

theorem cap (V : Channel M) : Fits V (V.D * Slot.radix V.p) := by
  have hp := Slot.radix_pos V.control.prime
  refine ⟨Nat.le_mul_of_pos_right _ hp,?_⟩
  refine (show V.size ≤ ((V.D * Slot.radix V.p : ℕ):ℤ) by
    unfold Channel.size; exact_mod_cast Nat.mul_le_mul_left _ V.control.size).trans ?_
  exact le_mul_of_one_le_left (by positivity) (by have := V.control.mpos; omega)

theorem exists_fit (V : Channel M) : ∃ n, Fits V n := ⟨_,cap V⟩

def cutoff (V : Channel M) := Nat.find (exists_fit V)
theorem fits (V : Channel M) : Fits V (cutoff V) := Nat.find_spec _

theorem lower (V : Channel M) : V.D ≤ cutoff V := (fits V).1
theorem upper (V : Channel M) : cutoff V ≤ V.D * Slot.radix V.p := Nat.find_min' _ (cap V)
theorem pos (V : Channel M) : 0 < cutoff V := V.pos.trans_le (lower V)

theorem above (h : cutoff V ≤ n) : V.size ≤ 2*M*n :=
  (fits V).2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by have := V.control.mpos; omega))

theorem away (V : Channel M) : 2*M*V.D < V.size := by
  have hm := V.control.mpos
  have hv : 2 ≤ V.Z*V.B :=
    V.expand.trans (le_mul_of_one_le_right (by have := V.expand; omega) V.control.bpos)
  have hh := (mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*M^2 by positivity)).trans
    V.control.driftBudget
  have hG : 2*M < (V.G:ℤ) := by
    by_contra! h
    have h1 := pow_le_pow_left₀ (Int.natCast_nonneg _) h 2
    nlinarith only [h1,hh,hm]
  unfold Channel.size
  rw [mul_comm (V.D:ℤ)]
  exact mul_lt_mul_of_pos_right hG (by exact_mod_cast V.pos)

theorem below (hn : n < cutoff V) :
    2*M*n < V.size := by
  have hm := V.control.mpos
  by_cases hl : V.D ≤ n
  · exact lt_of_not_ge (fun hh => hn.not_ge (Nat.find_min' (exists_fit V) (show Fits V n from ⟨hl,hh⟩)))
  exact (mul_le_mul_of_nonneg_left (show (n:ℤ) ≤ V.D by omega)
    (show 0 ≤ 2*M by omega)).trans_lt (away V)

theorem inside {E : ℤ} (hM : 2 ≤ M) (he : 4*E ≤ M*cutoff V) :
    2*E+2*(V.D:ℤ) < V.size := by
  have ht := pos V
  have hu := below (V := V) (show cutoff V-1 < cutoff V by omega)
  rw [Nat.cast_sub ht,Nat.cast_one] at hu
  have hm := V.control.mpos
  have hv : M ≤ M*V.D := le_mul_of_one_le_right (by omega) (by exact_mod_cast V.pos)
  have hd' := mul_le_mul_of_nonneg_right hM (Int.natCast_nonneg V.D)
  linarith only [he,hu,hv,hd',away V]

end Threshold
end
end Erdos1183.Terminal.Giant
