import Erdos1183.CleanYReach

/-!
The global epoch index is a common clock for all erosion budgets.
The remote protection horizon can be any fixed exponential in A.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Growth Growth.Time
open scoped Classical
noncomputable section

variable {B p A i J : ℕ}

theorem increase (B p n : ℕ) :
    (20+n)*first B p ≤ 20*first B (p+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := (first_strict B).monotone (Nat.le_add_right p n)
    rw [← Nat.add_assoc,add_mul,one_mul,← Nat.add_assoc,first,nextEpoch]
    omega

theorem epoch_power (B m : ℕ) : 2^m ≤ first B (20*m) := by
  induction m with
  | zero => simpa using (show 1 ≤ first B 0 from first_pos B 0)
  | succ m ih =>
    rw [pow_succ',Nat.mul_succ]
    exact (Nat.mul_le_mul_left 2 ih).trans (by have := increase B (20*m) 20; omega)

theorem index (B p : ℕ) : p ≤ 32*(lg (first B p)+1) := by
  have h := le_lg ((epoch_power B (p/20)).trans
    ((first_strict B).monotone (Nat.mul_div_le p 20)))
  omega

theorem clock (C : ℕ) : ∀ᶠ A in atTop, ∀ J ≤ 2^(C*A), ∀ p ≤ 32*(lg J+1), p+2 ≤ A^2 := by
  filter_upwards [eventually_ge_atTop (32*C+34)] with A ha
  intro J hj p hp
  have he := lg_mono hj
  rw [show lg (2^(C*A)) = C*A from Nat.log_pow (by decide) _] at he
  nlinarith only [hp,he,ha,Nat.mul_le_mul_right A ha]

theorem slab_cut (ha : 1 ≤ rank A) (hj : remoteStart A ≤ J) : 6*A ≤ J/16 := by
  have he := ha.trans (rank_mono (by omega : A ≤ 2*A))
  have hh := Nat.pow_le_pow_left (show 2 ≤ rank (2*A)+1 by omega) 20
  have hv := (Nat.mul_le_mul_left (3*A) hh).trans hj
  omega

theorem horizon_increasing : Monotone horizon := by
  intro x y h
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.succ_le_succ (rank_mono h)) _)

theorem start_fits : ∀ᶠ A in atTop, 4*A*(rank (2*A)+1)^20 ≤ horizon A := by
  filter_upwards [rank_stable 1 1,rank_large.eventually (eventually_ge_atTop 8)] with A hs ha
  have hr := hs (2*A) (by omega) (by
    rw [pow_one]
    exact (Nat.mul_comm 2 A).le.trans (Nat.mul_le_mul_left A (by omega)))
  have he : 4*(2:ℕ)^20 ≤ (rank A+1)^10 :=
    (by decide : 4*(2:ℕ)^20 ≤ 8^10).trans (Nat.pow_le_pow_left (by omega) 10)
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show rank (2*A)+1 ≤ 2*(rank A+1) by omega) 20)).trans ?_
  rw [mul_pow,horizon,show 30 = (10:ℕ)+20 by decide,pow_add]
  exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left A (Nat.mul_le_mul_right _ he))

end
end Erdos1183.Near.Remote
