import Erdos1183.TerminalMask
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! Integer-only binomial tail estimate for sparse masks. The tilt
is 2^(j+1), with cost at most (j+1)v + floor(d/2^j) + 1 bits. -/

namespace Erdos1183.Terminal

open Finset

variable {d v n u t : ℕ}

theorem binom_tilt (hu : 0 < u) (d v : ℕ) :
    binomSum d v * u^d ≤ u^v*(u+1)^d := by
  have hmin : binomSum d v = ∑ i ∈ range (min v d+1), d.choose i := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i hi hi'
    rw [mem_range] at hi hi'
    exact Nat.choose_eq_zero_of_lt (by omega)
  have hp : (u+1)^d = ∑ i ∈ range (d+1), u^(d-i)*d.choose i := by
    rw [Nat.add_comm u,add_pow]
    simp
  rw [hmin,hp,sum_mul,mul_sum]
  calc
    _ ≤ ∑ i ∈ range (min v d+1), u^v*(u^(d-i)*d.choose i) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      rw [Nat.mul_comm (d.choose i),← Nat.mul_assoc,← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hu (by omega))
    _ ≤ _ := sum_le_sum_of_subset (range_mono (by omega))

theorem bernoulli_nat (hu : n ≤ u) : (u+1)^n*(u-n) ≤ u^n*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (u+1)*(u-(n+1)) ≤ (u-n)*u := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hu
      subst u
      rw [show n.succ+k-(n+1)=k by omega,show n.succ+k-n=k+1 by omega]
      ring_nf
      omega
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc ((u+1)^n)]
    exact (Nat.mul_le_mul_left _ hstep).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ih (by omega)))

theorem half_power (ht : 0 < t) : (2*t+1)^t ≤ 2*(2*t)^t := by
  have hh := bernoulli_nat (show t ≤ 2*t by omega)
  rw [show 2*t-t=t by omega] at hh
  apply Nat.le_of_mul_le_mul_right _ ht
  exact hh.trans_eq (by ac_rfl)

theorem block_power (ht : 0 < t) (d : ℕ) :
    (2*t+1)^d ≤ 2^(d/t+1)*(2*t)^d := by
  let m := d/t+1
  have hle : d ≤ t*m := by
    rw [Nat.mul_comm]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _))
  have hpos : 0 < (2*t)^(t*m-d) := Nat.pow_pos (Nat.mul_pos (by decide) ht)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ (2*t+1)^d*(2*t+1)^(t*m-d) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
    _ = ((2*t+1)^t)^m := by rw [← Nat.pow_add,Nat.add_sub_of_le hle,Nat.pow_mul]
    _ ≤ (2*(2*t)^t)^m := Nat.pow_le_pow_left (half_power ht) _
    _ = 2^(d/t+1)*(2*t)^d*(2*t)^(t*m-d) := by
      rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hle]

theorem binom_bits (d v j : ℕ) : binomSum d v ≤ 2^((j+1)*v+d/(2^j)+1) := by
  let t := 2^j
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hu := Nat.mul_pos (show 0 < 2 by decide) ht
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*t)^d from Nat.pow_pos hu)
  calc
    _ ≤ (2*t)^v*(2*t+1)^d := binom_tilt hu _ _
    _ ≤ (2*t)^v*(2^(d/t+1)*(2*t)^d) := Nat.mul_le_mul_left _ (block_power ht _)
    _ = 2^((j+1)*v+d/(2^j)+1)*(2*t)^d := by
      rw [← Nat.mul_assoc,show 2*t=2^(j+1) by rw [Nat.pow_succ]; exact Nat.mul_comm _ _,
        ← Nat.pow_mul,← Nat.pow_add,Nat.add_assoc ((j+1)*v)]

end Erdos1183.Terminal
