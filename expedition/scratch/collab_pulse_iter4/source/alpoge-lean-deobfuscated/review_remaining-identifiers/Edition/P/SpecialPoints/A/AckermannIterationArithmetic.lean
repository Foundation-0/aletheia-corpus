/- Reading edition
Proves monotonicity of iterated Ackermann bounds and shows that one additional iteration
absorbs powers, products, sums and factorials.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates

set_option autoImplicit false
namespace PureShimuraBounds2.Setup6
variable {R a b j k : ℕ}
theorem intStep (x : ℕ) : x ^ x ≤ ack 6 x := by
  have t : ∀ y, 2 ^ y ≤ ack 3 y := fun y => by have := Nat.two_pow_pos y; rw [ack_three, pow_add]; omega
  have s : x * x ≤ ack 3 x := by
    have : x * x ≤ 2 * 2 ^ x := by
      induction x with
      | zero => simp
      | succ x h => have := @Nat.lt_two_pow_self x; rw [pow_succ]; nlinarith
    have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  exact ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le x).trans_eq (pow_mul ..).symm).trans ((t _).trans ((ack_mono_right 3 s).trans
    ((ack_ack_lt_ack_max_add_two 3 3 x).le.trans (ack_mono_left x (by decide)))))
theorem A_succ_eq : A (j + 1) R = ack 6 (A j R) := Function.iterate_succ_apply' ..
theorem A_comp_eq_add : A j (A k R) = A (j + k) R := (Function.iterate_add_apply ..).symm
theorem ack_iterate_mono_index (h : j ≤ k) : A j R ≤ A k R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem standardProductBasis (h : a ≤ R) : a ≤ A j R := h.trans (ack_iterate_mono_index (j := 0) j.zero_le)
theorem up (h : a ≤ A j R) (e : j ≤ k := by decide) : a ≤ A k R := h.trans (ack_iterate_mono_index e)
variable (B : ScaleAtLeast65536 R)
include B
theorem hundred_le_lam : ScaleAtLeast65536 (A j R) := standardProductBasis B
theorem constantLift (h : a ≤ 65536) : a ≤ A j R := standardProductBasis (h.trans B)
theorem scale2 (p : a ≤ A j R) (q : b ≤ A j R) : a ^ b ≤ A (j + 1) R :=
  ((Nat.pow_le_pow_left p b).trans (Nat.pow_le_pow_right (constantLift B (by decide)) q)).trans (A_succ_eq ▸ intStep _)
theorem segmentProfile (p : a ≤ A j R) (q : b ≤ A j R) : a * b ≤ A (j + 1) R :=
  ((Nat.mul_le_mul p q).trans_eq (sq _).symm).trans (scale2 B le_rfl (constantLift B (by decide)))
theorem ad (p : a ≤ A j R) (q : b ≤ A j R) : a + b ≤ A (j + 1) R :=
  ((Nat.add_le_add p q).trans_eq (two_mul _).symm).trans (segmentProfile B (constantLift B (by decide)) le_rfl)
theorem toPoint2 (p : a ≤ A j R) : a.factorial ≤ A (j + 1) R := (Nat.factorial_le_pow a).trans (scale2 B p p)
omit B in
theorem nat_le_iterate_of_bound {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (h : j ≤ 882) : A j (F R) ≤ hxPolar F R := by
  have : ∀ i x, A (9 * i) x ≤ F^[i] x := fun i => by
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← A_comp_eq_add]; exact (g.le _).trans (g.mono (h x))
  exact (ack_iterate_mono_index h).trans (this 98 _)
end PureShimuraBounds2.Setup6
