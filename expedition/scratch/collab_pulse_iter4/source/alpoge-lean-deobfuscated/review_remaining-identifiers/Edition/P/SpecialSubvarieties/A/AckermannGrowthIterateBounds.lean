/- Reading edition
Bounds explicit tower functions and Ackermann iterates, showing a growth function exceeds
the identity, its iterates are monotone in the count, and sufficiently few iterates stay
below the wrapped growth bound.
-/

import P.SpecialSubvarieties.Z.ZilberPinkStepImplications

set_option autoImplicit false
namespace ShimuraComponentBounds
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar integerLogHeight flagWeightsSatisfy)
open GrowthBounds (E)
variable {F : ℕ → ℕ} {R R' k m n : ℕ}
theorem slotDegree_le_ack2 (k x : ℕ) : GrowthBounds.slotDegree k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    have e : ack 4 (x + (k + 1)) = ack 3 (ack 4 (x + k)) := ack_succ_succ 3 _
    have := Nat.pow_le_pow_right two_pos ih
    have h : 1 ≤ 2 ^ ack 4 (x + k) := Nat.one_le_two_pow
    rw [e, ack_three, pow_add, GrowthBounds.slotDegree]; omega
theorem tower_le_ack (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 R).le
  | succ k ih =>
    have e : ∀ y, ack 5 (y + 1) = ack 4 (ack 5 y) := ack_succ_succ 4
    have := ack_mono_left (E k R) (show 2 ≤ 4 by norm_num)
    simp only [ack_two] at this
    rw [show R + 2 * (k + 1) = R + 2 * k + 1 + 1 by ring, e, e]
    exact (slotDegree_le_ack2 _ _).trans (ack_mono_right 4 ((show E k R + E k R ≤ _ by omega).trans (this.trans (ack_mono_right 4 ih))))
theorem explicit_le_ack_six (h : 2 * k ≤ R) (h0 : 0 < R) : E k R ≤ ack 6 R := by
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  have := ack_mono_left R (show 2 ≤ 6 by norm_num)
  simp only [ack_two] at this
  exact ((tower_le_ack _ _).trans (ack_mono_right 5 (show _ ≤ ack 6 R by omega))).trans (ack_succ_succ 5 R).ge
theorem ackIterate_mono (h : m ≤ n) (R : ℕ) : A m R ≤ A n R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem flagWeightsSatisfy_mono {z : ℂ} (h : flagWeightsSatisfy R z) (l : R ≤ R') : flagWeightsSatisfy R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
variable (g : MonotoneWithAckermannLowerBound F)
include g
theorem lt_growth_self (R : ℕ) : R < F R := (lt_ack_right 6 R).trans_le ((ackIterate_mono (m := 1) (n := 9) (by norm_num) R).trans (g.le R))
theorem iterate_mono_count (h : m ≤ n) (R : ℕ) : F^[m] R ≤ F^[n] R := Function.monotone_iterate_of_id_le (fun x => (lt_growth_self g x).le) h R
theorem apply_le_iterate_succ5 (h : R' ≤ F^[m] R) : F R' ≤ F^[m + 1] R := (g.mono h).trans (Function.iterate_succ_apply' F m R).ge
theorem iterate_bound_step (b : ScaleAtLeast65536 R') (h : R' ≤ F^[m] R) (l : k ≤ 999 := by norm_num) : E k R' ≤ F^[m + 1] R :=
  have : 65536 ≤ R' := b
  (((explicit_le_ack_six (by omega) (by omega)).trans (ackIterate_mono (m := 1) (n := 9) (by norm_num) R')).trans (g.le R')).trans (apply_le_iterate_succ5 g h)
theorem ackIterate_le_iterate (n R : ℕ) : A (9 * n) R ≤ F^[n] R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [show 9 * (n + 1) = 9 + 9 * n by ring, A, Function.iterate_add_apply]
    exact (g.le _).trans (apply_le_iterate_succ5 g ih)
theorem iterate_le_tower_bound (h : m ≤ 99 * (R + 1)) : F^[m] R ≤ PureShimuraBounds2.integerLogHeight (hxPolar F) R := by
  rw [PureShimuraBounds2.integerLogHeight, hxPolar, ← Function.iterate_mul]
  exact iterate_mono_count g (h.trans (Nat.mul_le_mul_left _ ((lt_growth_self g R).trans_le (iterate_mono_count (m := 1) (n := 99) g (by norm_num) R)))) R
theorem ground_iterate99 : MonotoneWithAckermannLowerBound (hxPolar F) := ⟨g.mono.iterate 99, fun R => (g.le R).trans (iterate_mono_count (m := 1) (n := 99) g (by norm_num) R)⟩
theorem groundRelation_iterate : MonotoneWithAckermannLowerBound (PureShimuraBounds2.integerLogHeight F) := ⟨fun _ _ h => (g.mono.iterate _ h).trans (iterate_mono_count g (g.mono h) _),
  fun R => (g.le R).trans (iterate_mono_count (m := 1) g (Nat.zero_lt_of_lt (lt_growth_self g R)) R)⟩
end ShimuraComponentBounds
