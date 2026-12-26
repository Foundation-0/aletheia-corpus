/- Reading edition
Extends the iteration estimates to 9000 steps, derives an Ackermann level 18 upper bound
and proves lower bounds for admissible growth functions.
-/

import P.SpecialPoints.G.GroundScaleGrowthAndExpansion

set_option autoImplicit false
namespace PureShimuraBounds2.J
variable {m i : ℕ} {F : Sc} {X : Sc → Prop}
theorem iteration_count_le_ack_9000 (h : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) : 9 * 99 ^ i ≤ ack (m + 1) R := by
  have p : ∀ x, 2 ^ x ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add]; omega
  have a : 9 * 99 ^ i ≤ 2 ^ (4 + 7 * i) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) i)
  have c : 4 + 7 * i ≤ ack 4 1 := by
    rw [ack_succ_succ 3 0, ack_succ_zero 3, ack_three, ack_three]; omega
  refine a.trans ((p _).trans ((ack_monotone_arg 3 c).trans ?_))
  rw [← ack_succ_succ 3 1]
  exact ((ack_succ_right_le_ack_succ_left 4 1).trans (ack_succ_right_le_ack_succ_left 5 0)).trans (ack_le_ack (by omega) R.zero_le)
theorem iterated_base_le_three_ack_9000 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 3 (hxPolar^[i] (B m)) := fun R => by
  have u := iteration_count_le_ack_9000 h b R
  have v := (lt_ack_right (m + 1) R).le
  have w : 3 ≤ ack (m + 1) R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  rw [iterated_scale_eq_pow_iterate, B, ← Function.iterate_mul]
  exact (ack_iterate_le_next_level ..).trans (ack_monotone_arg _ ((by omega : _ ≤ R + 9 * 99 ^ i * 1).trans (exists_lattice_matrix_factorization (by omega) w v u (by omega))))
theorem self_iterated_base_le_five_ack_9000 (h : 6 ≤ m) (b : i ≤ 9000) : Le (m + 1) 5 (PureShimuraBounds2.integerLogHeight (hxPolar^[i] (B m))) := fun R => by
  have t := iterated_base_le_three_ack_9000 h b R
  have k := fun {a b} => Function.monotone_iterate_of_id_le (fun x => (lt_ack_right (m + 1) x).le) (a := a) (b := b)
  have u := (iteration_count_le_ack_9000 h b R).trans (k (by decide : 1 ≤ 3) R)
  have w : 3 ≤ (ack (m + 1))^[3] R := le_trans (by have := Nat.pow_pos (n := i) (by decide : 0 < 99); omega) u
  unfold PureShimuraBounds2.integerLogHeight
  generalize hxPolar^[i] (B m) R = y at t
  rw [iterated_scale_eq_pow_iterate, B, ← Function.iterate_mul, ← Function.iterate_mul, ← mul_assoc]
  exact (ack_iterate_le_next_level ..).trans (ack_monotone_arg _ (exists_lattice_matrix_factorization (by omega) w (k (by decide : 0 ≤ 3) R) u t))
theorem AtIteratedScale.of_self_iterate_9000 (M : MonotoneInScale X) (k : ℕ) (h : MonotoneWithAckermannLowerBound (B m) → X (hxPolar^[k] (PureShimuraBounds2.integerLogHeight (hxPolar^[i] (B m))))) (a : 6 ≤ m := by decide) (b : i ≤ 9000 := by decide) :
    AtIteratedScale (m + 1) k X := fun _ _ l => M _ _ (iterated_scale_mono (ground_self_iterate (ground_iterated_scale (ground_base_scale a) i)) ((self_iterated_base_le_five_ack_9000 a b).B.trans l) k) (h (ground_base_scale a))
theorem hFin (a : 6 ≤ m) (b : i ≤ 9000) (R : ℕ) (h : ScaleAtLeast65536 R) : hxPolar^[i] (B m) R ≤ ack (m + 2) R := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 3 ≤ 65536) h)
  refine (iterated_base_le_three_ack_9000 a b _).trans ?_
  rw [ack_succ_succ (m + 1) (r + 2), ack_succ_succ (m + 1) (r + 1), ack_succ_succ (m + 1) r]
  exact ack_monotone_arg _ (ack_monotone_arg _ (ack_monotone_arg _ (le_trans (by omega) (add_lt_ack (m + 1 + 1) r).le)))
theorem AtIteratedScale.of_composed_self_iterate (M : MonotoneInScale X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = hxPolar^[k] (PureShimuraBounds2.integerLogHeight (hxPolar^[j] G)))
    (h : ∀ F, MonotoneWithAckermannLowerBound F → B m ≤ F → X (T (hxPolar^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 9000 := by decide) : AtIteratedScale (m + 1) k X :=
  .of_self_iterate_9000 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem AtIteratedScale.of_dominating_self_iterate (h : ∀ F G, MonotoneWithAckermannLowerBound F → B m ≤ F → (∀ R, PureShimuraBounds2.integerLogHeight (hxPolar (hxPolar^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 9000 := by decide) : AtIteratedScale (m + 1) 0 X := fun G _ l =>
  h _ G (ground_base_scale a) le_rfl (by have := (self_iterated_base_le_five_ack_9000 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem scheme_bound_of_iterated_base (h : AtIteratedScale m i existsAdmissibleThetaChoice) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 9000 := by decide) : existsAdmissibleThetaChoice hFirstFamily :=
  (h _ (ground_base_scale a.1) le_rfl).imp fun _ n => explicit_inequalities_mono n fun R r => (hFin a.1 b R r).trans (ack_mono_left R (by omega))
theorem iterated_base_le_ack_eighteen (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 9000 := by decide) (R : ℕ) (r : ScaleAtLeast65536 R) :
    hxPolar^[i] F R ≤ ack 18 R := e ▸ (hFin a.1 b R r).trans (ack_mono_left R (by omega))
theorem second_cubic_bound_le_block_size (G : Sc) : hxPolar^[5] G = hxPolar (hxPolar (hxPolar (hxPolar (hxPolar G)))) := by rw [Function.iterate_succ_apply', scaled_second_constant_le_aux]
theorem second_block_size_dvd_two_pow_l_two (G : Sc) : hxPolar^[6] G = hxPolar (hxPolar (hxPolar (hxPolar (hxPolar (hxPolar G))))) := by rw [Function.iterate_succ_apply', second_cubic_bound_le_block_size]
def DominatesAckIterates (k : ℕ) (F : Sc) : Prop := ∀ R, A k R ≤ F R
theorem ground_dominates_ack_iterates {k : ℕ} (g : MonotoneWithAckermannLowerBound F) (h : k ≤ 9 := by decide) : DominatesAckIterates k F := fun R => (Setup6.ack_iterate_mono_index h).trans (g.le R)
theorem iterate99_dominates_ack_iterates {k : ℕ} (g : MonotoneWithAckermannLowerBound F) (h : k ≤ 882 := by decide) : DominatesAckIterates k (hxPolar F) := fun R =>
  (((ack_monotone_arg 6).iterate k) (le_ground_apply g R)).trans (ack_iterates_apply_le_iterate99 g h)
end PureShimuraBounds2.J
