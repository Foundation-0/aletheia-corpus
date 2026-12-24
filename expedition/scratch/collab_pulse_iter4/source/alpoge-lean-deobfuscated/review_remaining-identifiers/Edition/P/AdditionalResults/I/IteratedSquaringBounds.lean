/- Reading edition
Develops arithmetic and composition bounds for iterated squaring with a base offset of
65536 and compares the resulting bounds with double exponentials.
-/

import P.AdditionalResults.P.PowerTowerBoundCalculus
set_option autoImplicit false

namespace SupplementaryConsequences.Q
def slotDegree (k x : ℕ) : ℕ := x ^ 2 ^ k
def ScaleAtLeast65536 (R : ℕ) : Prop := 65536 ≤ R
theorem slotDegree_succ (k x : ℕ) : slotDegree (k + 1) x = slotDegree k x * slotDegree k x := by rw [slotDegree, slotDegree, pow_succ, pow_mul, sq]
theorem slotDegree_comp (a b x : ℕ) : slotDegree a (slotDegree b x) = slotDegree (a + b) x := by rw [slotDegree, slotDegree, slotDegree, ← pow_mul, ← pow_add, add_comm]
theorem slotDegree_mono2 {a b : ℕ} (h : a ≤ b) (x : ℕ) : slotDegree a x ≤ slotDegree b x :=
  monotone_nat_of_le_succ (f := fun k => slotDegree k x) (fun k => (Nat.le_mul_self _).trans_eq (slotDegree_succ k x).symm) h
theorem exponent_le_slotDegree (k x : ℕ) : x ≤ slotDegree k x := Nat.le_self_pow (by positivity) x
theorem tower_mono_base (k : ℕ) {x y : ℕ} (h : x ≤ y) : slotDegree k x ≤ slotDegree k y := Nat.pow_le_pow_left h _
theorem ScaleAtLeast65536.mono {R R' : ℕ} (h : ScaleAtLeast65536 R) (h' : R ≤ R') : ScaleAtLeast65536 R' := le_trans h h'
theorem ScaleAtLeast65536.slotDegree {R : ℕ} (h : ScaleAtLeast65536 R) (j : ℕ) : ScaleAtLeast65536 (slotDegree j R) := h.mono (exponent_le_slotDegree j R)
def Le (j R a : ℕ) : Prop := ScaleAtLeast65536 R → a ≤ slotDegree j R
namespace Le
variable {j R a b : ℕ}
theorem pairSub (h : a ≤ R) : Le j R a := fun _ => h.trans (exponent_le_slotDegree j R)
theorem discriminant_estimates_le_bound (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (exponent_le_slotDegree j R)
theorem of_nat2 (h : a ≤ 65536) : Le j R a := discriminant_estimates_le_bound h
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans_eq (slotDegree_succ j R).symm
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR =>
  ((add_le_add (ha hR) (hb hR)).trans_eq (two_mul _).symm).trans
    ((Nat.mul_le_mul_right _ (le_trans (by norm_num) (hR.slotDegree j))).trans_eq (slotDegree_succ j R).symm)
theorem sq2 (ha : Le j R a) : Le (j + 1) R (a ^ 2) := _root_.sq a ▸ ha.mul ha
theorem pow (i : ℕ) (ha : Le j R a) (hb : b ≤ 2 ^ i) : Le (j + i) R (a ^ b) := fun hR => (Nat.pow_le_pow_left (ha hR) b).trans
  ((Nat.pow_le_pow_right (le_trans (by norm_num) (hR.slotDegree j)) hb).trans_eq ((slotDegree_comp i j R).trans (by rw [add_comm])))
end Le
def T (k x : ℕ) : ℕ := slotDegree k (x + 65536)
theorem large_T (k x : ℕ) : ScaleAtLeast65536 (T k x) := (Nat.le_add_left _ _).trans (exponent_le_slotDegree k _)
theorem self_le_T (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (exponent_le_slotDegree k _)
theorem T_mono {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (slotDegree_mono2 h _).trans (tower_mono_base _ (Nat.add_le_add_right h' _))
theorem le_T_of_le_T {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (T_mono hjk hxy)
theorem le_tower3 {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (self_le_T k x)
theorem boostedConfig {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  le_T_of_le_T ((h (large_T k x)).trans_eq (slotDegree_comp j k _)) hn le_rfl
theorem T_comp_le {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x :=
  (tower_mono_base j (boostedConfig 1 k (Le.add (j := 0) (.pairSub h) .discriminant_estimates_le_bound) le_rfl)).trans_eq ((slotDegree_comp _ _ _).trans (by rw [T]; congr 1; omega))
theorem LiftConsistency {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := le_T_of_le_T (T_comp_le h) hn le_rfl
theorem two_pow_le_tower (k x : ℕ) : 2 ^ k ≤ T k x := (Nat.lt_pow_self (by omega)).le
theorem toT {a k x : ℕ} (h : a ≤ T k x) : a ≤ SupplementaryConsequences.T k x := h.trans (by
  clear h
  induction k with
  | zero => exact (pow_one _).le
  | succ k ih => exact ((slotDegree_succ _ _).trans_le (Nat.mul_le_mul ih ih)).trans (SupplementaryConsequences.succ_sq_le_twice_width_mul (SupplementaryConsequences.large_T k x)))
theorem T_le_double_exp {k x n : ℕ} (h : k + x + 4 ≤ n) : T k x ≤ 2 ^ 2 ^ n := by
  have a : ∀ y i, y + 2 ^ i ≤ 2 ^ (y + i) := fun y i => by
    rw [pow_add]; nlinarith [Nat.lt_two_pow_self (n := y), Nat.one_le_two_pow (n := i)]
  refine (Nat.pow_le_pow_left ((a x 16).trans (Nat.pow_le_pow_right two_pos (a x 4))) _).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
theorem le_pow_two_pow_of_le_T {a k x n : ℕ} (h : a ≤ T k x) (scaled_C_zero_add_beta_le_C_zero_aux : 2 ≤ x) (hn : k + 5 ≤ n := by omega) : a ≤ x ^ 2 ^ n := by
  have b : 2 ^ 31 ≤ x ^ 31 := Nat.pow_le_pow_left scaled_C_zero_add_beta_le_C_zero_aux 31
  refine h.trans ((Nat.pow_le_pow_left (show x + 65536 ≤ x ^ 2 ^ 5 by rw [show 2 ^ 5 = 31 + 1 from rfl, pow_succ]; nlinarith) _).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos (by omega))

end SupplementaryConsequences.Q
