/- Reading edition
Proves monotonicity, composition, and absorption lemmas for iterated tower exponentials,
showing that powers and exponentials of tower values are dominated by the next tower
levels for large bases.
-/

import Mathlib
import P.AdditionalResults.A.AlgebraicFunctionAnalyticEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink

theorem tower_comp (a b x : ℕ) : slotDegree a (slotDegree b x) = slotDegree (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [tower_succ2, ih, show a + 1 + b = (a + b) + 1 by omega, tower_succ2]

theorem slotDegree_le_succ (k x : ℕ) : slotDegree k x ≤ slotDegree (k + 1) x := by
  rw [tower_succ2]; exact Nat.lt_two_pow_self.le

theorem tower_mono_height {a b : ℕ} (h : a ≤ b) (x : ℕ) : slotDegree a x ≤ slotDegree b x :=
  monotone_nat_of_le_succ (f := fun k => slotDegree k x) (fun k => slotDegree_le_succ k x) h

theorem exponent_le_slotDegree (k x : ℕ) : x ≤ slotDegree k x := tower_mono_height (Nat.zero_le k) x

theorem tower_mono_base (k : ℕ) {x y : ℕ} (h : x ≤ y) : slotDegree k x ≤ slotDegree k y := by
  induction k with
  | zero => exact h
  | succ k ih => rw [tower_succ2, tower_succ2]; exact Nat.pow_le_pow_right (by norm_num) ih

theorem ScaleAtLeast65536.mono {M M' : ℕ} (h : ScaleAtLeast65536 M) (h' : M ≤ M') : ScaleAtLeast65536 M' := le_trans h h'

theorem ScaleAtLeast65536.slotDegree {M : ℕ} (h : ScaleAtLeast65536 M) (k : ℕ) : ScaleAtLeast65536 (slotDegree k M) := h.mono (exponent_le_slotDegree k M)

theorem ScaleAtLeast65536.real_ceiling_bound {M : ℕ} (h : ScaleAtLeast65536 M) : (65536 : ℝ) ≤ M := by exact_mod_cast (show 65536 ≤ M from h)

theorem ScaleAtLeast65536.twice_pow_le {M : ℕ} (h : ScaleAtLeast65536 M) {c : ℕ} (hc : c ≤ 1000) : M ^ c ≤ 2 ^ M := by
  have h' : 65536 ≤ M := h
  obtain ⟨q, hq⟩ : ∃ q, q = M / 1000 := ⟨_, rfl⟩
  have hqLower3 : 65 ≤ q := by omega
  have key : ∀ q, 65 ≤ q → 1000 * (q + 1) ≤ 2 ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ q hq ih => rw [pow_succ]; omega
  have h1 : M ≤ 2 ^ q := le_trans (by omega) (key q hqLower3)
  calc M ^ c ≤ (2 ^ q) ^ c := Nat.pow_le_pow_left h1 c
    _ = 2 ^ (q * c) := by rw [← pow_mul]
    _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.div_mul_le_self M 1000])

theorem up {M k c a : ℕ} (h : ScaleAtLeast65536 M) (hc : c ≤ 1000) (ha : a ≤ slotDegree k M ^ c) : a ≤ slotDegree (k + 1) M :=
  le_trans ha (by rw [tower_succ2]; exact (h.slotDegree k).twice_pow_le hc)

theorem pow_le_tower_add_two {M k c a b : ℕ} (h : ScaleAtLeast65536 M) (hc : c ≤ 999) (ha : a ≤ slotDegree (k + 1) M)
    (hb : b ≤ slotDegree k M ^ c) : a ^ b ≤ slotDegree (k + 2) M := by
  rw [tower_succ2] at ha
  calc a ^ b ≤ (2 ^ slotDegree k M) ^ b := Nat.pow_le_pow_left ha b
    _ = 2 ^ (slotDegree k M * b) := by rw [← pow_mul]
    _ ≤ 2 ^ slotDegree (k + 1) M := Nat.pow_le_pow_right (by norm_num)
        (up h (c := c + 1) (by omega) (by rw [pow_succ']; exact Nat.mul_le_mul_left _ hb))
    _ = slotDegree (k + 2) M := (tower_succ2 _ _).symm

theorem tower_zero (M : ℕ) : T 0 M = M := rfl
theorem T_slotDegree (a b M : ℕ) : T a (slotDegree b M) = T (a + b) M := by unfold T; rw [tower_comp]
theorem T_succ (k M : ℕ) : T (k + 1) M = 2 ^ slotDegree k M := by unfold T; rw [tower_succ2]; push_cast; rfl
theorem lower_bound_le_tower {M : ℕ} (h : ScaleAtLeast65536 M) (k : ℕ) : (65536 : ℝ) ≤ T k M := (h.slotDegree k).real_ceiling_bound
theorem T_mono_height {a b : ℕ} (h : a ≤ b) (M : ℕ) : T a M ≤ T b M := by
  unfold T; exact_mod_cast tower_mono_height h M
theorem tower_mono_base2 (k : ℕ) {x y : ℕ} (h : x ≤ y) : T k x ≤ T k y := by
  unfold T; exact_mod_cast tower_mono_base k h
theorem T_pow_le_succ {M k c : ℕ} (h : ScaleAtLeast65536 M) (hc : c ≤ 1000) : T k M ^ c ≤ T (k + 1) M := by
  unfold T; exact_mod_cast up h hc le_rfl

theorem exp_le_T_add_two {M k c : ℕ} {x : ℝ} (h : ScaleAtLeast65536 M) (hc : c ≤ 999) (hx : x ≤ T k M ^ c) :
    Real.exp x ≤ T (k + 2) M := by
  have h3 : (3 : ℕ) ≤ slotDegree (k + 1) M := le_trans (by norm_num) (show 65536 ≤ _ from h.slotDegree (k + 1))
  have h1 : 3 ^ (slotDegree k M ^ c) ≤ slotDegree (k + 2) M := pow_le_tower_add_two h hc h3 le_rfl
  have h2 : Real.exp x ≤ Real.exp 1 ^ (slotDegree k M ^ c) := by
    rw [← Real.exp_nat_mul, mul_one]
    apply Real.exp_le_exp.2
    unfold T at hx
    exact_mod_cast hx
  have h4 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  calc Real.exp x ≤ Real.exp 1 ^ (slotDegree k M ^ c) := h2
    _ ≤ 3 ^ (slotDegree k M ^ c) := pow_le_pow_left₀ (Real.exp_pos 1).le h4 _
    _ ≤ T (k + 2) M := by unfold T; exact_mod_cast h1

end EffectiveZilberPink
