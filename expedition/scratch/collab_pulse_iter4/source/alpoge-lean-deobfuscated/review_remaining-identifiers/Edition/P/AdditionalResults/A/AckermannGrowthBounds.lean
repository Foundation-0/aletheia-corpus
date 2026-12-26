/- Reading edition
Combines factorial and iterated exponential estimates to construct a scale whose level 99
bound is controlled by the sixth Ackermann function.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.AdditionalResults.T.TowerAndAckermannComparisons

set_option autoImplicit false
namespace TorsionPoints2.P.NumericalBounds
open GrowthBounds

theorem ack_five_ack_six (k : ℕ) : ack 5 (ack 6 k) = ack 6 (k + 1) := (ack_succ_succ 5 k).symm

theorem large_ack_five_one : ScaleAtLeast65536 (ack 5 1) := by
  have e0 : ack 4 0 = 13 := by rw [show ack 4 0 = ack 3 1 from ack_succ_zero 3, ack_three] <;> norm_num
  have e1 : ack 4 1 = 65533 := by
    rw [show ack 4 1 = ack 3 (ack 4 0) from ack_succ_succ 3 0, e0, ack_three] <;> norm_num
  have e2 : ack 5 1 = ack 4 (ack 4 1) := by
    rw [show ack 5 1 = ack 4 (ack 5 0) from ack_succ_succ 4 0, show ack 5 0 = ack 4 1 from ack_succ_zero 4]
  have h := add_lt_ack 4 (ack 4 1)
  unfold ScaleAtLeast65536; rw [e2]; omega

theorem change_support_weight_bound {n a : ℕ} (hn : ScaleAtLeast65536 n) (h : Le 99 n a) : a ≤ ack 5 (ack 5 n) := by
  have h2 : n + 99 ≤ ack 5 n := by
    have := ack_le_ack (show 2 ≤ 5 by norm_num) (le_refl n)
    rw [ack_two] at this; unfold ScaleAtLeast65536 at hn; omega
  exact (h hn).trans ((tower_le_ack_four3 99 n).trans (ack_le_ack (by norm_num) h2))

theorem le_ack_five_factorial_add {z a : ℕ} (hz : ScaleAtLeast65536 z) (h : Le 99 z a) : a ≤ ack 5 (z.factorial + 999) :=
  (h hz).trans ((tower_le_ack_four3 99 z).trans (ack_le_ack (by norm_num) (by have := Nat.self_le_factorial z; omega)))

theorem nested_bound_le_higher_level {a b c R X Y : ℕ} (hR : ScaleAtLeast65536 R) (hac : a < c) (hbc : b < c) (hX : X ≤ scale2 b R Y) :
    scale2 a R X ≤ scale2 c R Y := by
  unfold scale2 at *
  have hA : E a R ≤ E (max a b) R := E_mono_index (le_max_left a b) R
  have hB : E b R ≤ E (max a b) R := E_mono_index (le_max_right a b) R
  have hM : ScaleAtLeast65536 (E (max a b) R) := hR.E _
  have h4 : slotDegree (E (max a b) R) (E (max a b) R) ≤ E c R := by
    rw [← E_succ]; exact E_mono_index (Nat.succ_le_of_lt (max_lt hac hbc)) R
  generalize E (max a b) R = M at hA hB hM h4
  have hTwoLe : 2 ≤ Y + 2 := by omega
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have h1 : X + 2 ≤ (Y + 2) ^ M + 2 := by
    have := Nat.pow_le_pow_right (show 0 < Y + 2 by omega) hB
    omega
  have t : 2 ≤ (Y + 2) ^ M := hTwoLe.trans ((pow_one (Y + 2)).symm.le.trans (Nat.pow_le_pow_right (by omega) hM1))
  have h2 : (Y + 2) ^ M + 2 ≤ (Y + 2) ^ (M + 1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul_left ((Y + 2) ^ M) hTwoLe]
  have h3 : (M + 1) * M ≤ slotDegree M M := by
    have : Le 2 M ((M + 1) * M) := Le.mul (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound) (Le.pairSub le_rfl)
    exact (this hM).trans (tower_mono_height (le_trans (by norm_num) hM) M)
  calc (X + 2) ^ E a R ≤ ((Y + 2) ^ (M + 1)) ^ E a R := Nat.pow_le_pow_left (h1.trans h2) _
    _ ≤ ((Y + 2) ^ (M + 1)) ^ M := Nat.pow_le_pow_right (by positivity) hA
    _ = (Y + 2) ^ ((M + 1) * M) := (pow_mul _ _ _).symm
    _ ≤ (Y + 2) ^ E c R := Nat.pow_le_pow_right (by omega) (h3.trans h4)

theorem level_bound_properties (a R X : ℕ) (hR : ScaleAtLeast65536 R) : X ≤ scale2 a R X ∧ scale2 a (E 1 R) X = scale2 (a + 1) R X ∧
    ∀ n ≤ R, 4 ^ (n * n) * X ≤ scale2 1 R X ∧ X ^ n ≤ scale2 1 R X ∧
      (E 1 R * X * (E 1 R * X)) ^ 2 ≤ scale2 2 R X := by
  have hX : 1 ≤ X + 2 := by omega
  refine ⟨?_, by unfold scale2; rw [E_comp], fun n hn => ⟨?_, ?_, ?_⟩⟩
  · unfold scale2
    have h0 : 1 ≤ E a R := le_trans (le_trans (by norm_num) hR) (le_E a R)
    calc X ≤ X + 2 := Nat.le_add_right X 2
      _ = (X + 2) ^ 1 := (pow_one _).symm
      _ ≤ (X + 2) ^ E a R := Nat.pow_le_pow_right hX h0
  · unfold scale2
    have h4 : 4 ≤ (X + 2) ^ 2 := by nlinarith
    have hl : 2 * (n * n) + 1 ≤ E 1 R := le_E_one_of_Le hR (by
      repeat' first | exact Le.pairSub hn | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul)
    calc 4 ^ (n * n) * X ≤ (X + 2) ^ (2 * (n * n)) * (X + 2) ^ 1 := by
          rw [pow_mul (X + 2) 2 (n * n), pow_one]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.le_add_right X 2)
      _ = (X + 2) ^ (2 * (n * n) + 1) := (pow_add _ _ _).symm
      _ ≤ (X + 2) ^ E 1 R := Nat.pow_le_pow_right hX hl
  · unfold scale2
    exact (Nat.pow_le_pow_left (Nat.le_add_right X 2) n).trans
      (Nat.pow_le_pow_right hX (hn.trans (le_E 1 R)))
  · unfold scale2
    have hF : E 1 R * X ≤ (X + 2) ^ (E 1 R + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right X 2)
    have hl : (E 1 R + 1 + (E 1 R + 1)) * 2 ≤ E 2 R := le_E_succ_of_Le (k := 1) hR (by
      repeat' first | exact Le.pairSub le_rfl | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul)
    calc (E 1 R * X * (E 1 R * X)) ^ 2 ≤ ((X + 2) ^ (E 1 R + 1) * (X + 2) ^ (E 1 R + 1)) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul hF hF) 2
      _ = (X + 2) ^ ((E 1 R + 1 + (E 1 R + 1)) * 2) := by rw [← pow_add, ← pow_mul]
      _ ≤ (X + 2) ^ E 2 R := Nat.pow_le_pow_right hX hl

theorem scale_of_ack_factorial (H : ℕ) : Sc H (ack 5 ((ack 5 (H + 99)).factorial + 999)) := by
  have hz : ScaleAtLeast65536 (ack 5 (H + 99)) := large_ack_five_one.mono (ack_mono_right 5 (by omega))
  have hh : ∀ h', h' ≤ H → h' ≤ ack 5 (H + 99) := fun h' h => by
    have := lt_ack_right 5 (H + 99); omega
  refine ⟨hz.mono ((Nat.self_le_factorial _).trans ((Nat.le_add_right _ 999).trans (lt_ack_right 5 _).le)),
    fun h' hh' => ⟨?_, ?_, ?_⟩⟩
  · show ack 5 ((ack 5 (h' + 99)).factorial + 999) ≤ _
    exact ack_mono_right 5 (Nat.add_le_add_right (Nat.factorial_le (ack_mono_right 5 (by omega))) 999)
  · have h1 := hh h' hh'
    refine le_ack_five_factorial_add hz ?_
    unfold Siegel2.N.reduce2
    repeat' first | exact Le.pairSub h1 | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow
  · exact le_ack_five_factorial_add hz (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub (hh h' hh')))

theorem iterated_exp_le_ack_six (g : ℕ) :
    E 99 (ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999)) ≤ ack 6 (g + 9) := by
  have hG : ScaleAtLeast65536 (ack 6 g) := large_ack_five_one.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le g))
  have hg : g ≤ ack 6 g := (lt_ack_right 6 g).le
  have s1 : 32 * (g + 1) ^ 2 + 99 ≤ ack 6 (g + 1 + 1) := by
    rw [← ack_five_ack_six, ← ack_five_ack_six]
    refine change_support_weight_bound hG ?_
    repeat' first | exact Le.pairSub hg | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow
  have s2 : ack 5 (32 * (g + 1) ^ 2 + 99) ≤ ack 6 (g + 1 + 1 + 1) :=
    (ack_mono_right 5 s1).trans (ack_five_ack_six _).le
  have hz : ScaleAtLeast65536 (ack 5 (32 * (g + 1) ^ 2 + 99)) := large_ack_five_one.mono (ack_mono_right 5 (by omega))
  have hAckFactLe : (ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 1197 ≤ ack 6 (g + 1 + 1 + 1 + 1 + 1) := by
    rw [← ack_five_ack_six, ← ack_five_ack_six]
    exact change_support_weight_bound (hz.mono s2) (Le.add (Le.factorial3 (Le.pairSub s2)) Le.discriminant_estimates_le_bound)
  calc E 99 _ ≤ ack 5 ((ack 5 (32 * (g + 1) ^ 2 + 99)).factorial + 999 + 2 * 99) := iterate_le_ack_five le_rfl 99
    _ ≤ ack 5 (ack 6 (g + 1 + 1 + 1 + 1 + 1)) := ack_mono_right 5 (by omega)
    _ = ack 6 (g + 1 + 1 + 1 + 1 + 1 + 1) := ack_five_ack_six _
    _ ≤ ack 6 (g + 9) := ack_mono_right 6 (by omega)

theorem exists_scale_le_bound (g : ℕ) : ∃ R, Sc (32 * (g + 1) ^ 2) R ∧ ∀ d, 0 < d → scale2 99 R d ≤ bound g d := by
  refine ⟨_, scale_of_ack_factorial _, fun d hd => ?_⟩
  unfold scale2 bound
  have hA : ScaleAtLeast65536 (ack 6 (g + 9)) := large_ack_five_one.mono (by rw [← ack_succ_zero 5]; exact ack_mono_right 6 (Nat.zero_le _))
  have hDLeAck : d + 2 ≤ ack 6 (g + 9) * d := by unfold ScaleAtLeast65536 at hA; nlinarith
  exact (Nat.pow_le_pow_left hDLeAck _).trans (Nat.pow_le_pow_right (Nat.mul_pos (ack_pos 6 _) hd) (iterated_exp_le_ack_six g))

end TorsionPoints2.P.NumericalBounds

theorem TorsionPoints2.P.ackermann_growth_numerical_bounds : TorsionPoints2.NumericalBounds :=
  ⟨fun _ _ _ _ _ _ hR hac hbc hX => TorsionPoints2.P.NumericalBounds.nested_bound_le_higher_level hR hac hbc hX,
    fun a R X hR => TorsionPoints2.P.NumericalBounds.level_bound_properties a R X hR, TorsionPoints2.P.NumericalBounds.exists_scale_le_bound⟩
