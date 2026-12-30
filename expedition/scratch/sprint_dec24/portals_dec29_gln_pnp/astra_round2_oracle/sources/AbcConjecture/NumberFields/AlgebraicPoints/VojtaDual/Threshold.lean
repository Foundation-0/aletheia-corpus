import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements

namespace AbcNumberFields.Points.VojtaDual
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta

private theorem threshold_mono (hSL : ScaleLossLaws) (F : Type) [Field F] [NumberField F] {B B' : ℕ}
    (h : B ≤ B') : threshold B F ≤ threshold B' F := by
  obtain ⟨-, hL⟩ := hSL F
  obtain ⟨h1, hB, hm⟩ := hL B
  obtain ⟨-, hB', -⟩ := hL B'
  rw [hB, hB']
  exact mul_le_mul (by exact_mod_cast h) (hm B' h) (by linarith) (Nat.cast_nonneg _)

private theorem le_threshold (hSL : ScaleLossLaws) (F : Type) [Field F] [NumberField F] (B : ℕ) :
    (B : ℝ) ≤ threshold B F := by
  obtain ⟨-, hL⟩ := hSL F
  obtain ⟨h1, hB, -⟩ := hL B
  rw [hB]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h1

private theorem mul_threshold_le (hSL : ScaleLossLaws) (F : Type) [Field F] [NumberField F] (B c : ℕ) :
    (c : ℝ) * threshold B F ≤ threshold (c * B) F := by
  obtain ⟨-, hL⟩ := hSL F
  obtain ⟨-, hB, hm⟩ := hL B
  obtain ⟨-, hcB, -⟩ := hL (c * B)
  rw [hB, hcB, ← mul_assoc]
  push_cast
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp
  · exact mul_le_mul_of_nonneg_left (hm _ (Nat.le_mul_of_pos_left B hc)) (by positivity)

theorem add_le_threshold (hSL : ScaleLossLaws) (F : Type) [Field F] [NumberField F] {m R a b : ℕ}
    (h : 2 * (m * a + (m + 2) * R) ≤ b) : (m : ℝ) * threshold a F + (m + 2) * R ≤ threshold b F := by
  set s := m * a + (m + 2) * R
  have h1 : (m : ℝ) * threshold a F ≤ threshold s F :=
    (mul_threshold_le hSL F a m).trans (threshold_mono hSL F (Nat.le_add_right _ _))
  have h2 : ((m : ℝ) + 2) * R ≤ threshold s F := by
    have := le_threshold hSL F ((m + 2) * R)
    push_cast at this
    exact this.trans (threshold_mono hSL F (Nat.le_add_left _ (m * a)))
  have h3 : ((2 : ℕ) : ℝ) * threshold s F ≤ threshold b F :=
    (mul_threshold_le hSL F s 2).trans (threshold_mono hSL F h)
  push_cast at h3
  linarith

theorem threshold_nonneg (hSL : ScaleLossLaws) (F : Type) [Field F] [NumberField F] (B : ℕ) : 0 ≤ threshold B F :=
  (Nat.cast_nonneg B).trans (le_threshold hSL F B)

end AbcNumberFields.Points.VojtaDual
