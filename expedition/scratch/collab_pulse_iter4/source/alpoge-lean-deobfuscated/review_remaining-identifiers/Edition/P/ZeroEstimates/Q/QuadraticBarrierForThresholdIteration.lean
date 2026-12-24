/- Reading edition
Constructs a truncated quadratic fixed point for the threshold operator and uses
monotonicity to bound its iterates and prove vanishing beyond a cutoff.
-/

module
public import P.ZeroEstimates.T.ThresholdIterateBasicProperties

@[expose] public section

noncomputable section
namespace ZeroEstimates.ThresholdIteration

namespace QuadraticBarrierBounds

def quadraticBarrier (e : ℝ) (B : ℕ) (i : ℕ) : ℝ := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem doubleLowerThreshold_nonneg2 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ doubleLowerThreshold γ e om i := by
  have h₁ := le_max_right ((shiftedProfile2 γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
  linarith

theorem threshold_mono {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om majorant : ℕ → ℝ} (h : ∀ j, om j ≤ majorant j) (i : ℕ) :
    doubleLowerThreshold γ e om i ≤ doubleLowerThreshold γ' e majorant i := by
  have hp : shiftedProfile2 γ om i ≤ shiftedProfile2 γ' majorant i := by
    unfold shiftedProfile2
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : upperThreshold2 γ e om i ≤ upperThreshold2 γ' e majorant i := by
    unfold upperThreshold2
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : lowerThreshold2 e om i ≤ lowerThreshold2 e majorant i := by
    unfold lowerThreshold2
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [doubleLowerThreshold]
  linarith

theorem clampedPred_quadraticBarrier {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    shiftedProfile2 (2 * e * (2 * B - 1)) (quadraticBarrier e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [shiftedProfile2, ↓reduceIte, quadraticBarrier, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [shiftedProfile2, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, quadraticBarrier, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

theorem threshold_quadraticBarrier {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    doubleLowerThreshold (2 * e * (2 * B - 1)) e (quadraticBarrier e B) i = quadraticBarrier e B i := by
  have hp := clampedPred_quadraticBarrier he hB i
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2]
  rw [hp]
  simp only [quadraticBarrier, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have hConsecutiveProductNonneg : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have hPrevProductNonneg : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left hConsecutiveProductNonneg, max_eq_left hPrevProductNonneg]
    ring
  · have hn : B < i + 2 := by exact_mod_cast h
    have hn' : (B : ℝ) ≤ i + 1 := by exact_mod_cast (show B ≤ i + 1 by omega)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0)]
    have ha : max ((B : ℝ) - i) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have ha0 : 0 ≤ max ((B : ℝ) - i) 0 := le_max_right _ _
    have hsq : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := by nlinarith
    have hX : (2 * e * max ((B : ℝ) - i) 0 ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    have hY : (2 * e * (0 : ℝ) ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by nlinarith
    rw [max_eq_right hX, max_eq_right hY]
    ring

theorem quadraticBarrier_nonneg {e : ℝ} (he : 0 ≤ e) (B i : ℕ) : 0 ≤ quadraticBarrier e B i := by
  unfold quadraticBarrier
  positivity

theorem iterate_nonneg_le_quadraticBarrier {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ thresholdIterate γ e N i ∧ thresholdIterate γ e N i ≤ quadraticBarrier e B i := by
  induction N with
  | zero => intro i; simp only [thresholdIterate, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, quadraticBarrier_nonneg he B i⟩
  | succ N ih =>
    intro i
    have hIterateSucc : thresholdIterate γ e (N + 1) = doubleLowerThreshold γ e (thresholdIterate γ e N) := by
      simp only [thresholdIterate]
      exact Function.iterate_succ_apply' _ _ _
    rw [hIterateSucc]
    refine ⟨doubleLowerThreshold_nonneg2 _ _ _ _, ?_⟩
    calc doubleLowerThreshold γ e (thresholdIterate γ e N) i ≤ doubleLowerThreshold (2 * e * (2 * B - 1)) e (quadraticBarrier e B) i :=
          threshold_mono hγ (fun j => (ih j).2) i
      _ = quadraticBarrier e B i := threshold_quadraticBarrier he hB i

end QuadraticBarrierBounds

theorem iterate_eq_zero_of_cutoff_le {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) {i : ℕ} (hi : B ≤ i) :
    thresholdIterate γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := QuadraticBarrierBounds.iterate_nonneg_le_quadraticBarrier he hB hγ' N i
  have hz : QuadraticBarrierBounds.quadraticBarrier (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [QuadraticBarrierBounds.quadraticBarrier]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end ZeroEstimates.ThresholdIteration
