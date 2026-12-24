/- Reading edition
Builds a gap sequence of consecutive iterate differences and a quadratic comparison
profile with geometric decay, showing the comparison bounds the gaps and forces a one-half
gap.
-/

module
public import P.ZeroEstimates.T.ThresholdIterateCoreLemmas
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

noncomputable section
namespace ZeroEstimates.ThresholdIteration.Preliminaries

theorem step_one_eq_weighted_average {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i) (i : ℕ) :
    doubleLowerThreshold 1 0 om i = (shiftedProfile2 1 om i + 2 * om i + om (i + 1)) / 4 := by
  have hp : 0 ≤ shiftedProfile2 1 om i := by
    cases i with
    | zero => rw [clampedPred_zero]; linarith [h 0, le_max_left (1 : ℝ) 0]
    | succ k => rw [clampedPred_succ]; exact h k
  have h0 := h i
  have h1 := h (i + 1)
  simp only [doubleLowerThreshold, upperThreshold2, lowerThreshold2, sub_zero]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

def gapSequence (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => thresholdIterate 1 0 N k - thresholdIterate 1 0 N (k + 1)

theorem gapSequence_nonneg (N k : ℕ) : 0 ≤ gapSequence N k := by
  cases k with
  | zero => simp [gapSequence]
  | succ k => exact sub_nonneg.2 (iterate_antitone le_rfl N (Nat.le_succ k))

theorem gapSequence_succ_eq_average (N k : ℕ) :
    gapSequence (N + 1) (k + 1) = (gapSequence N k + 2 * gapSequence N (k + 1) + gapSequence N (k + 1 + 1)) / 4 := by
  have hn := iterate_nonneg 1 0 N
  simp only [gapSequence, iterate_succ_eq]
  rw [step_one_eq_weighted_average hn, step_one_eq_weighted_average hn, clampedPred_succ]
  cases k with
  | zero => simp only [gapSequence, clampedPred_zero]; rw [max_eq_left zero_le_one]; ring
  | succ m => simp only [gapSequence, clampedPred_succ]; ring

def decayFactor (L : ℕ) : ℝ := 1 - 2 / ((L : ℝ) + 2) ^ 2

def parabolaWeight (L k : ℕ) : ℝ := ((k : ℝ) + 1) * ((L : ℝ) + 1 - k)

def lowerProfile2 (L N k : ℕ) : ℝ := 1 - (k : ℝ) / L - decayFactor L ^ N * parabolaWeight L k / ((L : ℝ) + 1)

theorem decayFactor_nonneg (L : ℕ) : 0 ≤ decayFactor L := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  rw [decayFactor, sub_nonneg, div_le_one (by positivity)]
  nlinarith

theorem parabolaWeight_nonneg {L k : ℕ} (hk : k ≤ L + 1) : 0 ≤ parabolaWeight L k := by
  have : (k : ℝ) ≤ L + 1 := by exact_mod_cast hk
  exact mul_nonneg (by positivity) (by linarith)

theorem four_mul_parabolaWeight_le_sq (L k : ℕ) : 4 * parabolaWeight L k ≤ ((L : ℝ) + 2) ^ 2 := by
  simp only [parabolaWeight]
  nlinarith [sq_nonneg ((L : ℝ) - 2 * k)]

theorem parabolaWeight_average_identity (L k : ℕ) : parabolaWeight L k + 2 * parabolaWeight L (k + 1) + parabolaWeight L (k + 1 + 1) = 4 * parabolaWeight L (k + 1) - 2 := by
  simp only [parabolaWeight]; push_cast; ring

theorem decayFactor_pow_parabola_le_succ (L N k : ℕ) : decayFactor L ^ N * (parabolaWeight L (k + 1) - 1 / 2) ≤ decayFactor L ^ (N + 1) * parabolaWeight L (k + 1) := by
  have hw : 2 / ((L : ℝ) + 2) ^ 2 * parabolaWeight L (k + 1) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [four_mul_parabolaWeight_le_sq L (k + 1)]
  have hr : decayFactor L * parabolaWeight L (k + 1) = parabolaWeight L (k + 1) - 2 / ((L : ℝ) + 2) ^ 2 * parabolaWeight L (k + 1) := by
    unfold decayFactor; ring
  have hp := pow_nonneg (decayFactor_nonneg L) N
  calc decayFactor L ^ N * (parabolaWeight L (k + 1) - 1 / 2) ≤ decayFactor L ^ N * (decayFactor L * parabolaWeight L (k + 1)) :=
        mul_le_mul_of_nonneg_left (by rw [hr]; linarith) hp
    _ = decayFactor L ^ (N + 1) * parabolaWeight L (k + 1) := by rw [pow_succ]; ring

theorem lowerProfile_le_gapSequence (L : ℕ) (hL : 1 ≤ L) (N k : ℕ) (hk : k ≤ L + 1) : lowerProfile2 L N k ≤ gapSequence N k := by
  have hLCastPos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLSuccPos : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  induction N generalizing k with
  | zero =>
    cases k with
    | zero =>
      have := div_nonneg (parabolaWeight_nonneg hk) hLSuccPos.le
      simp only [lowerProfile2, gapSequence, pow_zero, one_mul, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      have hk' : (k : ℝ) + 1 ≤ L + 1 := by exact_mod_cast hk
      have hKCastNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : 1 - ((k + 1 : ℕ) : ℝ) / L ≤ parabolaWeight L (k + 1) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ hLSuccPos, one_sub_div hLCastPos.ne', div_mul_eq_mul_div, div_le_iff₀ hLCastPos]
        simp only [parabolaWeight]
        push_cast
        nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ k + 1 by linarith) hLCastPos.le)
          (show (0 : ℝ) ≤ L + 1 - (k + 1) by linarith)]
      have hg : gapSequence 0 (k + 1) = 0 := by simp [gapSequence, gain_iterate_zero]
      rw [hg]
      simp only [lowerProfile2, pow_zero, one_mul]
      linarith
  | succ N ih =>
    cases k with
    | zero =>
      have := div_nonneg (mul_nonneg (pow_nonneg (decayFactor_nonneg L) (N + 1)) (parabolaWeight_nonneg (Nat.zero_le (L + 1))))
        hLSuccPos.le
      simp only [lowerProfile2, gapSequence, Nat.cast_zero, zero_div, sub_zero]
      linarith
    | succ k =>
      rcases Nat.lt_or_ge k L with hKCompareL | hKCompareL
      · have i0 := ih k (by omega)
        have hIhSucc := ih (k + 1) (by omega)
        have hIhSuccSucc := ih (k + 1 + 1) (by omega)
        have avg : (lowerProfile2 L N k + 2 * lowerProfile2 L N (k + 1) + lowerProfile2 L N (k + 1 + 1)) / 4 =
            1 - ((k + 1 : ℕ) : ℝ) / L - decayFactor L ^ N * (parabolaWeight L (k + 1) - 1 / 2) / ((L : ℝ) + 1) := by
          have hw := parabolaWeight_average_identity L k
          simp only [lowerProfile2]
          push_cast
          linear_combination (-(decayFactor L ^ N) / 4 / ((L : ℝ) + 1)) * hw
        have st := div_le_div_of_nonneg_right (decayFactor_pow_parabola_le_succ L N k) hLSuccPos.le
        rw [gapSequence_succ_eq_average]
        simp only [lowerProfile2]
        linarith
      · have hKCastEqL : (k : ℝ) = L := by exact_mod_cast le_antisymm (by omega) hKCompareL
        have hw : parabolaWeight L (k + 1) = 0 := by simp only [parabolaWeight]; push_cast; rw [hKCastEqL]; ring
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ)  : ℝ) / L := by
          rw [le_div_iff₀ hLCastPos]; push_cast; linarith
        have := gapSequence_nonneg (N + 1) (k        + 1)
        simp only [lowerProfile2, hw, mul_zero, zero_div, sub_zero]
        linarith

theorem decayFactor_pow_cube_bound (L : ℕ) : decayFactor L ^ ((L + 2) ^ 3) * (1 + 2 * ((L : ℝ) + 2)) ≤ 1 := by
  set M : ℝ := (L : ℝ) + 2 with hM
  have hM2 : 2 ≤ M := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  set x : ℝ := 2 / M ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; nlinarith
  have hr : decayFactor L = 1 - x := rfl
  have hCubeMulXEqTwoM : (((L + 2) ^ 3 : ℕ) : ℝ) * x = 2 * M := by
    have hMNeZero : M ≠ 0 := (by linarith : (0 : ℝ) < M).ne'
    rw [hx]; push_cast; rw [← hM]
    first | (field_simp; ring) | field_simp
  have hOneAddMulLePow : 1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x ≤ (1 + x) ^ ((L + 2) ^ 3) := one_add_mul_le_pow (by linarith) _
  have hPowProductLeOne : (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [hr]
  calc (1 - x) ^ ((L + 2) ^ 3) * (1 + 2 * M) = (1 - x) ^ ((L + 2) ^ 3) * (1 + (((L + 2) ^ 3 : ℕ) : ℝ) * x) := by
        rw [hCubeMulXEqTwoM]
    _ ≤ (1 - x) ^ ((L + 2) ^ 3) * (1 + x) ^ ((L + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hOneAddMulLePow (pow_nonneg (by linarith) _)
    _ ≤ 1 := hPowProductLeOne

theorem half_le_gap_of_lt (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ thresholdIterate 1 0 ((4 * j + 2) ^ 3) i - thresholdIterate 1 0 ((4 * j + 2) ^ 3) (i + 1) := by
  have hL : 1 ≤ 4 * j := by omega
  have h := lowerProfile_le_gapSequence (4 * j) hL ((4 * j + 2) ^ 3) (i + 1) (by omega)
  have hg : gapSequence ((4 * j + 2) ^ 3) (i + 1) = thresholdIterate 1 0 ((4 * j + 2) ^ 3) i - thresholdIterate 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    rfl
  rw [← hg]
  refine le_trans ?_ h
  simp only [lowerProfile2]
  have hb := decayFactor_pow_cube_bound (4 * j)
  have hp := pow_nonneg (decayFactor_nonneg (4 * j)) ((4 * j + 2) ^ 3)
  have hw := four_mul_parabolaWeight_le_sq (4 * j) (i + 1)
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
  have hL' : ((4 * j : ℕ) : ℝ) = 4 * j := by norm_num
  rw [hL'] at hb hw ⊢
  set r := decayFactor (4 * j) ^ ((4 * j + 2) ^ 3) with hr
  set w := parabolaWeight (4 * j) (i + 1) with hwDef
  have a1 : r * (4 * j + 2) ^ 2 ≤ 4 * j + 1 := by
    have hM : (0 : ℝ) < 1 + 2 * (4 * j + 2) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hb (sq_nonneg ((4 : ℝ) * j + 2))
    have : r * (4 * j + 2) ^ 2 * (1 + 2 * (4 * j + 2)) ≤ (4 * j + 1) * (1 + 2 * (4 * j + 2)) := by
      nlinarith
    exact le_of_mul_le_mul_right this hM
  have a2 : r * w ≤ r * (4 * j + 2) ^ 2 / 4 := by nlinarith
  have t2 : r * w / (4 * j + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have t1 : ((i + 1 : ℕ) : ℝ) / (4 * j) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * j)]
    push_cast
    linarith
  linarith
end ZeroEstimates.ThresholdIteration.Preliminaries
