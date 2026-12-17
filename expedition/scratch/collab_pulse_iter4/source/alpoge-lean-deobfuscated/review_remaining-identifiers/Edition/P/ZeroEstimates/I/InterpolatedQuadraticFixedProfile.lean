/- Reading edition
P.M08064 · Which fixed profile does iteration from zero approach?

Let γ ≥ 0 and e > 0, and let T be the step of P.M56185. At i ≥ 1, where no positive part cuts,
T f = f says (f(i − 1) − 2 f(i) + f(i + 1))/4 = e. A quadratic with leading coefficient 2e
has second difference 4e, so it solves this equation. It remains to fit the gain at the left end and
the zeros at the right end.

Definitions (source lines 11–18). Write γ/(4e) + 1/2 = b + θ with b the integer part
(`profileCutoff`) and 0 ≤ θ < 1 (`cutoffFraction`). Let q_b(i) = 2e max(b − i − 1, 0)² and
F = (1 − θ) q_b + θ q_(b+1). This F is `fixedProfile γ e`.

T F = F (122–136):
· Let i < b and s = b − i − 1. Then F(i) = 2e((1 − θ)s² + θ(s + 1)²) (45–53), and the left neighbour
  has the same form with s + 1 in place of s (55–69). At i = 0 that neighbour is F(0) + γ. The
  formula still holds there, since γ = 4e(b + θ) − 2e (29–34). This is why the integer and the
  fractional part of γ/(4e) + 1/2 are used.
· The two positive parts are then 2e((1 − θ)s(s + 1) + θ(s + 1)(s + 2)) (91–100) and
  2e((1 − θ)(s − 1)s + θ s(s + 1)) (102–120). Their mean is F(i).
· Let i ≥ b. Then F(i) = 0 and the left neighbour is at most 2eθ (71–89). The averages are at most
  eθ < e, so both positive parts are 0.

Comparison with a parabola, for every i (144–180):
  max(γ − 4e(i + 1/2), 0)² ≤ 8e F(i) ≤ max(γ − 4ei, 0)².
For i < b the left side is 16e²(s + θ)² and the middle is 16e²((s + θ)² + θ(1 − θ)).

Iterates. The start 0 is at most F (138–142), T is monotone and F is fixed, so every iterate is at
most F (182–189). Hence every iterate vanishes at each i ≥ b (191–193). For e > 0 and any real γ, it
vanishes at each i ≥ γ/(4e) + 1/2 (195–199). P.M34558 proves a rate of convergence to F.

Example: γ = 2 and e = 1/4 give b = 2, θ = 1/2 and F = (5/4, 1/4, 0, …). At i = 0 the left neighbour
is 13/4, the two positive parts are 2 and 1/2, and their mean is 5/4.
-/

module
public import P.ZeroEstimates.T.ThresholdIterateRegularity

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration

def profileCutoff (γ e : ℝ) : ℕ := ⌊γ / (4 * e) + 1 / 2⌋₊

def cutoffFraction (γ e : ℝ) : ℝ := Int.fract (γ / (4 * e) + 1 / 2)

def truncatedQuadratic (e : ℝ) (b i : ℕ) : ℝ := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

def fixedProfile (γ e : ℝ) (i : ℕ) : ℝ :=
  (1 - cutoffFraction γ e) * truncatedQuadratic e (profileCutoff γ e) i + cutoffFraction γ e * truncatedQuadratic e (profileCutoff γ e + 1) i

theorem cutoffFraction_bounds {γ e : ℝ} : 0 ≤ cutoffFraction γ e ∧ cutoffFraction γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem cutoff_add_fraction_eq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (profileCutoff γ e : ℝ) + cutoffFraction γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold profileCutoff cutoffFraction
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem gain_eq_of_cutoff_fraction {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((profileCutoff γ e : ℝ) + cutoffFraction γ e) - 2 * e := by
  have hENeZero : e ≠ 0 := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [cutoff_add_fraction_eq hγ he, mul_add, h4]
  ring

theorem fixedProfile_zero_of_cutoff_le {γ e : ℝ} {i : ℕ} (hi : profileCutoff γ e ≤ i) : fixedProfile γ e i = 0 := by
  unfold fixedProfile truncatedQuadratic
  have hb : (profileCutoff γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((profileCutoff γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((profileCutoff γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem fixedProfile_eq_of_cutoff_offset {γ e : ℝ} {j s : ℕ} (h : profileCutoff γ e = j + s + 1) :
    fixedProfile γ e j =
      2 * e * ((1 - cutoffFraction γ e) * (s : ℝ) ^ 2 + cutoffFraction γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold fixedProfile truncatedQuadratic
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

theorem clampedPred_fixedProfile_eq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : profileCutoff γ e = i + s + 1) :
    shiftedProfile2 γ (fixedProfile γ e) i =
      2 * e * ((1 - cutoffFraction γ e) * ((s : ℝ) + 1) ^ 2 + cutoffFraction γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := gain_eq_of_cutoff_fraction hγ he
    have hb : (profileCutoff γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show fixedProfile γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, fixedProfile_eq_of_cutoff_offset hs]
    linear_combination hg
  · show fixedProfile γ e k = _
    rw [fixedProfile_eq_of_cutoff_offset (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem clampedPred_fixedProfile_le_of_cutoff {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i : ℕ} (hi : profileCutoff γ e ≤ i) :
    shiftedProfile2 γ (fixedProfile γ e) i ≤ 2 * e * cutoffFraction γ e := by
  obtain ⟨hy0, hy1⟩ := cutoffFraction_bounds (γ := γ) (e := e)
  rcases i with _ | k
  · have hIndexZero : profileCutoff γ e = 0 := by omega
    have hg := gain_eq_of_cutoff_fraction                    hγ he
    rw [hIndexZero] at hg
    push_cast at hg
    show fixedProfile γ e 0 + max γ 0 ≤        _
    rw [fixedProfile_zero_of_cutoff_le hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show fixedProfile γ e k ≤ _
    by_cases hk : profileCutoff γ e ≤ k
    · rw [fixedProfile_zero_of_cutoff_le hk]
      exact mul_nonneg (by linarith) hy0
    · rw [fixedProfile_eq_of_cutoff_offset (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

theorem upperThreshold_fixedProfile_eq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : profileCutoff γ e = i + s + 1) :
    max ((shiftedProfile2 γ (fixedProfile γ e) i + fixedProfile γ e i) / 2 - e) 0 =
      2 * e * ((1 - cutoffFraction γ e) * ((s : ℝ) * (s + 1)) + cutoffFraction γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := cutoffFraction_bounds (γ := γ) (e := e)
  have hOneSubNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  rw [clampedPred_fixedProfile_eq hγ he hs, fixedProfile_eq_of_cutoff_offset hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le hOneSubNonneg) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

theorem lowerThreshold_fixedProfile_eq {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : profileCutoff γ e = i + s + 1) :
    max ((fixedProfile γ e i + fixedProfile γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - cutoffFraction γ e) * (((s : ℝ) - 1) * s) + cutoffFraction γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := cutoffFraction_bounds (γ := γ) (e := e)
  have hOneSubNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  rcases s with _ | t
  · rw [fixedProfile_eq_of_cutoff_offset (s := 0) hs, fixedProfile_zero_of_cutoff_le (by omega : profileCutoff γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [fixedProfile_eq_of_cutoff_offset hs,
      fixedProfile_eq_of_cutoff_offset (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le hOneSubNonneg) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

theorem threshold_fixedProfile {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    doubleLowerThreshold γ e (fixedProfile γ e) = fixedProfile γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := cutoffFraction_bounds (γ := γ) (e := e)
  show (max ((shiftedProfile2 γ (fixedProfile γ e) i + fixedProfile γ e i) / 2 - e) 0 +
      max ((fixedProfile γ e i + fixedProfile γ e (i + 1)) / 2 - e) 0) / 2 = fixedProfile γ e i
  rcases le_or_gt (profileCutoff γ e) i with hib | hib
  · have hP := clampedPred_fixedProfile_le_of_cutoff hγ he hib
    have hEMulLtE : e * cutoffFraction γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [fixedProfile_zero_of_cutoff_le hib, fixedProfile_zero_of_cutoff_le (by omega : profileCutoff γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, profileCutoff γ e = i + s + 1 := ⟨profileCutoff γ e - i - 1, by omega⟩
    rw [upperThreshold_fixedProfile_eq hγ he hs, lowerThreshold_fixedProfile_eq he hs, fixedProfile_eq_of_cutoff_offset hs]
    ring

theorem fixedProfile_nonneg {γ e : ℝ} (he : 0 < e) (i : ℕ) : 0 ≤ fixedProfile γ e i := by
  obtain ⟨hy0, hy1⟩ := cutoffFraction_bounds (γ := γ) (e := e)
  have hOneSubNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  unfold fixedProfile truncatedQuadratic
  exact add_nonneg (mul_nonneg hOneSubNonneg (by positivity)) (mul_nonneg hy0 (by positivity))

theorem positive_part_sq_le_scaled_fixedProfile {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * fixedProfile γ e i := by
  obtain ⟨hy0, hy1⟩ := cutoffFraction_bounds (γ := γ) (e := e)
  have hOneSubNonneg : 0 ≤ 1 - cutoffFraction γ e := by linarith
  have hg := gain_eq_of_cutoff_fraction hγ he
  rcases le_or_gt (profileCutoff γ e) i with hib | hib
  · have hb : (profileCutoff γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [fixedProfile_zero_of_cutoff_le hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, profileCutoff γ e = i + s + 1 := ⟨profileCutoff γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + cutoffFraction γ e) := by
      linear_combination hg
    rw [fixedProfile_eq_of_cutoff_offset hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 hOneSubNonneg)]

theorem scaled_fixedProfile_le_positive_part_sq {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * fixedProfile γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := cutoffFraction_bounds (γ := γ) (e := e)
  have hg := gain_eq_of_cutoff_fraction hγ he
  rcases le_or_gt (profileCutoff γ e) i with hib | hib
  · rw [fixedProfile_zero_of_cutoff_le hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, profileCutoff γ e = i + s + 1 := ⟨profileCutoff γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + cutoffFraction γ e) + 2 * e := by
      linear_combination hg
    rw [fixedProfile_eq_of_cutoff_offset hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (cutoffFraction γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

theorem iterateBound_le_fixedProfile {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) : thresholdIterate γ e N ≤ fixedProfile γ e := by
  induction N with
  | zero => exact fun i => fixedProfile_nonneg he i
  | succ n ih =>
    have hs : thresholdIterate γ e (n + 1) = doubleLowerThreshold γ e (thresholdIterate γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc doubleLowerThreshold γ e (thresholdIterate γ e n) ≤ doubleLowerThreshold γ e (fixedProfile γ e) := doubleLowerThreshold_mono le_rfl ih
      _ = fixedProfile γ e := threshold_fixedProfile hγ he

theorem iterateBound_zero_of_cutoff_le {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) {i : ℕ}
    (hi : profileCutoff γ e ≤ i) : thresholdIterate γ e N i = 0 :=
  le_antisymm ((iterateBound_le_fixedProfile hγ he N i).trans (fixedProfile_zero_of_cutoff_le hi).le) (iterateBound_nonneg γ e N i)

theorem iterate_eq_zero_of_cutoff_le {γ e : ℝ} (he : 0 < e) (N : ℕ) {i : ℕ} (hi : γ / (4 * e) + 1 / 2 ≤ i) :
    thresholdIterate γ e N i = 0 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [iterateBound_zero_of_gain_nonpos hγ he.le N]
  · exact iterateBound_zero_of_cutoff_le hγ.le he N (Nat.floor_le_of_le hi)

end ZeroEstimates.RectangleRepresentation
