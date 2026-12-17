/- Reading edition
P.M34558 · How many threshold steps bring the iterate close to the fixed profile?

Let γ ≥ 0 and e > 0. F is the fixed profile of P.M08064, ω_n the n-th iterate from 0, and b the
cutoff `profileCutoff γ e`, so F(i) = ω_n(i) = 0 for i ≥ b. The gap d_n = F − ω_n is nonnegative.

One step (source lines 27–51). If f ≤ g and d = g − f, then
T g(i) − T f(i) ≤ (d(i − 1) + 2 d(i) + d(i + 1))/4, where d(−1) is read as d(0). The gain and the
loss cancel in the difference, and taking positive parts does not increase a nonnegative difference
(19–22).

Barrier (11–15, 56–106). Let M = b + 2, h(i) = M² − (i + 1/2)² and ρ = 1 − 1/(2M²).
· The same average of h equals h(i) − 1/2 (75–83). This includes i = 0, because the missing term
  (−1/2)² equals (1/2)².
· h ≤ M², so h(i) − 1/2 ≤ ρ h(i) (93–106).
· h(i) ≥ 1 for i ≤ b (67–73), and h(i) ≥ 0 for i = b + 1 (60–65).

Rate (108–164). For every n and every i ≤ b + 1, d_n(i) ≤ (γ²/(8e)) ρⁿ h(i). For n = 0 and i < b
this is F(i) ≤ γ²/(8e) together with h(i) ≥ 1. In the induction step the averaged bound for
d_n gains the factor ρ. At i ≥ b both profiles are 0, and for i < b the indices i − 1, i, i + 1
stay in the range.

Number of steps (166–239). Now let B ≥ 2 be an integer, e = 1/(2B + 2), 0 ≤ γ ≤ 7/3 and
γ/(4e) ≤ (B + 5)/2. Then M ≤ B + 4, since B ≥ 2. `sampleCount B` is 2(B + 4)² log(24(B + 4)⁴)
rounded up. For n ≥ `sampleCount B` this gives ρⁿ ≤ exp(−n/(2M²)) ≤ 1/(24(B + 4)⁴), and so
γ² ρⁿ h(i) ≤ e² for i ≤ b. The bound 7/3 enters in this last step, as (7/3)²/24 < 1/4.

Result (243–273). Under these conditions, for n ≥ `sampleCount B` and every i,
  max(γ − 4e(i + 1/2) − e, 0)² ≤ 8e ω_n(i) ≤ max(γ − 4ei, 0)².
The upper bound is that of P.M08064. For the lower bound let x = γ − 4e(i + 1/2). If x ≤ e, the
left side is 0. If x > e, then 8e ω_n(i) ≥ x² − e² ≥ (x − e)². P.M41275 uses this for each term of
the sum defined in P.M38359.
-/

module
public import P.ZeroEstimates.I.InterpolatedQuadraticFixedProfile

@[expose] public section

noncomputable section
namespace ZeroEstimates.RectangleRepresentation

open ZeroEstimates.ThresholdIteration

def barrierRadius (γ e : ℝ) : ℕ := profileCutoff γ e + 2

def quadraticBarrier2 (γ e : ℝ) (i : ℕ) : ℝ := (barrierRadius γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

def contractionFactor (γ e : ℝ) : ℝ := 1 - 1 / (2 * (barrierRadius γ e : ℝ) ^ 2)

namespace Auxiliary33

theorem positive_part_sub_le_sub {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem iterateBound_succ2 (γ e : ℝ) (N : ℕ) : thresholdIterate γ e (N + 1) = doubleLowerThreshold γ e (thresholdIterate γ e N) :=
  Function.iterate_succ_apply' (doubleLowerThreshold γ e) N 0

theorem threshold_sub_le_weighted_average {γ e : ℝ} {om upperProfile : ℕ → ℝ} (h : om ≤ upperProfile) (i : ℕ) :
    doubleLowerThreshold γ e upperProfile i - doubleLowerThreshold γ e om i ≤
      ((upperProfile (i - 1) - om (i - 1)) + 2 * (upperProfile i - om i) + (upperProfile (i + 1) - om (i + 1))) / 4 := by
  have hp : shiftedProfile2 γ upperProfile i - shiftedProfile2 γ om i = upperProfile (i - 1) - om (i - 1) := by
    unfold shiftedProfile2
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : upperThreshold2 γ e upperProfile i - upperThreshold2 γ e om i ≤ ((upperProfile (i - 1) - om (i - 1)) + (upperProfile i - om i)) / 2 := by
    unfold upperThreshold2
    have h1 := h i
    have h2 := h (i - 1)
    have := positive_part_sub_le_sub (a := (shiftedProfile2 γ upperProfile i + upperProfile i) / 2 - e) (b := (shiftedProfile2 γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : lowerThreshold2 e upperProfile i - lowerThreshold2 e om i ≤ ((upperProfile i - om i) + (upperProfile (i + 1) - om (i + 1))) / 2 := by
    unfold lowerThreshold2
    have h1 := h i
    have h2 := h (i + 1)
    have := positive_part_sub_le_sub (a := (upperProfile i + upperProfile (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold doubleLowerThreshold
  linarith

theorem cast_barrierRadius (γ e : ℝ) : (barrierRadius γ e : ℝ) = profileCutoff γ e + 2 := by
  simp only [barrierRadius, Nat.cast_add, Nat.cast_ofNat]

theorem quadraticBarrier_le_radius_sq (γ e : ℝ) (i : ℕ) : quadraticBarrier2 γ e i ≤ (barrierRadius γ e : ℝ) ^ 2 := by
  simp only [quadraticBarrier2]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem quadraticBarrier_nonneg2 {γ e : ℝ} {i : ℕ} (hi : i ≤ profileCutoff γ e + 1) : 0 ≤ quadraticBarrier2 γ e i := by
  simp only [quadraticBarrier2, cast_barrierRadius]
  have hi' : (i : ℝ) ≤ profileCutoff γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ profileCutoff γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ profileCutoff γ e + 2)]

theorem one_le_quadraticBarrier {γ e : ℝ} {i : ℕ} (hi : i ≤ profileCutoff γ e) : 1 ≤ quadraticBarrier2 γ e i := by
  simp only [quadraticBarrier2, cast_barrierRadius]
  have hi' : (i : ℝ) ≤ profileCutoff γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ profileCutoff γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ profileCutoff γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ profileCutoff γ e + 1 / 2)]

theorem quadraticBarrier_average_eq (γ e : ℝ) (i : ℕ) :
    (quadraticBarrier2 γ e (i - 1) + 2 * quadraticBarrier2 γ e i + quadraticBarrier2 γ e (i + 1)) / 4 =
      quadraticBarrier2 γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [quadraticBarrier2, zero_tsub, zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [quadraticBarrier2, Nat.add_sub_cancel]
    push_cast
    ring

theorem contractionFactor_nonneg (γ e : ℝ) : 0 ≤ contractionFactor γ e := by
  simp only [contractionFactor, cast_barrierRadius]
  have h0 : (0 : ℝ) ≤ profileCutoff γ e := by positivity
  have : 1 / (2 * ((profileCutoff γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem quadraticBarrier_sub_half_le (γ e : ℝ) (i : ℕ) :
    quadraticBarrier2 γ e i - 1 / 2 ≤ contractionFactor γ e * quadraticBarrier2 γ e i := by
  have hM : 0 < (barrierRadius γ e : ℝ) ^ 2 := by
    rw [cast_barrierRadius]
    positivity
  have hle := quadraticBarrier_le_radius_sq γ e i
  have hHalf : quadraticBarrier2 γ e i / (2 * (barrierRadius γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : contractionFactor γ e * quadraticBarrier2 γ e i =
      quadraticBarrier2 γ e i - quadraticBarrier2 γ e i / (2 * (barrierRadius γ e : ℝ) ^ 2) := by
    simp only [contractionFactor]
    ring
  linarith

theorem iterate_gap_le_through_cutoff_succ {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ profileCutoff γ e + 1 →
      fixedProfile γ e i - thresholdIterate γ e n i ≤ γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * quadraticBarrier2 γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := contractionFactor_nonneg γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : profileCutoff γ e ≤ i
    · rw [fixedProfile_zero_of_cutoff_le hib, iterateBound_zero_of_cutoff_le hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (quadraticBarrier_nonneg2 hi)
    · push_neg at hib
      have hZero : thresholdIterate γ e 0 i = 0 := rfl
      rw [hZero, sub_zero, pow_zero, mul_one]
      have hsq := scaled_fixedProfile_le_positive_part_sq hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have hSqLe : (max (γ - 4 * e * i) 0) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : fixedProfile γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (one_le_quadraticBarrier hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : profileCutoff γ e ≤ i
    · rw [fixedProfile_zero_of_cutoff_le hib, iterateBound_zero_of_cutoff_le hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (quadraticBarrier_nonneg2 hi)
    · push_neg at hib
      have ht := threshold_sub_le_weighted_average (γ := γ) (e := e) (iterateBound_le_fixedProfile hγ he n) i
      rw [threshold_fixedProfile hγ he] at ht
      rw [iterateBound_succ2]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := quadraticBarrier_average_eq γ e i
      have hr := quadraticBarrier_sub_half_le γ e i
      have hNonneg2 : 0 ≤ γ ^ 2 / (8 * e) * contractionFactor γ e ^ n := mul_nonneg hK (pow_nonneg hρ n)
      calc fixedProfile γ e i - doubleLowerThreshold γ e (thresholdIterate γ e n) i
          ≤ ((fixedProfile γ e (i - 1) - thresholdIterate γ e n (i - 1)) + 2 * (fixedProfile γ e i - thresholdIterate γ e n i) +
              (fixedProfile γ e (i + 1) - thresholdIterate γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * quadraticBarrier2 γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * quadraticBarrier2 γ e i) +
              γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * quadraticBarrier2 γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * contractionFactor γ e ^ n *
              ((quadraticBarrier2 γ e (i - 1) + 2 * quadraticBarrier2 γ e i + quadraticBarrier2 γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * (quadraticBarrier2 γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * (contractionFactor γ e * quadraticBarrier2 γ e i) :=
            mul_le_mul_of_nonneg_left hr hNonneg2
        _ = γ ^ 2 / (8 * e) * contractionFactor γ e ^ (n + 1) * quadraticBarrier2 γ e i := by ring

end Auxiliary33

open Auxiliary33

theorem iterate_gap_le_through_cutoff {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) {i : ℕ}
    (hi : i ≤ profileCutoff γ e) :
    fixedProfile γ e i - thresholdIterate γ e n i ≤ γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * quadraticBarrier2 γ e i :=
  iterate_gap_le_through_cutoff_succ hγ he n i (by omega)

def sampleCount (B : ℕ) : ℕ := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace Auxiliary33

theorem contractionFactor_pow_le_inv {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNonneg37 : 0 ≤ γ)
    (hGamma7 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : sampleCount B ≤ n) :
    contractionFactor γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (barrierRadius γ e : ℝ) with hNEq3
  have hNAux : N = profileCutoff γ e + 2 := cast_barrierRadius γ e
  have hb : (profileCutoff γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold profileCutoff
    exact Nat.floor_le (by have := div_nonneg hNonneg37 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have hNPos : 0 < N := by rw [hNAux]; positivity
  have hNLeP2 : N ≤ P := by rw [hNAux, hP]; linarith
  have hNSqLe : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) hNLeP2 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have hTwoNSqPos : 0 < 2 * N ^ 2 := mul_pos two_pos (pow_pos hNPos 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos hTwoNSqPos
  have hρ : contractionFactor γ e = 1 - x := by simp only [contractionFactor, hx, hNEq3]
  have hOneSubNonneg : 0 ≤ 1 - x := hρ ▸ contractionFactor_nonneg γ e
  have hOneSubXLeExp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hPowLe : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ hOneSubNonneg hOneSubXLeExp n
  rw [← Real.exp_nat_mul] at hPowLe
  have hOneLe : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have hLogNonneg : 0 ≤ Real.log (24 * P ^ 4) := Real.log_nonneg hOneLe
  have hr : 2 * P ^ 2 * Real.log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * Real.log (24 * P ^ 4))
    have h2 : (sampleCount B : ℝ) ≤ n := by exact_mod_cast hn
    unfold sampleCount at h2
    rw [← hP] at h2
    linarith
  have hL : Real.log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ hTwoNSqPos]
    nlinarith [mul_le_mul_of_nonneg_left hNSqLe hLogNonneg]
  have hExpLe : Real.exp (n * -x) ≤ Real.exp (-Real.log (24 * P ^ 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hExpLe
  rw [hρ]
  exact le_trans hPowLe hExpLe

theorem pow_mul_iterate_le_sq {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNonneg37 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (hGamma7 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : sampleCount B ≤ n) {i : ℕ}
    (hi : i ≤ profileCutoff γ e) :
    γ ^ 2 * contractionFactor γ e ^ n * quadraticBarrier2 γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have hPPos : 0 < P := by rw [hP]; positivity
  have hR := contractionFactor_pow_le_inv hB he hNonneg37 hGamma7 hn
  rw [← hP] at hR
  have hNonneg : 0 ≤ quadraticBarrier2 γ e i := quadraticBarrier_nonneg2 (by omega)
  have hb : (profileCutoff γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold profileCutoff
    exact Nat.floor_le (by have := div_nonneg hNonneg37 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have hNLeP2 : (barrierRadius γ e : ℝ) ≤ P := by rw [cast_barrierRadius, hP]; linarith
  have hLePSq : quadraticBarrier2 γ e i ≤ P ^ 2 :=
    le_trans (quadraticBarrier_le_radius_sq γ e i) (pow_le_pow_left₀ (by positivity) hNLeP2 2)
  have s1 : γ ^ 2 * contractionFactor γ e ^ n * quadraticBarrier2 γ e i ≤ γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) hLePSq hNonneg (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have hESq : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have hRatioLe : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [hESq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hGammaSq : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have hSqLe2 : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right hGammaSq (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end Auxiliary33

theorem scaled_iterate_quadratic_bounds {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (hNonneg37 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (hGamma7 : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : sampleCount B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * thresholdIterate γ e n i ∧
      8 * e * thresholdIterate γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hTermNonneg5 : 0 ≤ thresholdIterate γ e n i := iterateBound_nonneg γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (iterateBound_le_fixedProfile hNonneg37 he0 n i) (by positivity))
    (scaled_fixedProfile_le_positive_part_sq hNonneg37 he0 i)⟩
  have hsq := positive_part_sq_le_scaled_fixedProfile hNonneg37 he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ profileCutoff γ e
    · have hr := iterate_gap_le_through_cutoff hNonneg37 he0 n hib
      have hBound := pow_mul_iterate_le_sq hB he hNonneg37 hγ hGamma7 hn hib
      have hCancel5 : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have hDiffBound : 8 * e * (fixedProfile γ e i - thresholdIterate γ e n i) ≤
          γ ^ 2 * contractionFactor γ e ^ n * quadraticBarrier2 γ e i := by
        calc 8 * e * (fixedProfile γ e i - thresholdIterate γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * contractionFactor γ e ^ n * quadraticBarrier2 γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (contractionFactor γ e ^ n * quadraticBarrier2 γ e i) := by ring
          _ = γ ^ 2 * contractionFactor γ e ^ n * quadraticBarrier2 γ e i := by rw [hCancel5]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [fixedProfile_zero_of_cutoff_le hib.le, mul_zero] at hsq
      nlinarith

end ZeroEstimates.RectangleRepresentation
