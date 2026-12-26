import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The one-step inequality for the singleton majorant

`core` is the two-variable inequality behind the induction for the alternating-sign sum
near zero.  It is checked on fifteen intervals in `u`, each giving a one-variable
polynomial inequality.
-/

namespace DukesSignedInvolutions

open Real

/-- Cubic Taylor upper bound for the exponential on `[-1, 1]`. -/
noncomputable def expU (x : ℝ) : ℝ := 1 + x + x^2/2 + |x|^3 * (2/9)

lemma exp_le_expU (x : ℝ) (h : |x| ≤ 1) : exp x ≤ expU x := by
  have := Real.exp_bound h (n := 3) (by norm_num)
  have h2 := (abs_le.mp this).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
  norm_num at h2
  unfold expU
  linarith

/-- One interval `a ≤ u ≤ b` of `core`. -/
lemma core_box (a b S t u p x y z : ℝ) (ht0 : 0 < t) (ht : t ≤ 1/2) (hau : a ≤ u)
    (hub : u ≤ b) (ha : 0 ≤ a) (hb : b ≤ 3/2) (hS : sin u ≤ S) (hS0 : 0 ≤ S)
    (hx : x ≤ (3/5 - 9*u/10)*t + u^2/4) (hy : y ≤ (1211/1000 - 173*u/100)*t)
    (hz : z = 3/5 - 9*a/10)
    (hzt : |z| * (1/2) ≤ 1) (hyt : |1211/1000 - 173*a/100| * (1/2) ≤ 1)
    (hp0 : 2*t/(1415/1000 + 138/100*t) ≤ p) (hp1 : p ≤ 2*t/(1414/1000 + t))
    (h0 : (1415/1000 + 138/100*t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
      + 2*t * (S * expU (b^2/4) * expU (z*t)) ≤ 1415/1000 + 138/100*t)
    (h1 : (1414/1000 + t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
      + 2*t * (S * expU (b^2/4) * expU (z*t)) ≤ 1414/1000 + t) :
    p * sin u * exp x + (1-p) * exp y ≤ 1 := by
  have hu0 : 0 ≤ u := ha.trans hau
  have hsin : 0 ≤ sin u :=
    sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [pi_gt_three])
  set H := expU ((1211/1000 - 173*a/100)*t) with hH
  set G := S * expU (b^2/4) * expU (z*t) with hG
  have hzt' : |z*t| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht0]
    exact le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hzt
  have hyt' : |(1211/1000 - 173*a/100)*t| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht0]
    exact le_trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _)) hyt
  have hbb : |b^2/4| ≤ 1 := by
    have hb0 : 0 ≤ b := hu0.trans hub
    have : b^2 ≤ (3/2)^2 := pow_le_pow_left₀ hb0 hb 2
    rw [abs_of_nonneg (by positivity)]; linarith
  have eH : exp y ≤ H := by
    refine le_trans (exp_le_exp.mpr (hy.trans ?_)) (exp_le_expU _ hyt')
    exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have eG : sin u * exp x ≤ G := by
    have h2 : u^2 ≤ b^2 := pow_le_pow_left₀ hu0 hub 2
    have h3 : (3/5 - 9*u/10)*t ≤ z*t := by
      rw [hz]; exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
    have hx' : x ≤ b^2/4 + z*t := by linarith
    have h4 : exp x ≤ expU (b^2/4) * expU (z*t) := by
      refine (exp_le_exp.mpr hx').trans ?_
      rw [exp_add]
      exact mul_le_mul (exp_le_expU _ hbb) (exp_le_expU _ hzt') (exp_nonneg _)
        (le_trans (exp_nonneg _) (exp_le_expU _ hbb))
    rw [hG, mul_assoc]
    exact mul_le_mul hS h4 (exp_nonneg _) hS0
  have d0 : (0:ℝ) < 1415/1000 + 138/100*t := by positivity
  have d1 : (0:ℝ) < 1414/1000 + t := by positivity
  have hp2 : 0 ≤ p := le_trans (by positivity) hp0
  have hp3 : p ≤ 1 := by
    refine hp1.trans ?_
    rw [div_le_one d1]; linarith
  have key : p * G + (1-p) * H ≤ 1 := by
    have e0 : 2*t/(1415/1000 + 138/100*t) * G + (1 - 2*t/(1415/1000 + 138/100*t)) * H ≤ 1 := by
      have : 2*t/(1415/1000 + 138/100*t) * G + (1 - 2*t/(1415/1000 + 138/100*t)) * H =
          ((1415/1000 + 138/100*t - 2*t) * H + 2*t*G) / (1415/1000 + 138/100*t) := by
        field_simp
        ring
      rw [this, div_le_one d0]; exact h0
    have e1 : 2*t/(1414/1000 + t) * G + (1 - 2*t/(1414/1000 + t)) * H ≤ 1 := by
      have : 2*t/(1414/1000 + t) * G + (1 - 2*t/(1414/1000 + t)) * H =
          ((1414/1000 + t - 2*t) * H + 2*t*G) / (1414/1000 + t) := by
        field_simp
        ring
      rw [this, div_le_one d1]; exact h1
    rcases le_total H G with h | h
    · nlinarith only [e1, mul_le_mul_of_nonneg_right hp1 (sub_nonneg.mpr h)]
    · nlinarith only [e0, mul_le_mul_of_nonneg_right hp0 (sub_nonneg.mpr h)]
  have h5 := mul_le_mul_of_nonneg_left eG hp2
  have h6 := mul_le_mul_of_nonneg_left eH (sub_nonneg.mpr hp3)
  rw [← mul_assoc] at h5
  linarith

/-- `sin b` bounded by its Taylor polynomial, for `u ≤ b ≤ 1`. -/
lemma sin_le_taylor {u b : ℝ} (hu : 0 ≤ u) (h : u ≤ b) (hb : b ≤ 1) :
    sin u ≤ b - b^3/6 + b^5 * (1/100) := by
  have hb0 : 0 ≤ b := hu.trans h
  have h1 : sin u ≤ sin b :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three]) h
  have h2 := Real.sin_bound (x := b) (by rwa [abs_of_nonneg hb0])
  rw [abs_of_nonneg hb0] at h2
  have := (abs_le.mp h2).2
  linarith

lemma core (t u p x y : ℝ) (ht0 : 0 < t) (ht : t ≤ 1/2) (hu0 : 0 ≤ u) (hu : u ≤ 3/2)
    (hx : x ≤ (3/5 - 9*u/10)*t + u^2/4) (hy : y ≤ (1211/1000 - 173*u/100)*t)
    (hp0 : 2*t/(1415/1000 + 138/100*t) ≤ p) (hp1 : p ≤ 2*t/(1414/1000 + t)) :
    p * sin u * exp x + (1-p) * exp y ≤ 1 := by
  have h2 : 0 ≤ t * (1/2 - t) := mul_nonneg ht0.le (by linarith)
  have h3 : 0 ≤ t^2 * (1/2 - t) := mul_nonneg (sq_nonneg t) (by linarith)
  have h4 : 0 ≤ t^3 * (1/2 - t) := mul_nonneg (pow_nonneg ht0.le 3) (by linarith)
  have go : ∀ a b : ℝ, 0 ≤ a → a ≤ u → u ≤ b → b ≤ 3/2 → ∀ S : ℝ, sin u ≤ S → 0 ≤ S →
      |3/5 - 9*a/10| * (1/2) ≤ 1 → |1211/1000 - 173*a/100| * (1/2) ≤ 1 →
      ((1415/1000 + 138/100*t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
        + 2*t * (S * expU (b^2/4) * expU ((3/5 - 9*a/10)*t)) ≤ 1415/1000 + 138/100*t) →
      ((1414/1000 + t - 2*t) * expU ((1211/1000 - 173*a/100)*t)
        + 2*t * (S * expU (b^2/4) * expU ((3/5 - 9*a/10)*t)) ≤ 1414/1000 + t) →
      p * sin u * exp x + (1-p) * exp y ≤ 1 :=
    fun a b ha hau hub hb S hS hS0 hz hy' h0 h1 =>
      core_box a b S t u p x y _ ht0 ht hau hub ha hb hS hS0 hx hy rfl hz hy' hp0 hp1 h0 h1
  have h0 : (0:ℝ) ≤ u := hu0
  rcases le_total u (19/500) with h | h38
  · refine go (0) (19/500) (by norm_num) h0 h (by norm_num)
      ((19/500) - (19/500)^3/6 + (19/500)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(3/5)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/5))]; norm_num
    · rw [show |(_:ℝ)| = |(1211/1000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1211/1000))]; norm_num
    · have ey : (1211/1000 - 173*(0)/100 : ℝ) = (1211/1000) := by norm_num
      have ez : (3/5 - 9*(0)/10 : ℝ) = (3/5) := by norm_num
      have eb : ((19/500)^2/4 : ℝ) = (361/1000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1211/1000)) t, abs_mul ((3/5)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1211/1000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/5)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/1000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(0)/100 : ℝ) = (1211/1000) := by norm_num
      have ez : (3/5 - 9*(0)/10 : ℝ) = (3/5) := by norm_num
      have eb : ((19/500)^2/4 : ℝ) = (361/1000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1211/1000)) t, abs_mul ((3/5)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1211/1000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/5)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/1000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (11/125) with h | h88
  · refine go (19/500) (11/125) (by norm_num) h38 h (by norm_num)
      ((11/125) - (11/125)^3/6 + (11/125)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(2829/5000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2829/5000))]; norm_num
    · rw [show |(_:ℝ)| = |(57263/50000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (57263/50000))]; norm_num
    · have ey : (1211/1000 - 173*(19/500)/100 : ℝ) = (57263/50000) := by norm_num
      have ez : (3/5 - 9*(19/500)/10 : ℝ) = (2829/5000) := by norm_num
      have eb : ((11/125)^2/4 : ℝ) = (121/62500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((57263/50000)) t, abs_mul ((2829/5000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (57263/50000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2829/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (121/62500))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(19/500)/100 : ℝ) = (57263/50000) := by norm_num
      have ez : (3/5 - 9*(19/500)/10 : ℝ) = (2829/5000) := by norm_num
      have eb : ((11/125)^2/4 : ℝ) = (121/62500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((57263/50000)) t, abs_mul ((2829/5000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (57263/50000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2829/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (121/62500))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (153/1000) with h | h153
  · refine go (11/125) (153/1000) (by norm_num) h88 h (by norm_num)
      ((153/1000) - (153/1000)^3/6 + (153/1000)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(651/1250)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (651/1250))]; norm_num
    · rw [show |(_:ℝ)| = |(26469/25000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (26469/25000))]; norm_num
    · have ey : (1211/1000 - 173*(11/125)/100 : ℝ) = (26469/25000) := by norm_num
      have ez : (3/5 - 9*(11/125)/10 : ℝ) = (651/1250) := by norm_num
      have eb : ((153/1000)^2/4 : ℝ) = (23409/4000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((26469/25000)) t, abs_mul ((651/1250)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (26469/25000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (651/1250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (23409/4000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(11/125)/100 : ℝ) = (26469/25000) := by norm_num
      have ez : (3/5 - 9*(11/125)/10 : ℝ) = (651/1250) := by norm_num
      have eb : ((153/1000)^2/4 : ℝ) = (23409/4000000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((26469/25000)) t, abs_mul ((651/1250)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (26469/25000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (651/1250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (23409/4000000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (59/250) with h | h236
  · refine go (153/1000) (59/250) (by norm_num) h153 h (by norm_num)
      ((59/250) - (59/250)^3/6 + (59/250)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(4623/10000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4623/10000))]; norm_num
    · rw [show |(_:ℝ)| = |(94631/100000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (94631/100000))]; norm_num
    · have ey : (1211/1000 - 173*(153/1000)/100 : ℝ) = (94631/100000) := by norm_num
      have ez : (3/5 - 9*(153/1000)/10 : ℝ) = (4623/10000) := by norm_num
      have eb : ((59/250)^2/4 : ℝ) = (3481/250000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((94631/100000)) t, abs_mul ((4623/10000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (94631/100000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4623/10000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3481/250000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(153/1000)/100 : ℝ) = (94631/100000) := by norm_num
      have ez : (3/5 - 9*(153/1000)/10 : ℝ) = (4623/10000) := by norm_num
      have eb : ((59/250)^2/4 : ℝ) = (3481/250000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((94631/100000)) t, abs_mul ((4623/10000)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (94631/100000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4623/10000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3481/250000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (17/50) with h | h340
  · refine go (59/250) (17/50) (by norm_num) h236 h (by norm_num)
      ((17/50) - (17/50)^3/6 + (17/50)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(969/2500)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (969/2500))]; norm_num
    · rw [show |(_:ℝ)| = |(5017/6250)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (5017/6250))]; norm_num
    · have ey : (1211/1000 - 173*(59/250)/100 : ℝ) = (5017/6250) := by norm_num
      have ez : (3/5 - 9*(59/250)/10 : ℝ) = (969/2500) := by norm_num
      have eb : ((17/50)^2/4 : ℝ) = (289/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((5017/6250)) t, abs_mul ((969/2500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (5017/6250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (969/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (289/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(59/250)/100 : ℝ) = (5017/6250) := by norm_num
      have ez : (3/5 - 9*(59/250)/10 : ℝ) = (969/2500) := by norm_num
      have eb : ((17/50)^2/4 : ℝ) = (289/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((5017/6250)) t, abs_mul ((969/2500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (5017/6250)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (969/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (289/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (19/40) with h | h475
  · refine go (17/50) (19/40) (by norm_num) h340 h (by norm_num)
      ((19/40) - (19/40)^3/6 + (19/40)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(147/500)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (147/500))]; norm_num
    · rw [show |(_:ℝ)| = |(1557/2500)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/2500))]; norm_num
    · have ey : (1211/1000 - 173*(17/50)/100 : ℝ) = (1557/2500) := by norm_num
      have ez : (3/5 - 9*(17/50)/10 : ℝ) = (147/500) := by norm_num
      have eb : ((19/40)^2/4 : ℝ) = (361/6400) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/2500)) t, abs_mul ((147/500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (147/500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/6400))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(17/50)/100 : ℝ) = (1557/2500) := by norm_num
      have ez : (3/5 - 9*(17/50)/10 : ℝ) = (147/500) := by norm_num
      have eb : ((19/40)^2/4 : ℝ) = (361/6400) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/2500)) t, abs_mul ((147/500)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/2500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (147/500)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (361/6400))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (16/25) with h | h640
  · refine go (19/40) (16/25) (by norm_num) h475 h (by norm_num)
      ((16/25) - (16/25)^3/6 + (16/25)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(69/400)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (69/400))]; norm_num
    · rw [show |(_:ℝ)| = |(1557/4000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/4000))]; norm_num
    · have ey : (1211/1000 - 173*(19/40)/100 : ℝ) = (1557/4000) := by norm_num
      have ez : (3/5 - 9*(19/40)/10 : ℝ) = (69/400) := by norm_num
      have eb : ((16/25)^2/4 : ℝ) = (64/625) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/4000)) t, abs_mul ((69/400)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/4000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (69/400)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (64/625))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(19/40)/100 : ℝ) = (1557/4000) := by norm_num
      have ez : (3/5 - 9*(19/40)/10 : ℝ) = (69/400) := by norm_num
      have eb : ((16/25)^2/4 : ℝ) = (64/625) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((1557/4000)) t, abs_mul ((69/400)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1557/4000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (69/400)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (64/625))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (81/100) with h | h810
  · refine go (16/25) (81/100) (by norm_num) h640 h (by norm_num)
      ((81/100) - (81/100)^3/6 + (81/100)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(3/125)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/125))]; norm_num
    · rw [show |(_:ℝ)| = |(519/5000)| by norm_num, abs_of_nonneg (by norm_num : (0:ℝ) ≤ (519/5000))]; norm_num
    · have ey : (1211/1000 - 173*(16/25)/100 : ℝ) = (519/5000) := by norm_num
      have ez : (3/5 - 9*(16/25)/10 : ℝ) = (3/125) := by norm_num
      have eb : ((81/100)^2/4 : ℝ) = (6561/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((519/5000)) t, abs_mul ((3/125)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (519/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/125)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (6561/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(16/25)/100 : ℝ) = (519/5000) := by norm_num
      have ez : (3/5 - 9*(16/25)/10 : ℝ) = (3/125) := by norm_num
      have eb : ((81/100)^2/4 : ℝ) = (6561/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((519/5000)) t, abs_mul ((3/125)) t, abs_of_pos ht0,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (519/5000)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (3/125)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (6561/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (49/50) with h | h980
  · refine go (81/100) (49/50) (by norm_num) h810 h (by norm_num)
      ((49/50) - (49/50)^3/6 + (49/50)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-129/1000)| by norm_num, abs_of_nonpos (by norm_num : (-129/1000) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-1903/10000)| by norm_num, abs_of_nonpos (by norm_num : (-1903/10000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(81/100)/100 : ℝ) = (-1903/10000) := by norm_num
      have ez : (3/5 - 9*(81/100)/10 : ℝ) = (-129/1000) := by norm_num
      have eb : ((49/50)^2/4 : ℝ) = (2401/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1903/10000)) t, abs_mul ((-129/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1903/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-129/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2401/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(81/100)/100 : ℝ) = (-1903/10000) := by norm_num
      have ez : (3/5 - 9*(81/100)/10 : ℝ) = (-129/1000) := by norm_num
      have eb : ((49/50)^2/4 : ℝ) = (2401/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1903/10000)) t, abs_mul ((-129/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1903/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-129/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2401/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (1) with h | h1000
  · refine go (49/50) (1) (by norm_num) h980 h (by norm_num)
      ((1) - (1)^3/6 + (1)^5 * (1/100)) (sin_le_taylor hu0 h (by norm_num))
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-141/500)| by norm_num, abs_of_nonpos (by norm_num : (-141/500) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-1211/2500)| by norm_num, abs_of_nonpos (by norm_num : (-1211/2500) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(49/50)/100 : ℝ) = (-1211/2500) := by norm_num
      have ez : (3/5 - 9*(49/50)/10 : ℝ) = (-141/500) := by norm_num
      have eb : ((1)^2/4 : ℝ) = (1/4) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1211/2500)) t, abs_mul ((-141/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1211/2500) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-141/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/4))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(49/50)/100 : ℝ) = (-1211/2500) := by norm_num
      have ez : (3/5 - 9*(49/50)/10 : ℝ) = (-141/500) := by norm_num
      have eb : ((1)^2/4 : ℝ) = (1/4) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-1211/2500)) t, abs_mul ((-141/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-1211/2500) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-141/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1/4))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (107/100) with h | h1070
  · refine go (1) (107/100) (by norm_num) h1000 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-3/10)| by norm_num, abs_of_nonpos (by norm_num : (-3/10) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-519/1000)| by norm_num, abs_of_nonpos (by norm_num : (-519/1000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(1)/100 : ℝ) = (-519/1000) := by norm_num
      have ez : (3/5 - 9*(1)/10 : ℝ) = (-3/10) := by norm_num
      have eb : ((107/100)^2/4 : ℝ) = (11449/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-519/1000)) t, abs_mul ((-3/10)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-519/1000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-3/10) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (11449/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(1)/100 : ℝ) = (-519/1000) := by norm_num
      have ez : (3/5 - 9*(1)/10 : ℝ) = (-3/10) := by norm_num
      have eb : ((107/100)^2/4 : ℝ) = (11449/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-519/1000)) t, abs_mul ((-3/10)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-519/1000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-3/10) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (11449/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (119/100) with h | h1190
  · refine go (107/100) (119/100) (by norm_num) h1070 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-363/1000)| by norm_num, abs_of_nonpos (by norm_num : (-363/1000) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-6401/10000)| by norm_num, abs_of_nonpos (by norm_num : (-6401/10000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(107/100)/100 : ℝ) = (-6401/10000) := by norm_num
      have ez : (3/5 - 9*(107/100)/10 : ℝ) = (-363/1000) := by norm_num
      have eb : ((119/100)^2/4 : ℝ) = (14161/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-6401/10000)) t, abs_mul ((-363/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-6401/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-363/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (14161/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(107/100)/100 : ℝ) = (-6401/10000) := by norm_num
      have ez : (3/5 - 9*(107/100)/10 : ℝ) = (-363/1000) := by norm_num
      have eb : ((119/100)^2/4 : ℝ) = (14161/40000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-6401/10000)) t, abs_mul ((-363/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-6401/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-363/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (14161/40000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (67/50) with h | h1340
  · refine go (119/100) (67/50) (by norm_num) h1190 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-471/1000)| by norm_num, abs_of_nonpos (by norm_num : (-471/1000) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-8477/10000)| by norm_num, abs_of_nonpos (by norm_num : (-8477/10000) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(119/100)/100 : ℝ) = (-8477/10000) := by norm_num
      have ez : (3/5 - 9*(119/100)/10 : ℝ) = (-471/1000) := by norm_num
      have eb : ((67/50)^2/4 : ℝ) = (4489/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-8477/10000)) t, abs_mul ((-471/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-8477/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-471/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4489/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(119/100)/100 : ℝ) = (-8477/10000) := by norm_num
      have ez : (3/5 - 9*(119/100)/10 : ℝ) = (-471/1000) := by norm_num
      have eb : ((67/50)^2/4 : ℝ) = (4489/10000) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-8477/10000)) t, abs_mul ((-471/1000)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-8477/10000) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-471/1000) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4489/10000))]
      nlinarith only [ht0, ht, h2, h3, h4]
  rcases le_total u (37/25) with h | h1480
  · refine go (67/50) (37/25) (by norm_num) h1340 h (by norm_num)
      1 (sin_le_one u)
      (by norm_num) ?_ ?_ ?_ ?_
    · rw [show |(_:ℝ)| = |(-303/500)| by norm_num, abs_of_nonpos (by norm_num : (-303/500) ≤ (0:ℝ))]; norm_num
    · rw [show |(_:ℝ)| = |(-692/625)| by norm_num, abs_of_nonpos (by norm_num : (-692/625) ≤ (0:ℝ))]; norm_num
    · have ey : (1211/1000 - 173*(67/50)/100 : ℝ) = (-692/625) := by norm_num
      have ez : (3/5 - 9*(67/50)/10 : ℝ) = (-303/500) := by norm_num
      have eb : ((37/25)^2/4 : ℝ) = (1369/2500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-692/625)) t, abs_mul ((-303/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-692/625) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-303/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1369/2500))]
      nlinarith only [ht0, ht, h2, h3, h4]
    · have ey : (1211/1000 - 173*(67/50)/100 : ℝ) = (-692/625) := by norm_num
      have ez : (3/5 - 9*(67/50)/10 : ℝ) = (-303/500) := by norm_num
      have eb : ((37/25)^2/4 : ℝ) = (1369/2500) := by norm_num
      rw [ey, ez, eb]
      unfold expU
      rw [abs_mul ((-692/625)) t, abs_mul ((-303/500)) t, abs_of_pos ht0,
        abs_of_nonpos (by norm_num : (-692/625) ≤ (0:ℝ)),
        abs_of_nonpos (by norm_num : (-303/500) ≤ (0:ℝ)),
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1369/2500))]
      nlinarith only [ht0, ht, h2, h3, h4]
  have h : u ≤ (3/2) := by linarith
  refine go (37/25) (3/2) (by norm_num) h1480 h (by norm_num)
    1 (sin_le_one u)
    (by norm_num) ?_ ?_ ?_ ?_
  · rw [show |(_:ℝ)| = |(-183/250)| by norm_num, abs_of_nonpos (by norm_num : (-183/250) ≤ (0:ℝ))]; norm_num
  · rw [show |(_:ℝ)| = |(-6747/5000)| by norm_num, abs_of_nonpos (by norm_num : (-6747/5000) ≤ (0:ℝ))]; norm_num
  · have ey : (1211/1000 - 173*(37/25)/100 : ℝ) = (-6747/5000) := by norm_num
    have ez : (3/5 - 9*(37/25)/10 : ℝ) = (-183/250) := by norm_num
    have eb : ((3/2)^2/4 : ℝ) = (9/16) := by norm_num
    rw [ey, ez, eb]
    unfold expU
    rw [abs_mul ((-6747/5000)) t, abs_mul ((-183/250)) t, abs_of_pos ht0,
      abs_of_nonpos (by norm_num : (-6747/5000) ≤ (0:ℝ)),
      abs_of_nonpos (by norm_num : (-183/250) ≤ (0:ℝ)),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ (9/16))]
    nlinarith only [ht0, ht, h2, h3, h4]
  · have ey : (1211/1000 - 173*(37/25)/100 : ℝ) = (-6747/5000) := by norm_num
    have ez : (3/5 - 9*(37/25)/10 : ℝ) = (-183/250) := by norm_num
    have eb : ((3/2)^2/4 : ℝ) = (9/16) := by norm_num
    rw [ey, ez, eb]
    unfold expU
    rw [abs_mul ((-6747/5000)) t, abs_mul ((-183/250)) t, abs_of_pos ht0,
      abs_of_nonpos (by norm_num : (-6747/5000) ≤ (0:ℝ)),
      abs_of_nonpos (by norm_num : (-183/250) ≤ (0:ℝ)),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ (9/16))]
    nlinarith only [ht0, ht, h2, h3, h4]

end DukesSignedInvolutions
