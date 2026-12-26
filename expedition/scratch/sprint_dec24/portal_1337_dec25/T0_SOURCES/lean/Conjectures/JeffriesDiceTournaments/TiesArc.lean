import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Jeffries dice ties: segment estimate and exponential smallness

* `norm_one_sub_sq_le`: `‖τ‖ ≤ 1/2`, `|arg τ| ≤ π/6` give `‖1-τ²‖ ≤ 1 - (3/8)‖τ‖²`.
* `arc_integral_bound`: the arc integral of `im_path_limit` is at most
  `|α| (2 + Cg r) (1 - 3r²/8)^n`.
* `geom_lt_laplace`: `K ρⁿ < c / (√n)^(m+1)` for large `n`, `0 ≤ ρ < 1`.
-/

open Complex Filter Topology

namespace JeffriesDiceTournaments.Ties

/-- Segment estimate: for `‖τ‖ ≤ 1/2` and `|arg τ| ≤ π/6`, `‖1 - τ²‖ ≤ 1 - (3/8)‖τ‖²`. -/
theorem norm_one_sub_sq_le (τ : ℂ) (hr : ‖τ‖ ≤ 1 / 2) (ht : |τ.arg| ≤ Real.pi / 6) :
    ‖1 - τ ^ 2‖ ≤ 1 - 3 / 8 * ‖τ‖ ^ 2 := by
  rcases eq_or_ne τ 0 with rfl | h0
  · simp
  have hn : 0 < ‖τ‖ := norm_pos_iff.mpr h0
  have hcos : Real.sqrt 3 / 2 ≤ Real.cos τ.arg := by
    rw [← Real.cos_pi_div_six, ← Real.cos_abs τ.arg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ht
  have hc2 : 3 / 4 ≤ Real.cos τ.arg ^ 2 := by
    have : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hre : τ.re = ‖τ‖ * Real.cos τ.arg := by
    rw [Complex.cos_arg h0]; field_simp
  have him : τ.im = ‖τ‖ * Real.sin τ.arg := by
    rw [Complex.sin_arg]; field_simp
  have hsc := Real.sin_sq_add_cos_sq τ.arg
  have hsq : ‖1 - τ ^ 2‖ ^ 2 ≤ (1 - 3 / 8 * ‖τ‖ ^ 2) ^ 2 := by
    have e1 : ‖1 - τ ^ 2‖ ^ 2 = (1 - (τ.re ^ 2 - τ.im ^ 2)) ^ 2 + (2 * τ.re * τ.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [pow_two]; ring
    have e2 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [e1]
    have hA : τ.re ^ 2 - τ.im ^ 2 ≥ ‖τ‖ ^ 2 / 2 := by
      rw [hre, him]; nlinarith [sq_nonneg ‖τ‖, mul_nonneg (sq_nonneg ‖τ‖) (sub_nonneg.2 hc2)]
    have hB : (1 - (τ.re ^ 2 - τ.im ^ 2)) ^ 2 + (2 * τ.re * τ.im) ^ 2 =
        1 - 2 * (τ.re ^ 2 - τ.im ^ 2) + ‖τ‖ ^ 4 := by
      have e4 : ‖τ‖ ^ 4 = (τ.re ^ 2 + τ.im ^ 2) ^ 2 := by rw [← e2]; ring
      rw [e4]; ring
    rw [hB]
    have hq : ‖τ‖ ^ 2 ≤ 1 / 4 := by nlinarith
    have hr2 : ‖τ‖ ^ 4 ≤ ‖τ‖ ^ 2 / 4 := by nlinarith [sq_nonneg ‖τ‖]
    nlinarith [sq_nonneg ‖τ‖]
  have : 0 ≤ 1 - 3 / 8 * ‖τ‖ ^ 2 := by nlinarith [sq_nonneg ‖τ‖]
  exact le_of_sq_le_sq (by simpa using hsq) this |> fun h => by simpa using h

/-- The arc integral from `im_path_limit` is exponentially small. -/
theorem arc_integral_bound {Γt : ℂ → ℂ} {r Cg α : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2)
    (hα : |α| ≤ Real.pi / 6) (hG : ∀ τ : ℂ, ‖τ‖ = r → ‖Γt τ‖ ≤ Cg) (n : ℕ) :
    Norm.norm (∫ t in (0:ℝ)..α, (2 / (r * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I)))) ≤
      |α| * (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := by
  have hbd : ∀ t ∈ Set.uIoc (0:ℝ) α, ‖(2 / (r * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I)))‖ ≤ (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := by
    intro t ht
    have hτ : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
    have htabs : |t| ≤ Real.pi / 6 := by
      rcases le_total 0 α with h | h
      · rw [Set.uIoc_of_le h] at ht; rw [abs_of_pos ht.1]; rw [abs_of_nonneg h] at hα; linarith [ht.2]
      · rw [Set.uIoc_of_ge h] at ht; rw [abs_of_nonpos h] at hα; rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have harg : |((r : ℂ) * Complex.exp (t * Complex.I)).arg| ≤ Real.pi / 6 := by
      have hmem : t ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor <;> linarith [Real.pi_pos, abs_le.mp htabs |>.1, abs_le.mp htabs |>.2]
      rw [Complex.arg_real_mul _ hr0, Complex.arg_exp_mul_I]
      rw [(toIocMod_eq_self Real.two_pi_pos).2 (by constructor <;> linarith [hmem.1, hmem.2, Real.pi_pos])]
      exact htabs
    have h1 := norm_one_sub_sq_le _ (by rw [hτ]; exact hr) harg
    rw [hτ] at h1
    have hne : ((r : ℂ) * Complex.exp (t * Complex.I)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hr0.ne') (Complex.exp_ne_zero _)
    have h2 : ‖(1 - ((r : ℂ) * Complex.exp (t * Complex.I)) ^ 2) ^ n‖ ≤ (1 - 3 / 8 * r ^ 2) ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 n
    have h3 : ‖(2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I)))‖
          ≤ 2 + Cg * r := by
      have : (2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I))) =
          2 * Complex.I + Γt (r * Complex.exp (t * Complex.I)) *
            (Complex.I * (r * Complex.exp (t * Complex.I))) := by
        have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        field_simp
      rw [this]
      calc _ ≤ ‖(2:ℂ) * Complex.I‖ + ‖Γt (r * Complex.exp (t * Complex.I)) *
            (Complex.I * (r * Complex.exp (t * Complex.I)))‖ := norm_add_le _ _
        _ ≤ 2 + Cg * r := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, hτ]
          have := hG _ hτ
          norm_num
          nlinarith
    calc _ = ‖(2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I)))‖ *
          ‖(1 - ((r : ℂ) * Complex.exp (t * Complex.I)) ^ 2) ^ n‖ := by
          rw [← norm_mul]; congr 1; ring
      _ ≤ (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n := mul_le_mul h3 h2 (norm_nonneg _)
          (by have := norm_nonneg ((2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
        Γt (r * Complex.exp (t * Complex.I))) * (Complex.I * (r * Complex.exp (t * Complex.I)))); linarith)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := α) (C := (2 + Cg * r) * (1 - 3 / 8 * r ^ 2) ^ n)
    (f := fun t : ℝ => (2 / ((r : ℂ) * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I)))) hbd
  calc _ ≤ _ := this
    _ = _ := by rw [sub_zero]; ring

/-- A geometric decay beats any fixed power-of-`√n` decay. -/
theorem geom_lt_laplace {ρ K c : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hc : 0 < c) (m : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * ρ ^ n < c / (Real.sqrt n) ^ (m + 1) := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one (m + 1) (r := ρ)
    (by rw [abs_of_nonneg hρ0]; exact hρ)
  have h2 := (ht.const_mul |K|).eventually (gt_mem_nhds (show |K| * 0 < c by simp [hc]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp h2
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hle : Real.sqrt n ≤ n := by
    calc Real.sqrt n ≤ Real.sqrt n * Real.sqrt n := by nlinarith [Real.one_le_sqrt.mpr hn1]
      _ = n := Real.mul_self_sqrt (by linarith)
  have hpow : (Real.sqrt n) ^ (m + 1) ≤ (n:ℝ) ^ (m + 1) := pow_le_pow_left₀ hsq.le hle _
  have hh := hN n (le_trans (le_max_left _ _) hn)
  have hpp : 0 < (Real.sqrt n) ^ (m + 1) := by positivity
  rw [lt_div_iff₀ hpp]
  calc K * ρ ^ n * (Real.sqrt n) ^ (m + 1) ≤ |K| * ρ ^ n * (n:ℝ) ^ (m + 1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)) hpow hpp.le
          (by positivity)
    _ = |K| * ((n:ℝ) ^ (m + 1) * ρ ^ n) := by ring
    _ < c := by simpa using hh

end JeffriesDiceTournaments.Ties
