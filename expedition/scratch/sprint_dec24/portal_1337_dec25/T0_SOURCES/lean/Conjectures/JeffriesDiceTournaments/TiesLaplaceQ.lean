import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Exponential
import Conjectures.JeffriesDiceTournaments.TiesLaplace
import Mathlib.Tactic

/-!
# Jeffries dice ties: quantitative leading Laplace term

`laplace_leading_quant`: under the hypotheses of `laplace_leading`,
`c' / (√n)^(m+1) ≤ |∫_0^r h(η)(1-η²)^n dη|` for large `n`.
-/

open Set MeasureTheory

namespace JeffriesDiceTournaments.Ties

/-- Leading-term Laplace asymptotics: if `h(η) = a η^m + O(η^{m+1})` on `[0,r]`, `a ≠ 0`,
then `∫_0^r h(η) (1-η²)^n dη` has the sign of `a` (in particular is nonzero) for large `n`. -/
theorem laplace_leading_quant {h : ℝ → ℝ} {m : ℕ} {a B r : ℝ} (ha : a ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcont : ContinuousOn h (Set.Icc 0 r))
    (hB : ∀ η ∈ Set.Icc (0:ℝ) r, |h η - a * η ^ m| ≤ B * η ^ (m + 1)) :
    ∃ (N : ℕ) (c' : ℝ), 0 < c' ∧ ∀ n : ℕ, N ≤ n →
      c' / (Real.sqrt n) ^ (m + 1) ≤ |∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n| := by
  obtain ⟨c, hc, hlow⟩ := laplace_lower m
  obtain ⟨C, hC0, hup⟩ := laplace_upper (m + 1)
  have hBnn : 0 ≤ B := by
    have := hB (r) ⟨hr0.le, le_rfl⟩
    have hp : 0 < r ^ (m + 1) := pow_pos hr0 _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans this) hp
  -- need s > max (1/(2r)) (B*C/(|a| c)) ; take N large
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (1 / (2 * r)) (2 * B * C / (|a| * c))) ^ 2)
  refine ⟨N + 1, |a| * c / 2, by positivity, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hNn : (N:ℝ) < n := by exact_mod_cast (by omega : N < n)
  have hsgt : max (1 / (2 * r)) (2 * B * C / (|a| * c)) < s := by
    apply Real.lt_sqrt_of_sq_lt
    linarith
  have hs1 : 1 / (2 * r) < s := lt_of_le_of_lt (le_max_left _ _) hsgt
  have hs2 : 2 * B * C / (|a| * c) < s := lt_of_le_of_lt (le_max_right _ _) hsgt
  have hrs : 1 / (2 * s) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * r)).mp hs1
    nlinarith
  have hlo := hlow n hn1 r hrs hr1
  have hupp := hup n hn1 r hr0.le hr1
  -- difference
  have hcont1 : ContinuousOn (fun η => h η * (1 - η ^ 2) ^ n) (Set.uIcc 0 r) := by
    rw [Set.uIcc_of_le hr0.le]; exact hcont.mul (by fun_prop)
  have hcont2 : Continuous (fun η : ℝ => a * (η ^ m * (1 - η ^ 2) ^ n)) := by fun_prop
  have hcont3 : Continuous (fun η : ℝ => B * (η ^ (m + 1) * (1 - η ^ 2) ^ n)) := by fun_prop
  have hdiff : |(∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n) -
      ∫ η in (0:ℝ)..r, a * (η ^ m * (1 - η ^ 2) ^ n)| ≤
      ∫ η in (0:ℝ)..r, B * (η ^ (m + 1) * (1 - η ^ 2) ^ n) := by
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable) (hcont2.intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hr0.le).trans ?_
    refine intervalIntegral.integral_mono_on hr0.le ?_ (hcont3.intervalIntegrable _ _) ?_
    · exact ((hcont1.sub hcont2.continuousOn).abs).intervalIntegrable
    · intro η hη
      have h1 := hB η hη
      have h2 : 0 ≤ (1 - η ^ 2) ^ n := pow_nonneg (by nlinarith [hη.1, hη.2]) _
      have : |h η * (1 - η ^ 2) ^ n - a * (η ^ m * (1 - η ^ 2) ^ n)| =
          |h η - a * η ^ m| * (1 - η ^ 2) ^ n := by
        rw [← abs_of_nonneg h2, ← abs_mul]; congr 1; rw [abs_of_nonneg h2]; ring
      rw [this]
      calc |h η - a * η ^ m| * (1 - η ^ 2) ^ n ≤ B * η ^ (m + 1) * (1 - η ^ 2) ^ n :=
            mul_le_mul_of_nonneg_right h1 h2
        _ = _ := by ring
  have hBint : ∫ η in (0:ℝ)..r, B * (η ^ (m + 1) * (1 - η ^ 2) ^ n) ≤ B * (C / s ^ (m + 1 + 1)) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hupp hBnn
  have hamain : ∫ η in (0:ℝ)..r, a * (η ^ m * (1 - η ^ 2) ^ n) =
      a * ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n := intervalIntegral.integral_const_mul _ _
  set I := ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n
  set J := ∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n
  have hspm : 0 < s ^ (m + 1) := by positivity
  have hkey : B * (C / s ^ (m + 1 + 1)) ≤ (|a| * c / 2) / s ^ (m + 1) := by
    have e1 : B * (C / s ^ (m + 1 + 1)) = (B * C / s) / s ^ (m + 1) := by
      rw [pow_succ]; field_simp
    rw [e1]
    apply div_le_div_of_nonneg_right _ hspm.le
    rw [div_le_iff₀ hspos]
    rw [div_lt_iff₀ (by positivity)] at hs2
    nlinarith [abs_nonneg a, hc]
  have hIlow : c / s ^ (m + 1) ≤ I := hlo
  have habs : |a| * (c / s ^ (m + 1)) ≤ |a| * I :=
    mul_le_mul_of_nonneg_left hIlow (abs_nonneg a)
  rw [hamain] at hdiff
  have hd2 : |J - a * I| ≤ (|a| * c / 2) / s ^ (m + 1) := hdiff.trans (hBint.trans hkey)
  have hIpos : 0 < I := lt_of_lt_of_le (by positivity) hIlow
  have h3 : |a * I| - |J| ≤ |a * I - J| := abs_sub_abs_le_abs_sub _ _
  rw [abs_sub_comm] at h3
  have h4 : |a * I| = |a| * I := by rw [abs_mul, abs_of_pos hIpos]
  have h5 : |a| * (c / s ^ (m + 1)) = |a| * c / s ^ (m + 1) := by ring
  have h6 : (|a| * c / 2) / s ^ (m + 1) = |a| * c / s ^ (m + 1) / 2 := by ring
  show (|a| * c / 2) / s ^ (m + 1) ≤ |J|
  linarith

end JeffriesDiceTournaments.Ties
