import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Jeffries dice ties: Laplace-type integrals

* `laplace_upper`: `∫_0^r η^m (1-η²)^n dη ≤ C_m / (√n)^(m+1)` for `0 ≤ r ≤ 1`.
* `laplace_lower`: `≥ c_m / (√n)^(m+1)` when `r ≥ 1/(2√n)`.
* `laplace_leading`: if `h(η) = a η^m + O(η^(m+1))` on `[0,r]` with `a ≠ 0`, then
  `a ∫_0^r h(η)(1-η²)^n dη > 0` for all large `n` (the first nonzero coefficient dominates).
-/

open Set MeasureTheory

namespace JeffriesDiceTournaments.Ties

theorem pow_one_sub_le_exp (x : ℝ) (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ Real.exp (-(n * x)) := by
  have h := Real.one_sub_le_exp_neg x
  calc (1 - x) ^ n ≤ (Real.exp (-x)) ^ n := pow_le_pow_left₀ (by linarith) h n
    _ = Real.exp (-(n * x)) := by rw [← Real.exp_nat_mul]; ring_nf

theorem gauss_moment_integrableOn (m : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-(x ^ 2))) (Ioi 0) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (m : ℝ)) (by
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith)).integrableOn (s := Ioi 0)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast]; ring_nf

/-- Upper bound for the Laplace-type integrals. -/
theorem laplace_upper (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n ≤ C / (Real.sqrt n) ^ (m + 1) := by
  set M := ∫ x in Ioi (0:ℝ), x ^ m * Real.exp (-(x ^ 2)) with hM
  have hM0 : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi (fun x hx => by
    have : 0 ≤ x := le_of_lt hx
    positivity)
  refine ⟨M, hM0, fun n hn r hr0 hr1 => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn'.le
  -- pointwise bound
  have hpt : ∀ η ∈ Icc (0:ℝ) r, η ^ m * (1 - η ^ 2) ^ n ≤ η ^ m * Real.exp (-(n * η ^ 2)) := by
    intro η hη
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hη.1 _)
    exact pow_one_sub_le_exp (η ^ 2) (by nlinarith [hη.1, hη.2]) n
  have hcont1 : ContinuousOn (fun η : ℝ => η ^ m * (1 - η ^ 2) ^ n) (uIcc 0 r) := by fun_prop
  have hcont2 : Continuous (fun η : ℝ => η ^ m * Real.exp (-(n * η ^ 2))) := by fun_prop
  have h1 : ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n ≤
      ∫ η in (0:ℝ)..r, η ^ m * Real.exp (-(n * η ^ 2)) :=
    intervalIntegral.integral_mono_on hr0 (hcont1.intervalIntegrable)
      (hcont2.intervalIntegrable _ _) hpt
  -- substitution
  have h2 : ∫ η in (0:ℝ)..r, η ^ m * Real.exp (-(n * η ^ 2)) =
      (s ^ (m + 1))⁻¹ * ∫ x in (0:ℝ)..(s * r), x ^ m * Real.exp (-(x ^ 2)) := by
    have := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ => x ^ m * Real.exp (-(x ^ 2))) (a := 0) (b := r) hspos.ne'
    simp only [mul_zero] at this
    rw [← hs2]
    have e : ∀ η : ℝ, η ^ m * Real.exp (-(s ^ 2 * η ^ 2)) =
        (s ^ m)⁻¹ * ((s * η) ^ m * Real.exp (-((s * η) ^ 2))) := by
      intro η
      rw [mul_pow, mul_pow]
      have : (s ^ m)⁻¹ * (s ^ m * η ^ m * Real.exp (-(s ^ 2 * η ^ 2))) =
          η ^ m * Real.exp (-(s ^ 2 * η ^ 2)) := by
        field_simp
      rw [← this]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, this, smul_eq_mul, pow_succ]
    field_simp
  have h3 : ∫ x in (0:ℝ)..(s * r), x ^ m * Real.exp (-(x ^ 2)) ≤ M := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_mono_set (gauss_moment_integrableOn m) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have : 0 ≤ x := le_of_lt hx
      positivity
    · exact Filter.Eventually.of_forall Ioc_subset_Ioi_self
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ (s ^ (m + 1))⁻¹ * M := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = M / s ^ (m + 1) := by rw [inv_mul_eq_div]

/-- Lower bound for the Laplace-type integrals. -/
theorem laplace_lower (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 1 / (2 * Real.sqrt n) ≤ r →
    r ≤ 1 → c / (Real.sqrt n) ^ (m + 1) ≤ ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n := by
  refine ⟨(3/4) * (1 / 2) ^ (m + 1) / (m + 1), by positivity, fun n hn r hr hr1 => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn'.le
  set t := 1 / (2 * s) with ht
  have htpos : 0 < t := by positivity
  have htr : t ≤ r := hr
  have hnn : ∀ η ∈ Set.uIcc (0:ℝ) r, 0 ≤ η ^ m * (1 - η ^ 2) ^ n := by
    intro η hη
    rw [Set.uIcc_of_le (htpos.le.trans htr)] at hη
    have : η ^ 2 ≤ 1 := by nlinarith [hη.1, hη.2]
    exact mul_nonneg (pow_nonneg hη.1 _) (pow_nonneg (by linarith) _)
  have hsplit : ∫ η in (0:ℝ)..t, η ^ m * (1 - η ^ 2) ^ n ≤ ∫ η in (0:ℝ)..r, η ^ m * (1 - η ^ 2) ^ n := by
    apply intervalIntegral.integral_mono_interval le_rfl htpos.le htr
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
      exact hnn η (by rw [Set.uIcc_of_le (htpos.le.trans htr)]; exact ⟨hη.1.le, hη.2⟩)
    · exact (by fun_prop : ContinuousOn (fun η : ℝ => η ^ m * (1 - η ^ 2) ^ n) (Set.uIcc 0 r)).intervalIntegrable
  have hlow : ∀ η ∈ Set.uIcc (0:ℝ) t, (3/4) * η ^ m ≤ η ^ m * (1 - η ^ 2) ^ n := by
    intro η hη
    rw [Set.uIcc_of_le htpos.le] at hη
    have hη2 : η ^ 2 ≤ t ^ 2 := by nlinarith [hη.1, hη.2]
    have ht2 : (n:ℝ) * t ^ 2 = 1 / 4 := by
      rw [ht, ← hs2]; field_simp; ring
    have hb : 1 + (n:ℝ) * (-(η ^ 2)) ≤ (1 + (-(η ^ 2))) ^ n :=
      one_add_mul_le_pow (by nlinarith [sq_nonneg η, hη2, htpos, hη.2, hr1, htr]) n
    have : (3/4 : ℝ) ≤ (1 - η ^ 2) ^ n := by
      have : (n:ℝ) * η ^ 2 ≤ 1 / 4 := by rw [← ht2]; exact mul_le_mul_of_nonneg_left hη2 hn'.le
      have e : 1 + (-(η ^ 2)) = 1 - η ^ 2 := by ring
      rw [e] at hb; linarith
    calc (3/4) * η ^ m = η ^ m * (3/4) := by ring
      _ ≤ η ^ m * (1 - η ^ 2) ^ n := mul_le_mul_of_nonneg_left this (pow_nonneg hη.1 _)
  have hint : ∫ η in (0:ℝ)..t, (3/4) * η ^ m ≤ ∫ η in (0:ℝ)..t, η ^ m * (1 - η ^ 2) ^ n :=
    intervalIntegral.integral_mono_on htpos.le ((by fun_prop : Continuous fun η : ℝ => (3/4) * η ^ m).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun η : ℝ => η ^ m * (1 - η ^ 2) ^ n).intervalIntegrable _ _)
      (fun η hη => hlow η (by rw [Set.uIcc_of_le htpos.le]; exact hη))
  have hval : ∫ η in (0:ℝ)..t, (3/4) * η ^ m = (3/4) * (t ^ (m + 1) / (m + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; simp
  have htp : t ^ (m + 1) = (1 / 2) ^ (m + 1) / s ^ (m + 1) := by
    rw [ht, div_pow, div_pow, mul_pow, one_pow]; field_simp
  calc (3/4) * (1 / 2) ^ (m + 1) / (m + 1) / s ^ (m + 1) = (3/4) * (t ^ (m + 1) / (m + 1)) := by
        rw [htp]; field_simp
    _ = _ := hval.symm
    _ ≤ _ := hint
    _ ≤ _ := hsplit

/-- Leading-term Laplace asymptotics: if `h(η) = a η^m + O(η^{m+1})` on `[0,r]`, `a ≠ 0`,
then `∫_0^r h(η) (1-η²)^n dη` has the sign of `a` (in particular is nonzero) for large `n`. -/
theorem laplace_leading {h : ℝ → ℝ} {m : ℕ} {a B r : ℝ} (ha : a ≠ 0) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcont : ContinuousOn h (Set.Icc 0 r))
    (hB : ∀ η ∈ Set.Icc (0:ℝ) r, |h η - a * η ^ m| ≤ B * η ^ (m + 1)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < a * ∫ η in (0:ℝ)..r, h η * (1 - η ^ 2) ^ n := by
  obtain ⟨c, hc, hlow⟩ := laplace_lower m
  obtain ⟨C, hC0, hup⟩ := laplace_upper (m + 1)
  have hBnn : 0 ≤ B := by
    have := hB (r) ⟨hr0.le, le_rfl⟩
    have hp : 0 < r ^ (m + 1) := pow_pos hr0 _
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans this) hp
  -- need s > max (1/(2r)) (B*C/(|a| c)) ; take N large
  obtain ⟨N, hN⟩ := exists_nat_gt ((max (1 / (2 * r)) (B * C / (|a| * c))) ^ 2)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn1
  set s := Real.sqrt n with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hn'
  have hNn : (N:ℝ) < n := by exact_mod_cast (by omega : N < n)
  have hsgt : max (1 / (2 * r)) (B * C / (|a| * c)) < s := by
    apply Real.lt_sqrt_of_sq_lt
    linarith
  have hs1 : 1 / (2 * r) < s := lt_of_le_of_lt (le_max_left _ _) hsgt
  have hs2 : B * C / (|a| * c) < s := lt_of_le_of_lt (le_max_right _ _) hsgt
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
  have hkey : B * (C / s ^ (m + 1 + 1)) < |a| * (c / s ^ (m + 1)) := by
    have e1 : B * (C / s ^ (m + 1 + 1)) = (B * C / s) / s ^ (m + 1) := by
      rw [pow_succ]; field_simp
    have e2 : |a| * (c / s ^ (m + 1)) = (|a| * c) / s ^ (m + 1) := by ring
    rw [e1, e2]
    apply div_lt_div_of_pos_right _ hspm
    rw [div_lt_iff₀ hspos]
    rw [div_lt_iff₀ (by positivity)] at hs2
    linarith
  have hIlow : c / s ^ (m + 1) ≤ I := hlo
  have habs : |a| * (c / s ^ (m + 1)) ≤ |a| * I :=
    mul_le_mul_of_nonneg_left hIlow (abs_nonneg a)
  rw [hamain] at hdiff
  have hd2 : |J - a * I| < |a| * I := by
    calc |J - a * I| ≤ _ := hdiff
      _ ≤ _ := hBint
      _ < |a| * (c / s ^ (m + 1)) := hkey
      _ ≤ |a| * I := habs
  have hIpos : 0 < I := lt_of_lt_of_le (by positivity) hIlow
  -- a * J > 0
  have hlt : |J - a * I| < |a * I| := by rwa [abs_mul, abs_of_pos hIpos]
  have : 0 < a * (a * I) := by
    have hpos : 0 < a * a * I := mul_pos (mul_self_pos.mpr ha) hIpos
    linarith
  have hab : |a * I - J| < |a * I| := by rwa [abs_sub_comm]
  have := (abs_sub_lt_iff.mp hab)
  have hsq : (a * I) * (a * I) > 0 := mul_self_pos.mpr (mul_ne_zero ha hIpos.ne')
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have haI : a * I < 0 := mul_neg_of_neg_of_pos hneg hIpos
    rw [abs_of_neg haI] at this
    nlinarith [this.1, this.2]
  · have haI : 0 < a * I := mul_pos hpos hIpos
    rw [abs_of_pos haI] at this
    nlinarith [this.1, this.2]

end JeffriesDiceTournaments.Ties
