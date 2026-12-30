module

public import AbcConjecture.Foundations.Tiling.SupportFunction.Basic

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace AbcFoundations.Tiling.SupportFunction

theorem integral_dirForm (p : E2) (a b : ℝ) :
    ∫ θ in a..b, dirForm θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold dirForm
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem integral_dirForm_circle (p : E2) : ∫ θ in (0 : ℝ)..2 * π, dirForm θ p = 0 := by
  simp [integral_dirForm]

theorem integral_dirForm_up (p : E2) : ∫ θ in (0 : ℝ)..π, dirForm θ p = 2 * p 1 := by
  rw [integral_dirForm]; simp; ring

theorem integral_dirForm_low (p : E2) : ∫ θ in π..2 * π, dirForm θ p = -(2 * p 1) := by
  rw [integral_dirForm]; simp; ring

theorem exists_polar (d : E2) : ∃ φ : ℝ, ∀ θ, dirForm θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, norm_eq_sqrt]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, dirForm]
  linear_combination -sin θ * h1 + cos θ * h2

theorem integral_abs_dirForm (d : E2) (a : ℝ) : ∫ θ in a..a + π, |dirForm θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := exists_polar d
  have hper : Function.Periodic (fun θ => |dirForm θ d|) π := fun θ => by
    simp only [dirForm_add_pi, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have hcongr : ∫ θ in φ..φ + π, |dirForm θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [hcongr, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem integral_max_dirForm (p q : E2) (a : ℝ) :
    ∫ θ in a..a + π, max (dirForm θ p) (dirForm θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (dirForm θ p) (dirForm θ q) = (dirForm θ (p + q) + |dirForm θ (p - q)|) / 2 := fun θ => by
    rw [dirForm_add, dirForm_sub]
    rcases le_total (dirForm θ p) (dirForm θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((continuous_dirForm _).intervalIntegrable _ _)
    ((continuous_dirForm _).abs.intervalIntegrable _ _), integral_abs_dirForm, integral_dirForm, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem integral_max_dirForm_circle (p q : E2) :
    ∫ θ in (0 : ℝ)..2 * π, max (dirForm θ p) (dirForm θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (dirForm θ p) (dirForm θ q) :=
    (continuous_dirForm p).max (continuous_dirForm q)
  have h1 := integral_max_dirForm p q 0
  have h2 := integral_max_dirForm p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem two_mul_halfPerimeter_eq_half_circles {K : Set E2} (hK : IsBounded K) (a : ℝ) :
    2 * HalfPerimeter K = (∫ θ in a..a + π, supp K θ) + ∫ θ in a + π..a + π + π, supp K θ := by
  have hc := continuous_supp hK
  have h := (supp_periodic K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), HalfPerimeter, h, add_assoc,
    ← two_mul π]
  ring

theorem two_mul_halfPerimeter_eq_integral_width {K : Set E2} (hK : IsBounded K) :
    2 * HalfPerimeter K = ∫ θ in (0 : ℝ)..0 + π, (supp K θ + supp K (θ + π)) := by
  have hc := continuous_supp hK
  rw [two_mul_halfPerimeter_eq_half_circles hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (supp K) π]

theorem integral_mono_cont {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem integral_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem mul_le_integral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using integral_mono_cont hab continuous_const hf h

theorem firstIntrinsicVolume_le_of_supportFunction_le {K K' : Set E2} (hK : IsBounded K) (hK' : IsBounded K') (p : E2) (δ : ℝ)
    (h : ∀ θ, supp K θ ≤ supp K' θ + dirForm θ p + δ) : HalfPerimeter K ≤ HalfPerimeter K' + π * δ := by
  have hc := continuous_supp hK'
  have hp := continuous_dirForm p
  have hint := integral_mono_cont two_pi_pos.le (continuous_supp hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), integral_dirForm_circle,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold HalfPerimeter
  linarith

theorem firstIntrinsicVolume_sub_le_sub_of_supportFunction {A B C D : Set E2} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, supp A θ - supp B θ ≤ supp C θ - supp D θ) : HalfPerimeter A - HalfPerimeter B ≤ HalfPerimeter C - HalfPerimeter D := by
  have hint := integral_mono_cont two_pi_pos.le ((continuous_supp hA).fun_sub (continuous_supp hB))
    ((continuous_supp hC).fun_sub (continuous_supp hD)) fun θ _ => h θ
  rw [integral_sub ((continuous_supp hA).intervalIntegrable _ _) ((continuous_supp hB).intervalIntegrable _ _),
    integral_sub ((continuous_supp hC).intervalIntegrable _ _) ((continuous_supp hD).intervalIntegrable _ _)] at hint
  unfold HalfPerimeter
  linarith

end AbcFoundations.Tiling.SupportFunction
