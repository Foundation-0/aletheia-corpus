/- Reading edition
Defines periodic analytic families and polynomial growth conditions, constructs a Fourier
variable expansion on a disc, and derives exponential growth bounds for quotients of such
families.
-/

import P.PureShimura.P.PeriodicMaximumAndAnalyticFactoring

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Complex Filter Topology Metric
open Siegel2 (ex)
open PureShimura2.EntrywiseAnalyticAt.Y (norm_ex_div_two_mul norm_ex_lt_exp_iff_im_gt)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} {M : ℕ} {F G φ : ℂ × E → ℂ}

variable (M Ω F) in
def Upper : Prop := ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ v ∈ Ω, AnalyticAt ℂ F (ζ, v) ∧ ∀ n : ℤ, F (2 * M * n + ζ, v) = F (ζ, v)
variable (Ω F) in
def LocallyPolynomiallyBounded : Prop := ∀ v ∈ Ω, ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ᶠ w in 𝓝 v, ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F (ζ, w)‖ ≤ C * (1 + ‖ζ‖) ^ c
variable [FiniteDimensional ℂ E] (M0 : 0 < M) (o : IsOpen Ω)
include M0 o
theorem doubleLowerThreshold (u : Upper Ω M F) (g : LocallyPolynomiallyBounded Ω F) : ∃ Θ : ℂ × E → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * 1 / M)) ×ˢ Ω) ∧
    ∀ ζ : ℂ, 0 < ζ.im → ∀ v ∈ Ω, Θ (ex ((ζ - I) / (2 * M)), v) = F (ζ, v) := by
  have i : ∀ z : Fin 1 → ℂ, (∀ j, -1 < (z j).im) → 0 ≤ (z 0 + I).im := fun z h => by rw [add_im, I_im]; linarith [h 0]
  obtain ⟨Θ, a, b, -⟩ := EntrywiseAnalyticAt.Y.ext M0 one_pos o (F := fun p : (Fin 1 → ℂ) × E => F (p.1 0 + I, p.2)) (fun z h v m =>
    AnalyticAt.comp (f := fun p : (Fin 1 → ℂ) × E => (p.1 0 + I, p.2)) (u _ (i z h) v m).1
      (((analyticAt_pi_iff.1 analyticAt_fst 0).add analyticAt_const).prod analyticAt_snd))
    (fun z h v m n => (congrArg (fun t => F (t, v)) (add_assoc _ _ _)).trans ((u _ (i z h) v m).2 (n 0))) fun v m => by
      obtain ⟨C, c, C0, h⟩ := g v m
      refine ⟨C * 2 ^ c, c, h.mono fun w k z hz => (k _ (i z hz)).trans ?_⟩
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ c) C0
      linarith [norm_add_le (z 0) I, norm_I, norm_le_pi_norm z 0, norm_nonneg z]
  refine ⟨fun p => Θ (fun _ => p.1, p.2), fun p m => AnalyticAt.comp (f := fun p : ℂ × E => (fun _ : Fin 1 => p.1, p.2))
    (a _ ⟨mem_ball_zero_iff.2 ((pi_norm_const _).trans_lt (mem_ball_zero_iff.1 m.1)), m.2⟩)
      ((analyticAt_pi_iff.2 fun _ => analyticAt_fst).prod analyticAt_snd), fun ζ h v m => ?_⟩
  exact (b (fun _ => ζ - I) (fun _ => by rw [sub_im, I_im]; linarith) v m).trans (congrArg (fun t => F (t, v)) (sub_add_cancel _ _))

theorem exists_exp_growth_bound_of_quotient (c : IsPreconnected Ω) (hUpperPhi : Upper Ω M φ) (hUpperF : Upper Ω M F) (hUpperG : Upper Ω M G) (hIndexF : LocallyPolynomiallyBounded Ω F) (hIndexG : LocallyPolynomiallyBounded Ω G)
    (e : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ v ∈ Ω, F (ζ, v) = φ (ζ, v) * G (ζ, v)) {v₀ : E} (m₀ : v₀ ∈ Ω) (n₀ : G (0, v₀) ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v ∈ Ω, ∀ S, (∀ s : ℝ, ‖φ (s, v)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖φ (I * t, v)‖ ≤ Real.exp (c * t) * S := by
  obtain ⟨A, a1, a2⟩ := doubleLowerThreshold M0 o hUpperF hIndexF
  obtain ⟨B, hBCondition, hBSpec⟩ := doubleLowerThreshold M0 o hUpperG hIndexG
  have P0 : (0 : ℝ) < 2 * M := by positivity
  have hPiDivMPos : 0 < Real.pi / M := by positivity
  have hExMemBall : ∀ ζ : ℂ, 0 < ζ.im → ex ((ζ - I) / (2 * M)) ∈ ball (0 : ℂ) (Real.exp (Real.pi * 1 / M)) := fun ζ h =>
    mem_ball_zero_iff.2 ((norm_ex_lt_exp_iff_im_gt M0 _).2 (by rw [sub_im, I_im]; linarith))
  have hNormEx : ∀ ζ : ℂ, ‖ex ((ζ - I) / (2 * M))‖ = Real.exp (-(Real.pi / M * (ζ.im - 1))) := fun ζ => norm_ex_div_two_mul M0 _
  have it : ∀ t : ℝ, (I * t).im = t := fun t => by rw [I_mul_im, ofReal_re]
  obtain ⟨t₀, t1, t2⟩ := ((((hUpperG 0 le_rfl v₀ m₀).1.continuousAt.tendsto.comp (Continuous.tendsto' (f := fun t : ℝ => (I * t, v₀))
    (by fun_prop) 0 _ (by simp))).eventually_ne n₀)).exists_gt
  obtain ⟨r, H, h1, h2, v₁, m₁, n₁⟩ := exists_factor_pow_analytic_nonvanishing o hBCondition (p := (_, v₀)) ⟨hExMemBall (I * t₀) (by rwa [it]), m₀⟩ ((hBSpec _ (by rwa [it]) v₀ m₀).trans_ne t2)
  have z0 : (0 : ℂ) ∈ ball (0 : ℂ) (Real.exp (Real.pi * 1 / M)) := mem_ball_self (Real.exp_pos _)
  have pr : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ v ∈ Ω, ∀ n : ℤ, φ ((2 * M * n : ℝ) + ζ, v) = φ (ζ, v) := fun ζ h v m n => by
    rw [← (hUpperPhi ζ h v m).2 n]; push_cast; rfl
  have good : ∀ v ∈ Ω, H (0, v) ≠ 0 → ∀ S, (∀ s : ℝ, ‖φ (s, v)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t →
      ‖φ (I * t, v)‖ ≤ Real.exp (r * (Real.pi / M) * t) * S := fun v m n S hS t t0 => by
    have l : Tendsto (fun q : ℂ => (q, v)) (𝓝 0) (𝓝 (0, v)) := Continuous.tendsto (by fun_prop) _
    have c1 := (h1 (0, v) ⟨z0, m⟩).continuousAt.tendsto.comp l
    have c2 := (((a1 (0, v) ⟨z0, m⟩).continuousAt.tendsto.comp l).div c1 n).norm
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((c1.eventually_ne n).and (c2.eventually_le_const (lt_add_one _)))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right atTop (-1)
      tendsto_id).const_mul_atTop hPiDivMPos)).eventually_lt_const ε0).and (eventually_gt_atTop 0))
    have := norm_I_mul_le_of_periodic_bounded (f := fun ζ => ex ((ζ - I) / (2 * M)) ^ r * φ (ζ, v)) (T := T) (S := Real.exp (-(Real.pi / M * (0 - 1))) ^ r * S) P0
      (fun ζ h => ⟨DifferentiableAt.mul (by unfold ex; fun_prop) (AnalyticAt.comp (f := fun ζ => (ζ, v)) (hUpperPhi ζ h v m).1
        (analyticAt_id.prod analyticAt_const)).differentiableAt, fun n => by
          simp only [norm_mul, norm_pow, hNormEx, pr ζ h v m, add_im, ofReal_im, zero_add]⟩) (fun ζ h => by
        obtain ⟨d1, d2⟩ := hT _ h
        obtain ⟨d3, hEpsBound⟩ := hε _ (mem_ball_zero_iff.2 ((hNormEx ζ).trans_lt d1))
        refine le_of_eq_of_le (congrArg norm ((eq_div_iff d3).2 ?_)) hEpsBound
        have hPairBound := h2 (ex ((ζ - I) / (2 * M)), v) ⟨hExMemBall ζ d2, m⟩
        rw [hBSpec ζ d2 v m] at hPairBound
        exact Eq.trans (by rw [hPairBound]; exact (mul_right_comm _ _ _).trans (mul_comm _ _)) ((a2 ζ d2 v m).trans (e ζ d2.le v m)).symm) (fun s => by
        rw [norm_mul, norm_pow, hNormEx, ofReal_im]
        exact mul_le_mul_of_nonneg_left (hS s) (by positivity)) t0
    rw [norm_mul, norm_pow, hNormEx, it, show -(Real.pi / M * (0 - 1)) = -(Real.pi / M * (t - 1)) + Real.pi / M * t by ring, Real.exp_add,
      mul_pow, mul_assoc, ← Real.exp_nat_mul (_ * t), ← mul_assoc (r : ℝ)] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine ⟨r * (Real.pi / M), by positivity, fun v m S hS t t0 => le_of_forall_pos_le_add fun ε ε0 => ?_⟩
  have x0 := Real.exp_pos (r * (Real.pi / M) * t)
  have fr : ∃ᶠ w in 𝓝 v, H (0, w) ≠ 0 := fun z => n₁ (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℂ)
    (f := fun w => H (0, w)) (fun w m => AnalyticAt.comp (f := fun w => ((0 : ℂ), w)) (h1 _ ⟨z0, m⟩) (analyticAt_const.prod analyticAt_id))
      c m (z.mono fun w h => not_not.1 h) m₁)
  have ev := (isCompact_Icc (a := 0) (b := (2 * M : ℝ))).eventually_forall_of_forall_eventually (x₀ := v)
    (P := fun w s => ‖φ (s, w)‖ ≤ S + ε / Real.exp (r * (Real.pi / M) * t)) fun s _ =>
      (((hUpperPhi s le_rfl v m).1.continuousAt.tendsto.comp (Continuous.tendsto (f := fun p : E × ℝ => ((p.2 : ℂ), p.1)) (by fun_prop)
        (v, s))).norm.eventually_le_const ((hS s).trans_lt (lt_add_of_pos_right S (div_pos ε0 x0))))
  refine isClosed_Iic.mem_of_frequently_of_tendsto ((fr.and_eventually (ev.and (o.mem_nhds m))).mono fun w ⟨hFreqAtW, hEventAtW, hWMem⟩ => ?_)
    (((hUpperPhi (I * t) (by rwa [it]) v m).1.continuousAt.tendsto.comp (Continuous.tendsto (f := fun w : E => (I * t, w)) (by fun_prop) v)).norm)
  refine (good w hWMem hFreqAtW (S + ε / Real.exp (r * (Real.pi / M) * t)) (fun s => ?_) t t0).trans_eq (by rw [mul_add, mul_div_cancel₀ _ x0.ne'])
  obtain ⟨n, s', s0, s1, rfl⟩ := reduce2 P0 s
  rw [ofReal_add, pr s' le_rfl w hWMem]
  exact hEventAtW s' ⟨s0, s1⟩

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
