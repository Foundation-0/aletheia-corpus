import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-!
# Jeffries dice ties: the local integral along the coordinate path

`rn Γt n η = -2η ∑_{k<n} (1-η²)^k + Γt η (1-η²)^n` is analytic and satisfies
`rn + 2/η = (2/η + Γt η)(1-η²)^n`. With `R` a primitive of `rn` on a ball (Mathlib's
`DifferentiableOn.isExactOn_ball`):
* `exact_path_formula`: `∫_a^b (2/W + Γt W) W' (1-W²)^n dθ = 2 (log W b - log W a) + R (W b) - R (W a)`.
* `arc_primitive`, `real_primitive`: the primitive along an arc `r e^{it}` and along `[0, r]`.
* `im_path_limit`: if `W(θ) → 0` and `arg W(θ) → 0` as `θ → 0+`, then the imaginary part of the
  integral over `[θ0, θ1]` tends, as `θ0 → 0+`, to
  `∫_0^r Im Γt(η) (1-η²)^n dη + Im ∫_0^α (2/τ + Γt τ)(1-τ²)^n (iτ) dt`, `τ = r e^{it}`,
  `r = ‖W θ1‖`, `α = arg W θ1`. The first term is a real Laplace-type integral, the second is
  an arc integral.
-/

open Complex Filter Topology Metric Set

namespace JeffriesDiceTournaments.Ties

/-- The regular part of `(2/η + Γ̃(η)) (1-η²)ⁿ - 2/η`. -/
noncomputable def rn (Γt : ℂ → ℂ) (n : ℕ) (η : ℂ) : ℂ :=
  -2 * η * (∑ k ∈ Finset.range n, (1 - η ^ 2) ^ k) + Γt η * (1 - η ^ 2) ^ n

theorem rn_add_pole (Γt : ℂ → ℂ) (n : ℕ) {η : ℂ} (hη : η ≠ 0) :
    rn Γt n η + 2 / η = (2 / η + Γt η) * (1 - η ^ 2) ^ n := by
  unfold rn
  have h := geom_sum_mul (1 - η ^ 2) n
  have h2 : (∑ k ∈ Finset.range n, (1 - η ^ 2) ^ k) * (-η ^ 2) = (1 - η ^ 2) ^ n - 1 := by
    rw [← h]; ring
  field_simp
  linear_combination 2 * h2

theorem differentiableOn_rn {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ) :
    DifferentiableOn ℂ (rn Γt n) (ball 0 ρ) := by
  unfold rn
  refine DifferentiableOn.add ?_ (hΓ.mul (by fun_prop))
  exact DifferentiableOn.mul (by fun_prop) (by fun_prop)

/-- Exact value of the path integral of `(2/W + Γ̃(W)) W' (1-W²)ⁿ` along a path in the ball. -/
theorem exact_path_formula {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {W W' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hW : ∀ θ ∈ Icc a b, HasDerivAt W (W' θ) θ) (hW' : ContinuousOn W' (Icc a b))
    (hball : ∀ θ ∈ Icc a b, W θ ∈ ball (0:ℂ) ρ) (hslit : ∀ θ ∈ Icc a b, W θ ∈ slitPlane)
    {R : ℂ → ℂ} (hR : ∀ η ∈ ball (0:ℂ) ρ, HasDerivAt R (rn Γt n η) η) :
    ∫ θ in a..b, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n =
      2 * (Complex.log (W b) - Complex.log (W a)) + R (W b) - R (W a) := by
  have hderiv : ∀ θ ∈ Icc a b, HasDerivAt (fun θ => 2 * Complex.log (W θ) + R (W θ))
      ((2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n) θ := by
    intro θ hθ
    have h1 := ((hW θ hθ).clog_real (hslit θ hθ)).const_mul 2
    have h2 : HasDerivAt (R ∘ W) (W' θ • rn Γt n (W θ)) θ := (hR _ (hball θ hθ)).scomp θ (hW θ hθ)
    have h3 := h1.add h2
    refine h3.congr_deriv ?_
    have hne : W θ ≠ 0 := slitPlane_ne_zero (hslit θ hθ)
    rw [smul_eq_mul]
    have := rn_add_pole Γt n hne
    calc 2 * (W' θ / W θ) + W' θ * rn Γt n (W θ) = (rn Γt n (W θ) + 2 / W θ) * W' θ := by ring
      _ = ((2 / W θ + Γt (W θ)) * (1 - W θ ^ 2) ^ n) * W' θ := by rw [this]
      _ = _ := by ring
  have hint : IntervalIntegrable (fun θ => (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hWc : ContinuousOn W (Icc a b) := fun θ hθ => (hW θ hθ).continuousAt.continuousWithinAt
    have hΓc : ContinuousOn (fun θ => Γt (W θ)) (Icc a b) :=
      (hΓ.continuousOn).comp hWc (fun θ hθ => hball θ hθ)
    have hinv : ContinuousOn (fun θ => 2 / W θ) (Icc a b) :=
      continuousOn_const.div hWc (fun θ hθ => slitPlane_ne_zero (hslit θ hθ))
    exact ((hinv.add hΓc).mul hW').mul ((continuousOn_const.sub (hWc.pow 2)).pow n)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => 2 * Complex.log (W θ) + R (W θ))
    (fun θ hθ => hderiv θ (by rwa [Set.uIcc_of_le hab] at hθ)) hint
  rw [this]; ring

theorem im_intervalIntegral {f : ℝ → ℂ} {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    (∫ x in a..b, f x).im = ∫ x in a..b, (f x).im := by
  have := Complex.imCLM.intervalIntegral_comp_comm hf
  simpa using this.symm

theorem continuousOn_rn {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ) :
    ContinuousOn (rn Γt n) (ball 0 ρ) := (differentiableOn_rn hΓ n).continuousOn

/-- Along the arc `τ(t) = r e^{it}` the primitive changes by `∫ rn(τ) i τ dt`. -/
theorem arc_primitive {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {R : ℂ → ℂ} (hR : ∀ η ∈ ball (0:ℂ) ρ, HasDerivAt R (rn Γt n η) η) {r : ℝ} (hr : 0 ≤ r)
    (hrρ : r < ρ) (α : ℝ) :
    R (r * Complex.exp (α * Complex.I)) - R r =
      ∫ t in (0:ℝ)..α, rn Γt n (r * Complex.exp (t * Complex.I)) *
        (Complex.I * (r * Complex.exp (t * Complex.I))) := by
  have hτ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp (t * Complex.I))
      (Complex.I * (r * Complex.exp (t * Complex.I))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have h2 := (h1.cexp).const_mul (r : ℂ)
    convert h2 using 1; ring
  have hmem : ∀ t : ℝ, (r : ℂ) * Complex.exp (t * Complex.I) ∈ ball (0:ℂ) ρ := by
    intro t
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hr]
    exact hrρ
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) α, HasDerivAt (fun t : ℝ => R ((r : ℂ) * Complex.exp (t * Complex.I)))
      (rn Γt n (r * Complex.exp (t * Complex.I)) * (Complex.I * (r * Complex.exp (t * Complex.I)))) t := by
    intro t _
    have := (hR _ (hmem t)).scomp t (hτ t)
    exact this.congr_deriv (by rw [smul_eq_mul, mul_comm])
  have hcont : Continuous (fun t : ℝ => rn Γt n (r * Complex.exp (t * Complex.I)) *
        (Complex.I * (r * Complex.exp (t * Complex.I)))) := by
    have hc : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp (t * Complex.I)) := by fun_prop
    refine Continuous.mul ?_ (by fun_prop)
    exact (continuousOn_rn hΓ n).comp_continuous hc hmem
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
  rw [this]

theorem real_primitive {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {R : ℂ → ℂ} (hR : ∀ η ∈ ball (0:ℂ) ρ, HasDerivAt R (rn Γt n η) η) (hR0 : R 0 = 0) {r : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) :
    R (r : ℂ) = ∫ η in (0:ℝ)..r, rn Γt n (η : ℂ) := by
  have hmem : ∀ η ∈ Set.uIcc (0:ℝ) r, (η : ℂ) ∈ ball (0:ℂ) ρ := by
    intro η hη
    rw [Set.uIcc_of_le hr] at hη
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη.1]
    exact lt_of_le_of_lt hη.2 hrρ
  have hd : ∀ η ∈ Set.uIcc (0:ℝ) r, HasDerivAt (fun η : ℝ => R (η : ℂ)) (rn Γt n (η : ℂ)) η :=
    fun η hη => (hR _ (hmem η hη)).comp_ofReal
  have hcont : ContinuousOn (fun η : ℝ => rn Γt n (η : ℂ)) (Set.uIcc 0 r) :=
    (continuousOn_rn hΓ n).comp Complex.continuous_ofReal.continuousOn hmem
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  simpa [hR0] using this.symm

theorem im_rn_real (Γt : ℂ → ℂ) (n : ℕ) (η : ℝ) :
    (rn Γt n (η : ℂ)).im = (Γt (η : ℂ)).im * (1 - η ^ 2) ^ n := by
  have h1 : (-2 * (η : ℂ) * (∑ k ∈ Finset.range n, (1 - (η : ℂ) ^ 2) ^ k)) =
      ((-2 * η * (∑ k ∈ Finset.range n, (1 - η ^ 2) ^ k) : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 - (η : ℂ) ^ 2) ^ n = (((1 - η ^ 2) ^ n : ℝ) : ℂ) := by push_cast; ring
  unfold rn
  rw [h1, h2, Complex.add_im, Complex.ofReal_im, Complex.im_mul_ofReal]
  ring

/-- Limit formula for the imaginary part of the local integral. -/
theorem im_path_limit {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {W W' : ℝ → ℂ} {θ1 : ℝ} (hθ1 : 0 < θ1)
    (hW : ∀ θ ∈ Ioc 0 θ1, HasDerivAt W (W' θ) θ) (hW' : ContinuousOn W' (Ioc 0 θ1))
    (hball : ∀ θ ∈ Ioc 0 θ1, W θ ∈ ball (0:ℂ) ρ) (hslit : ∀ θ ∈ Ioc 0 θ1, W θ ∈ slitPlane)
    (hW0 : Tendsto W (𝓝[>] 0) (𝓝 0)) (harg : Tendsto (fun θ => (W θ).arg) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ0 : ℝ => (∫ θ in θ0..θ1, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im)
      (𝓝[>] 0)
      (𝓝 ((∫ η in (0:ℝ)..‖W θ1‖, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) +
        (∫ t in (0:ℝ)..(W θ1).arg,
          (2 / (‖W θ1‖ * Complex.exp (t * Complex.I)) +
            Γt (‖W θ1‖ * Complex.exp (t * Complex.I))) *
          (1 - (‖W θ1‖ * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (‖W θ1‖ * Complex.exp (t * Complex.I)))).im)) := by
  have hθ1m : θ1 ∈ Ioc 0 θ1 := ⟨hθ1, le_rfl⟩
  have hρ : ‖W θ1‖ < ρ := by simpa using hball θ1 hθ1m
  have hΓ' : DifferentiableOn ℂ (rn Γt n) (ball 0 ρ) := differentiableOn_rn hΓ n
  obtain ⟨R, hR0, hR⟩ := (hΓ'.isExactOn_ball).with_val_at 0 0
  set r := ‖W θ1‖ with hr
  set α := (W θ1).arg with hα
  have hrpos : 0 < r := norm_pos_iff.mpr (slitPlane_ne_zero (hslit θ1 hθ1m))
  have hρpos : 0 < ρ := lt_trans hrpos hρ
  have hW1 : (r : ℂ) * Complex.exp (α * Complex.I) = W θ1 := Complex.norm_mul_exp_arg_mul_I _
  set A : ℝ → ℂ := fun t => (2 / (r * Complex.exp (t * Complex.I)) +
            Γt (r * Complex.exp (t * Complex.I))) *
          (1 - (r * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (r * Complex.exp (t * Complex.I))) with hA
  have hmem : ∀ t : ℝ, (r : ℂ) * Complex.exp (t * Complex.I) ∈ ball (0:ℂ) ρ := by
    intro t
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hrpos.le]
    exact hρ
  have hAcont : Continuous A := by
    have hc : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp (t * Complex.I)) := by fun_prop
    have hne : ∀ t : ℝ, (r : ℂ) * Complex.exp (t * Complex.I) ≠ 0 := fun t =>
      mul_ne_zero (by exact_mod_cast hrpos.ne') (Complex.exp_ne_zero _)
    have hΓc : Continuous (fun t : ℝ => Γt (r * Complex.exp (t * Complex.I))) :=
      hΓ.continuousOn.comp_continuous hc hmem
    refine Continuous.mul (Continuous.mul (Continuous.add ?_ hΓc) (by fun_prop)) (by fun_prop)
    exact continuous_const.div hc hne
  have harc : ∀ t : ℝ, rn Γt n (r * Complex.exp (t * Complex.I)) *
      (Complex.I * (r * Complex.exp (t * Complex.I))) = A t - 2 * Complex.I := by
    intro t
    have hne : (r : ℂ) * Complex.exp (t * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hrpos.ne') (Complex.exp_ne_zero _)
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
    have := rn_add_pole Γt n hne
    simp only [hA]
    rw [← this]
    field_simp
    ring
  have hint1 : ∫ t in (0:ℝ)..α, rn Γt n (r * Complex.exp (t * Complex.I)) *
      (Complex.I * (r * Complex.exp (t * Complex.I))) = (∫ t in (0:ℝ)..α, A t) - 2 * Complex.I * α := by
    simp only [harc]
    rw [intervalIntegral.integral_sub (hAcont.intervalIntegrable _ _) (by simp)]
    simp [mul_comm]
    ring
  have hreal : R (r : ℂ) = ∫ η in (0:ℝ)..r, rn Γt n (η : ℂ) :=
    real_primitive hΓ n hR hR0 hrpos.le hρ
  have hrealim : (∫ η in (0:ℝ)..r, rn Γt n (η : ℂ)).im =
      ∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n := by
    have hint : IntervalIntegrable (fun η : ℝ => rn Γt n (η : ℂ)) MeasureTheory.volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_rn hΓ n).comp Complex.continuous_ofReal.continuousOn ?_
      intro η hη
      rw [Set.uIcc_of_le hrpos.le] at hη
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hη.1]
      exact lt_of_le_of_lt hη.2 hρ
    rw [im_intervalIntegral hint]
    simp only [im_rn_real]
  have harcR := arc_primitive hΓ n hR hrpos.le hρ α
  rw [hW1] at harcR
  have hJ : ∀ θ0 ∈ Ioo (0:ℝ) θ1, (∫ θ in θ0..θ1, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im =
      ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + (∫ t in (0:ℝ)..α, A t).im)
        - 2 * (W θ0).arg - (R (W θ0)).im := by
    intro θ0 hθ0
    have hsub : Icc θ0 θ1 ⊆ Ioc 0 θ1 := fun θ hθ => ⟨lt_of_lt_of_le hθ0.1 hθ.1, hθ.2⟩
    have hex := exact_path_formula hΓ n hθ0.2.le (fun θ hθ => hW θ (hsub hθ))
      (hW'.mono hsub) (fun θ hθ => hball θ (hsub hθ)) (fun θ hθ => hslit θ (hsub hθ)) hR
    rw [hex]
    have hlog : ∀ z : ℂ, (Complex.log z).im = z.arg := fun z => Complex.log_im z
    have hRθ1 : R (W θ1) = R r + ∫ t in (0:ℝ)..α, rn Γt n (r * Complex.exp (t * Complex.I)) *
        (Complex.I * (r * Complex.exp (t * Complex.I))) := by
      linear_combination harcR
    rw [hRθ1, hint1, hreal]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, hlog,
      hrealim, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    simp
    ring
  have hRc : Tendsto (fun θ0 => R (W θ0)) (𝓝[>] 0) (𝓝 0) := by
    have := (hR 0 (mem_ball_self hρpos)).continuousAt.tendsto
    rw [hR0] at this
    exact this.comp hW0
  have hlim : Tendsto (fun θ0 : ℝ => ((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) +
      (∫ t in (0:ℝ)..α, A t).im) - 2 * (W θ0).arg - (R (W θ0)).im) (𝓝[>] 0)
      (𝓝 (((∫ η in (0:ℝ)..r, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) +
      (∫ t in (0:ℝ)..α, A t).im) - 2 * 0 - (0:ℂ).im)) := by
    refine Tendsto.sub (Tendsto.sub tendsto_const_nhds (harg.const_mul 2)) ?_
    exact (Complex.continuous_im.tendsto 0).comp hRc
  simp only [mul_zero, sub_zero, Complex.zero_im] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hθ1] with θ0 hθ0
  exact (hJ θ0 hθ0).symm

end JeffriesDiceTournaments.Ties
