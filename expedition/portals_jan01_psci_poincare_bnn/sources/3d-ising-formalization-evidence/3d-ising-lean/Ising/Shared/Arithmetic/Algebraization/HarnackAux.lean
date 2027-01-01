import Ising.Shared.Foundations.Prelude

/-!
# Stage H of Proposition 9.3: elementary estimates for the mean-value Harnack inequality

Normalised setting: unit disc, circles `(x, r)` with `‖x‖ + r ≤ 1/2`, a zero `a` with `‖a‖ < 1`.
* `artAlgH_circleAverage_log_canonicalFactor`: the circle average of the disc Green function
  `log ‖canonicalFactor 1 a ·‖` over `(x, r)` equals
  `γ(a) = log ‖1 - conj a * x‖ - log (max r ‖x - a‖)`.
* `artAlgH_gamma_lower`, `artAlgH_gamma_upper_far`, `artAlgH_gamma_upper_near`,
  `artAlgH_gamma_ratio`: `γ₂ ≥ (1 - ‖a‖²)/8 ≥ 0` and `γ₁ ≤ K γ₂`,
  `K = max 64 ((128/7) log (2/r₁))`.
* `artAlgH_poissonKernel_bounds`, `artAlgH_poisson_part`: on `‖w‖ ≤ 1/2` the Poisson kernel lies
  in `[1/3, 3]`, so the Poisson integral of `-log ‖g‖` lies between `U/3` and `3U`.
* `artAlgH_le_circleAverage`, `artAlgH_circleAverage_le`: one-sided bounds valid off a discrete
  subset of the circle pass to circle averages.
* `artAlgH_core`: Lemma MH on the unit disc (Poisson–Jensen plus the estimates above); the
  general disc is handled by rescaling in `ArtAlgHarnack.lean`.
-/

noncomputable section

open Filter Topology Metric Real
open scoped ComplexConjugate

namespace Ising3D

/-- The disc identity `‖1 - conj a · x‖² - ‖x - a‖² = (1 - ‖a‖²)(1 - ‖x‖²)`. -/
theorem artAlgH_norm_sq_identity (a x : ℂ) :
    ‖1 - conj a * x‖ ^ 2 - ‖x - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

/-- For `r > 0` and `t ≥ 0`, `log r + log⁺ (t / r) = log (max r t)`. -/
theorem artAlgH_log_add_posLog (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    Real.log r + log⁺ (r⁻¹ * t) = Real.log (max r t) := by
  rcases le_or_gt t r with htr | htr
  · rw [max_eq_left htr, (posLog_eq_zero_iff _).2, add_zero]
    rw [abs_of_nonneg (by positivity)]
    exact inv_mul_le_one_of_le₀ htr hr.le
  · rw [max_eq_right htr.le, posLog_eq_log,
      Real.log_mul (inv_ne_zero hr.ne') (ne_of_gt (hr.trans htr)), Real.log_inv]
    · ring
    · rw [abs_of_nonneg (by positivity)]
      exact (one_le_inv_mul₀ hr).2 htr.le

/-- Norm bounds for `p = ‖1 - conj a · x‖`: `1 - ‖a‖ ‖x‖ ≤ p ≤ 1 + ‖a‖ ‖x‖`. -/
theorem artAlgH_norm_one_sub_bounds (a x : ℂ) :
    1 - ‖a‖ * ‖x‖ ≤ ‖1 - conj a * x‖ ∧ ‖1 - conj a * x‖ ≤ 1 + ‖a‖ * ‖x‖ := by
  have h : ‖conj a * x‖ = ‖a‖ * ‖x‖ := by rw [norm_mul, Complex.norm_conj]
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (conj a * x)
    rw [h, norm_one] at this
    exact this
  · have := norm_sub_le (1 : ℂ) (conj a * x)
    rw [h, norm_one] at this
    exact this

/-- Lower bound for the Green average: `(1 - ‖a‖²)/8 ≤ log ‖1 - conj a x‖ - log (max r ‖x - a‖)`
whenever `‖a‖ < 1`, `r > 0` and `‖x‖ + r ≤ 1/2`. -/
theorem artAlgH_gamma_lower {a x : ℂ} {r : ℝ} (ha : ‖a‖ < 1) (hr : 0 < r)
    (hxr : ‖x‖ + r ≤ 1 / 2) :
    (1 - ‖a‖ ^ 2) / 8 ≤ Real.log ‖1 - conj a * x‖ - Real.log (max r ‖x - a‖) := by
  set p := ‖1 - conj a * x‖ with hp
  set q := ‖x - a‖ with hq
  set M := max r q with hM
  have hid := artAlgH_norm_sq_identity a x
  rw [← hp, ← hq] at hid
  obtain ⟨hp₁, hp₂⟩ := artAlgH_norm_one_sub_bounds a x
  rw [← hp] at hp₁ hp₂
  have ha0 := norm_nonneg a
  have hx0 := norm_nonneg x
  have hq0 : 0 ≤ q := norm_nonneg _
  have hax : ‖a‖ * ‖x‖ ≤ ‖x‖ := by nlinarith
  have hp_pos : 0 < p := by nlinarith
  have hM_pos : 0 < M := lt_of_lt_of_le hr (le_max_left _ _)
  -- the key estimate `M ≤ p (1 - λ)`
  have hkey : M ≤ p * (1 - (1 - ‖a‖ ^ 2) / 8) := by
    rcases le_total q r with hqr | hqr
    · rw [hM, max_eq_left hqr]
      nlinarith
    · rw [hM, max_eq_right hqr]
      have h1 : 0 ≤ p * (1 - (1 - ‖a‖ ^ 2) / 8) := by
        apply mul_nonneg hp_pos.le; nlinarith
      have hx2 : ‖x‖ ≤ 1 / 2 := by linarith
      have hp3 : p ≤ 3 / 2 := by nlinarith
      have hfac : 0 ≤ 1 - ‖x‖ ^ 2 - p ^ 2 / 4 := by nlinarith
      have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith
      have hsq : q ^ 2 ≤ (p * (1 - (1 - ‖a‖ ^ 2) / 8)) ^ 2 := by
        nlinarith [mul_nonneg ha2 hfac, mul_nonneg (sq_nonneg p) (sq_nonneg (1 - ‖a‖ ^ 2))]
      exact (pow_le_pow_iff_left₀ hq0 h1 two_ne_zero).1 hsq
  have hlog : 1 - M / p ≤ Real.log (p / M) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hp_pos hM_pos)
    rwa [inv_div] at this
  rw [Real.log_div hp_pos.ne' hM_pos.ne'] at hlog
  have : M / p ≤ 1 - (1 - ‖a‖ ^ 2) / 8 := by
    rw [div_le_iff₀ hp_pos]; linarith
  linarith

/-- Upper bound for the Green average near the boundary: if `3/4 ≤ ‖a‖ < 1`, `r > 0` and
`‖x‖ + r ≤ 1/2`, then `log ‖1 - conj a x‖ - log (max r ‖x - a‖) ≤ 8 (1 - ‖a‖²)`. -/
theorem artAlgH_gamma_upper_far {a x : ℂ} {r : ℝ} (ha : ‖a‖ < 1) (ha' : 3 / 4 ≤ ‖a‖)
    (hr : 0 < r) (hxr : ‖x‖ + r ≤ 1 / 2) :
    Real.log ‖1 - conj a * x‖ - Real.log (max r ‖x - a‖) ≤ 8 * (1 - ‖a‖ ^ 2) := by
  set p := ‖1 - conj a * x‖ with hp
  set q := ‖x - a‖ with hq
  have hid := artAlgH_norm_sq_identity a x
  rw [← hp, ← hq] at hid
  have hx0 := norm_nonneg x
  have hq1 : 1 / 4 ≤ q := by
    have := norm_sub_norm_le a x
    rw [norm_sub_rev] at this
    linarith
  have hq_pos : 0 < q := by linarith
  have ha0 := norm_nonneg a
  have hx1 : ‖x‖ ≤ 1 / 2 := by linarith
  have hfac : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  have hpq : q ≤ p :=
    (pow_le_pow_iff_left₀ hq_pos.le (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hp_pos : 0 < p := lt_of_lt_of_le hq_pos hpq
  have hlogM : Real.log q ≤ Real.log (max r q) :=
    Real.log_le_log hq_pos (le_max_right _ _)
  have hlog : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hq_pos)
  rw [Real.log_div hp_pos.ne' hq_pos.ne'] at hlog
  have hdiff : p - q ≤ 2 * (1 - ‖a‖ ^ 2) := by
    have h1 : (p - q) * (1 / 2) ≤ (p - q) * (p + q) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hpq)
    have h2 : (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) ≤ 1 - ‖a‖ ^ 2 := by
      have : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith
      nlinarith [mul_nonneg this (sq_nonneg ‖x‖)]
    nlinarith
  have : p / q - 1 ≤ 8 * (1 - ‖a‖ ^ 2) := by
    rw [div_sub_one hq_pos.ne', div_le_iff₀ hq_pos]
    nlinarith
  linarith

/-- Upper bound for the Green average away from the boundary: if `‖a‖ < 3/4`, `r > 0` and
`‖x‖ + r ≤ 1/2`, then `log ‖1 - conj a x‖ - log (max r ‖x - a‖) ≤ log (2 / r)`. -/
theorem artAlgH_gamma_upper_near {a x : ℂ} {r : ℝ} (ha : ‖a‖ < 3 / 4) (hr : 0 < r)
    (hxr : ‖x‖ + r ≤ 1 / 2) :
    Real.log ‖1 - conj a * x‖ - Real.log (max r ‖x - a‖) ≤ Real.log (2 / r) := by
  obtain ⟨hp₁, hp₂⟩ := artAlgH_norm_one_sub_bounds a x
  have ha0 := norm_nonneg a
  have hx0 := norm_nonneg x
  have hp_pos : 0 < ‖1 - conj a * x‖ := by nlinarith
  have hp2 : ‖1 - conj a * x‖ ≤ 2 := by nlinarith
  have h1 : Real.log ‖1 - conj a * x‖ ≤ Real.log 2 := Real.log_le_log hp_pos hp2
  have h2 : Real.log r ≤ Real.log (max r ‖x - a‖) := Real.log_le_log hr (le_max_left _ _)
  rw [Real.log_div two_ne_zero hr.ne']
  linarith

/-- The pointwise comparison of Green averages: with `γ_k = log ‖1 - conj a x_k‖ -
log (max r_k ‖x_k - a‖)` and `K = max 64 ((128/7) log (2/r₁))`, one has `0 ≤ γ₂` and
`γ₁ ≤ K γ₂`. -/
theorem artAlgH_gamma_ratio {a x₁ x₂ : ℂ} {r₁ r₂ : ℝ} (ha : ‖a‖ < 1) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (h₁ : ‖x₁‖ + r₁ ≤ 1 / 2) (h₂ : ‖x₂‖ + r₂ ≤ 1 / 2) :
    0 ≤ Real.log ‖1 - conj a * x₂‖ - Real.log (max r₂ ‖x₂ - a‖) ∧
      Real.log ‖1 - conj a * x₁‖ - Real.log (max r₁ ‖x₁ - a‖) ≤
        max 64 (128 / 7 * Real.log (2 / r₁)) *
          (Real.log ‖1 - conj a * x₂‖ - Real.log (max r₂ ‖x₂ - a‖)) := by
  have hlow := artAlgH_gamma_lower ha hr₂ h₂
  have ha0 := norm_nonneg a
  have hlam : 0 ≤ (1 - ‖a‖ ^ 2) / 8 := by nlinarith
  refine ⟨hlam.trans hlow, ?_⟩
  set γ₂ := Real.log ‖1 - conj a * x₂‖ - Real.log (max r₂ ‖x₂ - a‖)
  have hK64 : 64 ≤ max 64 (128 / 7 * Real.log (2 / r₁)) := le_max_left _ _
  have hKL : 128 / 7 * Real.log (2 / r₁) ≤ max 64 (128 / 7 * Real.log (2 / r₁)) :=
    le_max_right _ _
  rcases le_or_gt (3 / 4) ‖a‖ with ha' | ha'
  · have hup := artAlgH_gamma_upper_far ha ha' hr₁ h₁
    nlinarith
  · have hup := artAlgH_gamma_upper_near ha' hr₁ h₁
    have h7 : 7 / 128 ≤ γ₂ := by nlinarith
    nlinarith

/-- Points of the closed disc `closedBall x |r|` with `‖x‖ + r ≤ 1/2`, `r > 0`, have norm at most
`1/2`. -/
theorem artAlgH_norm_le_half {x w : ℂ} {r : ℝ} (hr : 0 < r) (hxr : ‖x‖ + r ≤ 1 / 2)
    (hw : w ∈ closedBall x |r|) : ‖w‖ ≤ 1 / 2 := by
  rw [abs_of_pos hr] at hw
  exact (norm_le_of_mem_closedBall hw).trans hxr

/-- For `‖a‖ < 1` and `‖w‖ ≤ 1/2`, the numerator `1 - conj a · w` of the canonical factor does not
vanish. -/
theorem artAlgH_one_sub_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1 / 2) :
    (1 : ℂ) - conj a * w ≠ 0 := by
  intro h
  have h1 := (artAlgH_norm_one_sub_bounds a w).1
  rw [h, norm_zero] at h1
  nlinarith [norm_nonneg a, norm_nonneg w]

/-- **Circle average of the disc Green function.** For `‖a‖ < 1`, `r > 0` and `‖x‖ + r ≤ 1/2`,
the average of `log ‖canonicalFactor 1 a ·‖` over the circle `(x, r)` equals
`log ‖1 - conj a x‖ - log (max r ‖x - a‖)`. -/
theorem artAlgH_circleAverage_log_canonicalFactor {a x : ℂ} {r : ℝ} (ha : ‖a‖ < 1) (hr : 0 < r)
    (hxr : ‖x‖ + r ≤ 1 / 2) :
    circleAverage (fun w ↦ Real.log ‖Complex.canonicalFactor 1 a w‖) x r =
      Real.log ‖1 - conj a * x‖ - Real.log (max r ‖x - a‖) := by
  have hne : ∀ w ∈ closedBall x |r|, (1 : ℂ) - conj a * w ≠ 0 := fun w hw ↦
    artAlgH_one_sub_ne_zero ha (artAlgH_norm_le_half hr hxr hw)
  have han : AnalyticOnNhd ℂ (fun w ↦ (1 : ℂ) - conj a * w) (closedBall x |r|) :=
    analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
  have h_congr : (fun w ↦ Real.log ‖Complex.canonicalFactor 1 a w‖)
      =ᶠ[codiscreteWithin (sphere x |r|)]
        (fun w ↦ Real.log ‖1 - conj a * w‖ - Real.log ‖w - a‖) := by
    filter_upwards [compl_singleton_mem_codiscreteWithin a,
      self_mem_codiscreteWithin (sphere x |r|)] with w hwa hws
    have hwa' : w - a ≠ 0 := sub_ne_zero.2 hwa
    rw [Complex.canonicalFactor_apply]
    simp only [Complex.ofReal_one, one_pow, one_mul]
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 (hne w (sphere_subset_closedBall hws)))
      (norm_ne_zero_iff.2 hwa')]
  have h_int1 : CircleIntegrable (fun w ↦ Real.log ‖1 - conj a * w‖) x r :=
    (han.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  rw [circleAverage_congr_codiscreteWithin h_congr hr.ne',
    circleAverage_fun_sub h_int1 (by fun_prop),
    han.circleAverage_log_norm_of_ne_zero hne,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    artAlgH_log_add_posLog r _ hr (norm_nonneg _)]

/-- On `‖w‖ ≤ 1/2` the Poisson kernel of the unit disc lies in `[1/3, 3]` on the unit circle. -/
theorem artAlgH_poissonKernel_bounds {w z : ℂ} (hw : ‖w‖ ≤ 1 / 2) (hz : ‖z‖ = 1) :
    1 / 3 ≤ poissonKernel 0 w z ∧ poissonKernel 0 w z ≤ 3 := by
  rw [poissonKernel_def]
  simp only [sub_zero, hz]
  have hd1 : 1 - ‖w‖ ≤ ‖z - w‖ := by
    have := norm_sub_norm_le z w
    rwa [hz] at this
  have hd2 : ‖z - w‖ ≤ 1 + ‖w‖ := by
    have := norm_sub_le z w
    rwa [hz] at this
  have hs0 := norm_nonneg w
  have hd_pos : 0 < ‖z - w‖ := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **Harnack bounds for the Poisson part.** If `g` is meromorphic on the unit circle with
`‖g‖ ≤ 1` there and `‖w‖ ≤ 1/2`, then with `U` the average of `-log ‖g‖` over the unit circle,
the Poisson integral `-P(w)` of `-log ‖g‖` satisfies `U/3 ≤ -P(w) ≤ 3U`. -/
theorem artAlgH_poisson_part {g : ℂ → ℂ} (hg : MeromorphicOn g (sphere (0 : ℂ) 1))
    (hg₁ : ∀ z ∈ sphere (0 : ℂ) 1, ‖g z‖ ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    circleAverage (fun z ↦ -Real.log ‖g z‖) 0 1 / 3 ≤
        -circleAverage (poissonKernel 0 w • (Real.log ‖g ·‖)) 0 1 ∧
      -circleAverage (poissonKernel 0 w • (Real.log ‖g ·‖)) 0 1 ≤
        3 * circleAverage (fun z ↦ -Real.log ‖g z‖) 0 1 := by
  have hint : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 1 := by
    apply MeromorphicOn.circleIntegrable_log_norm
    simpa using hg
  have hint' : CircleIntegrable (fun z ↦ -Real.log ‖g z‖) 0 1 := hint.neg
  have hw' : w ∉ sphere (0 : ℂ) |1| := by
    intro h
    rw [abs_one, mem_sphere_zero_iff_norm] at h
    linarith
  have hcont : ContinuousOn (poissonKernel 0 w) (sphere (0 : ℂ) |1|) :=
    continuousOn_poissonKernel_sphere hw'
  have hprod : CircleIntegrable (fun z ↦ poissonKernel 0 w z * -Real.log ‖g z‖) 0 1 :=
    hint'.continuousOn_mul hcont
  have heq : -circleAverage (poissonKernel 0 w • (Real.log ‖g ·‖)) 0 1 =
      circleAverage (fun z ↦ poissonKernel 0 w z * -Real.log ‖g z‖) 0 1 := by
    have := circleAverage_fun_smul (f := poissonKernel 0 w • (Real.log ‖g ·‖)) (c := 0) (R := 1)
      (a := (-1 : ℝ))
    rw [neg_one_smul] at this
    rw [← this]
    congr 1
    funext z
    simp only [Pi.smul_apply', smul_eq_mul]
    ring
  have hsm (t : ℝ) : circleAverage (fun z ↦ t * -Real.log ‖g z‖) 0 1 =
      t * circleAverage (fun z ↦ -Real.log ‖g z‖) 0 1 :=
    circleAverage_fun_smul (a := t)
  have hpt : ∀ z ∈ sphere (0 : ℂ) |1|, 0 ≤ -Real.log ‖g z‖ ∧ ‖z‖ = 1 := by
    intro z hz
    rw [abs_one] at hz
    refine ⟨neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (hg₁ z hz)), ?_⟩
    simpa using hz
  rw [heq]
  constructor
  · have := circleAverage_mono (hint'.const_smul (a := (1 / 3 : ℝ))) hprod (fun z hz ↦ by
      obtain ⟨h0, h1⟩ := hpt z hz
      have hk := (artAlgH_poissonKernel_bounds hw h1).1
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hk h0)
    have h3 := hsm (1 / 3)
    simp only [Pi.smul_def, smul_eq_mul] at this
    linarith
  · have := circleAverage_mono hprod (hint'.const_smul (a := (3 : ℝ))) (fun z hz ↦ by
      obtain ⟨h0, h1⟩ := hpt z hz
      have hk := (artAlgH_poissonKernel_bounds hw h1).2
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hk h0)
    have h3 := hsm 3
    simp only [Pi.smul_def, smul_eq_mul] at this
    linarith

/-- A lower bound valid off a discrete subset of the circle passes to the circle average of an
integrable function. -/
theorem artAlgH_le_circleAverage {f : ℂ → ℝ} {c : ℂ} {R b : ℝ} (hR : R ≠ 0)
    (hf : CircleIntegrable f c R) (h : ∀ᶠ z in codiscreteWithin (sphere c |R|), b ≤ f z) :
    b ≤ circleAverage f c R := by
  have h1 : circleAverage (fun z ↦ f z - b) c R = circleAverage (fun z ↦ |f z - b|) c R := by
    apply circleAverage_congr_codiscreteWithin _ hR
    filter_upwards [h] with z hz
    exact (abs_of_nonneg (sub_nonneg.2 hz)).symm
  have h2 : 0 ≤ circleAverage (fun z ↦ |f z - b|) c R :=
    circleAverage_nonneg_of_nonneg (fun z _ ↦ abs_nonneg _)
  have h3 : circleAverage (fun z ↦ f z - b) c R = circleAverage f c R - b := by
    rw [circleAverage_fun_sub hf (circleIntegrable_const b c R), circleAverage_const]
  linarith

/-- An upper bound valid off a discrete subset of the circle passes to the circle average of an
integrable function. -/
theorem artAlgH_circleAverage_le {f : ℂ → ℝ} {c : ℂ} {R b : ℝ} (hR : R ≠ 0)
    (hf : CircleIntegrable f c R) (h : ∀ᶠ z in codiscreteWithin (sphere c |R|), f z ≤ b) :
    circleAverage f c R ≤ b := by
  have h1 : circleAverage (fun z ↦ b - f z) c R = circleAverage (fun z ↦ |b - f z|) c R := by
    apply circleAverage_congr_codiscreteWithin _ hR
    filter_upwards [h] with z hz
    exact (abs_of_nonneg (sub_nonneg.2 hz)).symm
  have h2 : 0 ≤ circleAverage (fun z ↦ |b - f z|) c R :=
    circleAverage_nonneg_of_nonneg (fun z _ ↦ abs_nonneg _)
  have h3 : circleAverage (fun z ↦ b - f z) c R = b - circleAverage f c R := by
    rw [circleAverage_fun_sub (circleIntegrable_const b c R) hf, circleAverage_const]
  linarith

/-- Negation commutes with circle averages: `-avg f = avg (-f)`. -/
theorem artAlgH_neg_circleAverage (f : ℂ → ℝ) (c : ℂ) (R : ℝ) :
    -circleAverage f c R = circleAverage (fun z ↦ -f z) c R := by
  have := circleAverage_fun_smul (f := f) (c := c) (R := R) (a := (-1 : ℝ))
  simp only [neg_one_smul] at this
  rw [← this]

/-- **Lemma MH, normalised form** (unit disc, centre `0`). If `g` is analytic at every point of
`closedBall 0 1` with `‖g‖ ≤ 1` there, and `‖x_k‖ + r_k ≤ 1/2`, `r_k > 0`, then
`-avg_{x₁,r₁} log ‖g‖ ≤ max 64 ((128/7) log (2/r₁)) · (-avg_{x₂,r₂} log ‖g‖)`. -/
theorem artAlgH_core {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1))
    (hg₁ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1)
    {x₁ x₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h₁ : ‖x₁‖ + r₁ ≤ 1 / 2) (h₂ : ‖x₂‖ + r₂ ≤ 1 / 2) :
    -circleAverage (fun z ↦ Real.log ‖g z‖) x₁ r₁ ≤
      max 64 (128 / 7 * Real.log (2 / r₁)) *
        -circleAverage (fun z ↦ Real.log ‖g z‖) x₂ r₂ := by
  set K := max 64 (128 / 7 * Real.log (2 / r₁)) with hK
  have hK64 : 64 ≤ K := le_max_left _ _
  have hsub : ∀ {x : ℂ} {r : ℝ}, 0 < r → ‖x‖ + r ≤ 1 / 2 →
      sphere x |r| ⊆ closedBall (0 : ℂ) 1 := by
    intro x r hr hxr w hw
    rw [mem_closedBall_zero_iff]
    have := artAlgH_norm_le_half hr hxr (sphere_subset_closedBall hw)
    linarith
  rw [artAlgH_neg_circleAverage, artAlgH_neg_circleAverage]
  -- degenerate case: `g` vanishes on the closed disc
  by_cases hz : ∀ z ∈ closedBall (0 : ℂ) 1, g z = 0
  · have hzero : ∀ {x : ℂ} {r : ℝ}, 0 < r → ‖x‖ + r ≤ 1 / 2 →
        circleAverage (fun z ↦ -Real.log ‖g z‖) x r = 0 := by
      intro x r hr hxr
      apply circleAverage_const_on_circle
      intro w hw
      rw [hz w (hsub hr hxr hw), norm_zero, Real.log_zero, neg_zero]
    rw [hzero hr₁ h₁, hzero hr₂ h₂, mul_zero]
  push Not at hz
  obtain ⟨z₀, hz₀, hgz₀⟩ := hz
  have hmero : MeromorphicOn g (closedBall (0 : ℂ) 1) := hg.meromorphicOn
  have hcodisc : g ⁻¹' {0}ᶜ ∈ codiscreteWithin (closedBall (0 : ℂ) 1) :=
    hg.preimage_zero_mem_codiscreteWithin hgz₀ hz₀ (isConnected_closedBall zero_le_one)
  -- the divisor of `g` on the open disc
  set D := MeromorphicOn.divisor g (ball (0 : ℂ) 1) with hD
  have hfin := MeromorphicOn.divisor_ball_support_finite hmero
  set S := hfin.toFinset with hS
  have hD0 : ∀ i, (0 : ℝ) ≤ (D i : ℝ) := fun i ↦ by
    exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hg.mono ball_subset_closedBall)) i
  have hSball : ∀ i ∈ S, ‖i‖ < 1 := by
    intro i hi
    have := D.supportWithinDomain (hfin.mem_toFinset.1 hi)
    simpa using this
  set G : ℂ → ℂ → ℝ := fun i w ↦ Real.log ‖Complex.canonicalFactor 1 i w‖ with hG
  set U := circleAverage (fun z ↦ -Real.log ‖g z‖) 0 1 with hU
  have hU0 : 0 ≤ U := circleAverage_nonneg_of_nonneg fun z hz ↦
    neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (hg₁ z (by
      rw [abs_one] at hz
      exact sphere_subset_closedBall hz)))
  set Phi : ℂ → ℝ := fun w ↦ -Real.log ‖g w‖ - ∑ i ∈ S, (D i : ℝ) * G i w with hPhi
  -- Poisson–Jensen at a point of the half disc where `g` does not vanish
  have hPJ : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → g w ≠ 0 → U / 3 ≤ Phi w ∧ Phi w ≤ 3 * U := by
    intro w hw hgw
    have hwball : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      linarith
    have hwcb : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hwball
    have hord : meromorphicOrderAt g w = 0 :=
      (hg w hwcb).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hgw
    have hpj := hmero.log_norm_meromorphicTrailingCoeffAt hwball hord
    rw [(hg w hwcb).meromorphicTrailingCoeffAt_of_ne_zero hgw] at hpj
    simp only [sub_zero] at hpj
    rw [finsum_eq_sum_of_support_subset _ (s := S) ?_] at hpj
    · have hP := artAlgH_poisson_part (hmero.mono_set sphere_subset_closedBall)
        (fun z hz ↦ hg₁ z (sphere_subset_closedBall hz)) hw
      have : Phi w = -circleAverage (poissonKernel 0 w • (Real.log ‖g ·‖)) 0 1 := by
        simp only [hPhi, hG]
        rw [hpj]
        ring
      rw [this]
      exact hP
    · intro i hi
      rw [Function.mem_support] at hi
      rw [hS, Set.Finite.coe_toFinset, Function.mem_support]
      intro h
      apply hi
      rw [h]
      simp
  -- integrability on the inner circles
  have hint : ∀ {x : ℂ} {r : ℝ}, 0 < r → ‖x‖ + r ≤ 1 / 2 →
      CircleIntegrable (fun w ↦ -Real.log ‖g w‖) x r ∧
        ∀ i, CircleIntegrable (fun w ↦ (D i : ℝ) * G i w) x r := by
    intro x r hr hxr
    refine ⟨(hmero.mono_set (hsub hr hxr)).circleIntegrable_log_norm.neg, fun i ↦ ?_⟩
    have hGi : CircleIntegrable (G i) x r :=
      MeromorphicOn.circleIntegrable_log_norm
        (fun y _ ↦ Complex.meromorphic_canonicalFactor 1 i y)
    exact hGi.const_smul (a := (D i : ℝ))
  have hPhiint : ∀ {x : ℂ} {r : ℝ}, 0 < r → ‖x‖ + r ≤ 1 / 2 → CircleIntegrable Phi x r := by
    intro x r hr hxr
    obtain ⟨hA, hB⟩ := hint hr hxr
    exact hA.sub (CircleIntegrable.fun_sum S fun i _ ↦ hB i)
  -- the circle average of `Phi`
  have havg : ∀ {x : ℂ} {r : ℝ}, 0 < r → ‖x‖ + r ≤ 1 / 2 →
      circleAverage Phi x r = circleAverage (fun w ↦ -Real.log ‖g w‖) x r -
        ∑ i ∈ S, (D i : ℝ) * (Real.log ‖1 - conj i * x‖ - Real.log (max r ‖x - i‖)) := by
    intro x r hr hxr
    obtain ⟨hA, hB⟩ := hint hr hxr
    rw [hPhi, circleAverage_fun_sub hA (CircleIntegrable.fun_sum S fun i _ ↦ hB i),
      circleAverage_fun_sum (fun i _ ↦ hB i)]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := circleAverage_fun_smul (a := (D i : ℝ)) (f := G i) (c := x) (R := r)
    simp only [smul_eq_mul] at this
    rw [this, hG, artAlgH_circleAverage_log_canonicalFactor (hSball i hi) hr hxr]
  -- the pointwise bounds hold off a discrete subset of each inner circle
  have hev : ∀ {x : ℂ} {r : ℝ}, 0 < r → ‖x‖ + r ≤ 1 / 2 →
      ∀ᶠ w in codiscreteWithin (sphere x |r|), U / 3 ≤ Phi w ∧ Phi w ≤ 3 * U := by
    intro x r hr hxr
    have h1 : g ⁻¹' {0}ᶜ ∈ codiscreteWithin (sphere x |r|) :=
      Filter.codiscreteWithin_mono (hsub hr hxr) hcodisc
    filter_upwards [h1, self_mem_codiscreteWithin (sphere x |r|)] with w hw hws
    exact hPJ w (artAlgH_norm_le_half hr hxr (sphere_subset_closedBall hws)) hw
  have hA₁ := artAlgH_circleAverage_le hr₁.ne' (hPhiint hr₁ h₁)
    ((hev hr₁ h₁).mono fun w hw ↦ hw.2)
  have hA₂ := artAlgH_le_circleAverage hr₂.ne' (hPhiint hr₂ h₂)
    ((hev hr₂ h₂).mono fun w hw ↦ hw.1)
  rw [havg hr₁ h₁] at hA₁
  rw [havg hr₂ h₂] at hA₂
  have hsum : ∑ i ∈ S, (D i : ℝ) * (Real.log ‖1 - conj i * x₁‖ - Real.log (max r₁ ‖x₁ - i‖)) ≤
      K * ∑ i ∈ S, (D i : ℝ) * (Real.log ‖1 - conj i * x₂‖ - Real.log (max r₂ ‖x₂ - i‖)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    obtain ⟨-, h⟩ := artAlgH_gamma_ratio (hSball i hi) hr₁ hr₂ h₁ h₂
    have := mul_le_mul_of_nonneg_left h (hD0 i)
    linarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : (0 : ℝ) ≤
    circleAverage (fun w ↦ -Real.log ‖g w‖) x₂ r₂ -
      ∑ i ∈ S, (D i : ℝ) * (Real.log ‖1 - conj i * x₂‖ - Real.log (max r₂ ‖x₂ - i‖)) - U / 3),
    mul_nonneg (by linarith : (0 : ℝ) ≤ K - 9) hU0]

end Ising3D
