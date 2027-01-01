import Ising.Shared.Foundations.Prelude

/-!
# Paper II, stage P2M: power series in one variable with geometrically bounded coefficients

General lemmas for real or complex power series `S(z) = Σ_n c_n z^n` with `‖c_n‖ r^n ≤ C`, used for
appendix C of Paper II (`appendices/C-series-expansions.tex`): the high-temperature expansion
(l.11-42) and the passage to the limit in the low-temperature expansion (l.84-102).

* `p2M_hasDerivAt_comp`, `p2M_analyticAt_comp`: compositions in the form `h ↦ f (g h)`;
* `p2M_ser c z = Σ_n c_n z^n`; `p2M_ser_summable`, `p2M_ser_hasFPowerSeries`, `p2M_ser_analytic`,
  `p2M_ser_taylor`: absolute convergence, analyticity on `|z| < r` and Taylor coefficients;
* `p2M_ser_hasDerivAt`: differentiation term by term;
* `p2M_ser_tendsto`: if the coefficients `c_{L,n}` obey one bound `‖c_{L,n}‖ r^n ≤ C` and converge
  for every `n`, the series converge locally uniformly on `|z| < r`.
-/

open Filter Topology Metric

set_option autoImplicit false

namespace Ising3D

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The chain rule for `h ↦ f (g h)`. -/
theorem p2M_hasDerivAt_comp (f g : 𝕜 → 𝕜) (f' g' a x : 𝕜) (hf : HasDerivAt f f' a)
    (hg : HasDerivAt g g' x) (ha : g x = a) : HasDerivAt (fun x ↦ f (g x)) (f' * g') x := by
  subst ha
  exact hf.comp x hg

/-- The composition of analytic functions, for `h ↦ f (g h)`. -/
theorem p2M_analyticAt_comp (f g : 𝕜 → 𝕜) (a x : 𝕜) (hf : AnalyticAt 𝕜 f a)
    (hg : AnalyticAt 𝕜 g x) (ha : g x = a) : AnalyticAt 𝕜 (fun x ↦ f (g x)) x := by
  subst ha
  exact hf.comp hg

/-- The sum `Σ_n c_n z^n` of a power series. -/
noncomputable def p2M_ser (c : ℕ → 𝕜) (z : 𝕜) : 𝕜 := ∑' n : ℕ, c n * z ^ n

/-- The terms of a power series with `‖c_n‖ r^n ≤ C` are at most `C (ρ/r)^n` on `‖z‖ ≤ ρ`. -/
theorem p2M_ser_term_le (c : ℕ → 𝕜) (r C : ℝ) (hr : 0 < r) (hc : ∀ n, ‖c n‖ * r ^ n ≤ C)
    (ρ : ℝ) (z : 𝕜) (hz : ‖z‖ ≤ ρ) (n : ℕ) : ‖c n * z ^ n‖ ≤ C * (ρ / r) ^ n := by
  have h1 : ‖c n‖ ≤ C / r ^ n := by
    rw [le_div_iff₀ (pow_pos hr n)]
    exact hc n
  have hC : 0 ≤ C := le_trans (by positivity) (hc 0)
  rw [norm_mul, norm_pow, div_pow]
  calc ‖c n‖ * ‖z‖ ^ n ≤ C / r ^ n * ρ ^ n :=
        mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity)
          (div_nonneg hC (pow_pos hr n).le)
    _ = C * (ρ ^ n / r ^ n) := by ring

/-- The geometric majorant is summable for `0 ≤ ρ < r`. -/
theorem p2M_geom_summable (r C ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < r) :
    Summable fun n : ℕ ↦ C * (ρ / r) ^ n := by
  have hr : 0 < r := hρ0.trans_lt hρ
  exact (summable_geometric_of_lt_one (div_nonneg hρ0 hr.le) ((div_lt_one hr).2 hρ)).mul_left C

/-- Absolute convergence on `‖z‖ < r`. -/
theorem p2M_ser_summable (c : ℕ → 𝕜) (r C : ℝ) (hc : ∀ n, ‖c n‖ * r ^ n ≤ C) (z : 𝕜)
    (hz : ‖z‖ < r) : Summable fun n : ℕ ↦ ‖c n * z ^ n‖ :=
  (p2M_geom_summable r C ‖z‖ (norm_nonneg z) hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ p2M_ser_term_le c r C ((norm_nonneg z).trans_lt hz) hc ‖z‖ z le_rfl n

/-- The power series expansion of `p2M_ser c` on the ball of radius `r`. -/
theorem p2M_ser_hasFPowerSeries (c : ℕ → 𝕜) (r C : ℝ) (hr : 0 < r)
    (hc : ∀ n, ‖c n‖ * r ^ n ≤ C) :
    HasFPowerSeriesOnBall (p2M_ser c) (FormalMultilinearSeries.ofScalars 𝕜 c) 0
      (ENNReal.ofReal r) := by
  refine ⟨?_, ENNReal.ofReal_pos.2 hr, fun {z} hz ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound (r := r.toNNReal) _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal r hr.le]
    exact hc n
  · rw [Metric.eball_ofReal, mem_ball_zero_iff] at hz
    have h := (p2M_ser_summable c r C hc z hz).of_norm.hasSum
    rw [zero_add]
    refine h.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- `p2M_ser c` is analytic on the open ball of radius `r`. -/
theorem p2M_ser_analytic (c : ℕ → 𝕜) (r C : ℝ) (hr : 0 < r) (hc : ∀ n, ‖c n‖ * r ^ n ≤ C) :
    AnalyticOnNhd 𝕜 (p2M_ser c) (ball 0 r) := by
  have h := (p2M_ser_hasFPowerSeries c r C hr hc).analyticOnNhd
  rwa [Metric.eball_ofReal] at h

/-- The Taylor coefficients of `p2M_ser c` at `0` are the `c_n`. -/
theorem p2M_ser_taylor (c : ℕ → 𝕜) (r C : ℝ) (hr : 0 < r) (hc : ∀ n, ‖c n‖ * r ^ n ≤ C) (n : ℕ) :
    iteratedDeriv n (p2M_ser c) 0 / n.factorial = c n := by
  have h1 := (p2M_ser_hasFPowerSeries c r C hr hc).hasFPowerSeriesAt
  have h2 := (h1.analyticAt).hasFPowerSeriesAt
  have h3 := congrArg (fun p : FormalMultilinearSeries 𝕜 𝕜 𝕜 ↦ p.coeff n)
    (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [h3]

/-- **Differentiation term by term**: `S'(z) = Σ_n (n + 1) c_{n+1} z^n` for `‖z‖ < r`. -/
theorem p2M_ser_hasDerivAt (c : ℕ → 𝕜) (r C : ℝ) (hr : 0 < r) (hc : ∀ n, ‖c n‖ * r ^ n ≤ C)
    (z : 𝕜) (hz : ‖z‖ < r) :
    (Summable fun n : ℕ ↦ ((n : 𝕜) + 1) * c (n + 1) * z ^ n) ∧
      HasDerivAt (p2M_ser c) (∑' n : ℕ, ((n : 𝕜) + 1) * c (n + 1) * z ^ n) z := by
  obtain ⟨ρ, hz1, hρ⟩ := exists_between hz
  have hρ0 : 0 ≤ ρ := (norm_nonneg z).trans hz1.le
  have hC : 0 ≤ C := le_trans (by positivity) (hc 0)
  have hq : ‖ρ / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hr]
    exact hρ
  have hu : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * (ρ / r) ^ n * (C / r) := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).add
      (summable_geometric_of_norm_lt_one hq)
    refine (h1.mul_right (C / r)).congr fun n ↦ ?_
    rw [pow_one]
    ring
  have hterm : ∀ (n : ℕ) (x : 𝕜), ‖x‖ ≤ ρ →
      ‖((n : 𝕜) + 1) * c (n + 1) * x ^ n‖ ≤ ((n : ℝ) + 1) * (ρ / r) ^ n * (C / r) := by
    intro n x hx
    have h1 : ‖c (n + 1)‖ ≤ C / r ^ (n + 1) := by
      rw [le_div_iff₀ (pow_pos hr _)]
      exact hc (n + 1)
    have h2 : ‖((n : 𝕜) + 1)‖ = (n : ℝ) + 1 := by
      rw [← Nat.cast_succ, RCLike.norm_natCast, Nat.cast_succ]
    rw [norm_mul, norm_mul, norm_pow, h2]
    calc ((n : ℝ) + 1) * ‖c (n + 1)‖ * ‖x‖ ^ n ≤ ((n : ℝ) + 1) * (C / r ^ (n + 1)) * ρ ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
            (pow_le_pow_left₀ (norm_nonneg x) hx n) (by positivity) (by positivity)
      _ = _ := by
          rw [div_pow, pow_succ]
          field_simp
  refine ⟨Summable.of_norm_bounded hu fun n ↦ hterm n z hz1.le, ?_⟩
  have hsplit : ∀ x ∈ ball (0 : 𝕜) ρ,
      p2M_ser c x = c 0 + ∑' n : ℕ, c (n + 1) * x ^ (n + 1) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    rw [p2M_ser, (p2M_ser_summable c r C hc x (hx.trans hρ)).of_norm.tsum_eq_zero_add, pow_zero,
      mul_one]
  have hz2 : z ∈ ball (0 : 𝕜) ρ := mem_ball_zero_iff.2 hz1
  have hd : HasDerivAt (fun x : 𝕜 ↦ ∑' n : ℕ, c (n + 1) * x ^ (n + 1))
      (∑' n : ℕ, ((n : 𝕜) + 1) * c (n + 1) * z ^ n) z := by
    refine hasDerivAt_tsum_of_isPreconnected (t := ball (0 : 𝕜) ρ) (y₀ := 0)
      (g := fun (n : ℕ) (x : 𝕜) ↦ c (n + 1) * x ^ (n + 1))
      (g' := fun (n : ℕ) (x : 𝕜) ↦ ((n : 𝕜) + 1) * c (n + 1) * x ^ n)
      hu isOpen_ball ?_ (fun n x _ ↦ ?_)
      (fun n x hx ↦ hterm n x (mem_ball_zero_iff.1 hx).le)
      (mem_ball_self ((norm_nonneg z).trans_lt hz1)) ?_ hz2
    · let _ : NormedSpace ℝ 𝕜 := NormedSpace.restrictScalars ℝ 𝕜 𝕜
      exact (convex_ball (0 : 𝕜) ρ).isPreconnected
    · have h1 := (hasDerivAt_pow (n + 1) x).const_mul (c (n + 1))
      rw [Nat.add_sub_cancel] at h1
      refine h1.congr_deriv ?_
      push_cast
      ring
    · simp
  refine (hd.const_add (c 0)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz2] with x hx
  exact hsplit x hx

/-- **Passage to the limit.** If the coefficients `c_{L,n}` obey one bound `‖c_{L,n}‖ r^n ≤ C`
for all large `L` and `c_{L,n} → c_n` for every `n`, then `‖c_n‖ r^n ≤ C` and the sums
`Σ_n c_{L,n} z^n` converge to `Σ_n c_n z^n` locally uniformly on `‖z‖ < r`. -/
theorem p2M_ser_tendsto (cL : ℕ → ℕ → 𝕜) (c : ℕ → 𝕜) (r C : ℝ) (hr : 0 < r)
    (hc : ∀ᶠ L in atTop, ∀ n, ‖cL L n‖ * r ^ n ≤ C)
    (hlim : ∀ n, Tendsto (fun L ↦ cL L n) atTop (𝓝 (c n))) :
    (∀ n, ‖c n‖ * r ^ n ≤ C) ∧
      TendstoLocallyUniformlyOn (fun L ↦ p2M_ser (cL L)) (p2M_ser c) atTop (ball 0 r) := by
  have hc' : ∀ n, ‖c n‖ * r ^ n ≤ C := fun n ↦
    le_of_tendsto ((hlim n).norm.mul_const _) (hc.mono fun L hL ↦ hL n)
  refine ⟨hc', ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  rw [mem_ball_zero_iff] at hx
  obtain ⟨ρ, hx1, hρ⟩ := exists_between hx
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hx1.le
  have hC : 0 ≤ C := le_trans (by positivity) (hc' 0)
  have hdom : Tendsto (fun L ↦ ∑' n : ℕ, ‖cL L n - c n‖ * ρ ^ n) atTop
      (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (p2M_geom_summable r (2 * C) ρ hρ0 hρ)
      (fun n ↦ ?_) ?_
    · have h1 := ((hlim n).sub_const (c n)).norm.mul_const (ρ ^ n)
      rwa [sub_self, norm_zero, zero_mul] at h1
    · filter_upwards [hc] with L hL n
      rw [Real.norm_of_nonneg (by positivity), div_pow]
      have h1 : ‖cL L n - c n‖ ≤ 2 * C / r ^ n := by
        rw [le_div_iff₀ (pow_pos hr n)]
        calc ‖cL L n - c n‖ * r ^ n ≤ (‖cL L n‖ + ‖c n‖) * r ^ n :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
          _ ≤ 2 * C := by linarith [hL n, hc' n]
      calc ‖cL L n - c n‖ * ρ ^ n ≤ 2 * C / r ^ n * ρ ^ n :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * C * (ρ ^ n / r ^ n) := by ring
  rw [tsum_zero] at hdom
  refine ⟨ball 0 ρ, mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx1)), ?_⟩
  filter_upwards [hc, hdom.eventually (gt_mem_nhds hε)] with L hL hLε z hz
  rw [mem_ball_zero_iff] at hz
  have hz1 : ‖z‖ < r := hz.trans hρ
  have s1 := (p2M_ser_summable (cL L) r C hL z hz1).of_norm
  have s2 := (p2M_ser_summable c r C hc' z hz1).of_norm
  have s3 : Summable fun n ↦ ‖cL L n - c n‖ * ρ ^ n := by
    refine (p2M_geom_summable r (2 * C) ρ hρ0 hρ).of_nonneg_of_le (fun n ↦ by positivity)
      fun n ↦ ?_
    have h1 : ‖cL L n - c n‖ ≤ 2 * C / r ^ n := by
      rw [le_div_iff₀ (pow_pos hr n)]
      calc ‖cL L n - c n‖ * r ^ n ≤ (‖cL L n‖ + ‖c n‖) * r ^ n :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
        _ ≤ 2 * C := by linarith [hL n, hc' n]
    rw [div_pow]
    calc ‖cL L n - c n‖ * ρ ^ n ≤ 2 * C / r ^ n * ρ ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * C * (ρ ^ n / r ^ n) := by ring
  rw [dist_comm, dist_eq_norm, p2M_ser, p2M_ser, ← s1.tsum_sub s2]
  refine lt_of_le_of_lt (tsum_of_norm_bounded s3.hasSum fun n ↦ ?_) hLε
  rw [← sub_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le n) (norm_nonneg _)

end Ising3D
