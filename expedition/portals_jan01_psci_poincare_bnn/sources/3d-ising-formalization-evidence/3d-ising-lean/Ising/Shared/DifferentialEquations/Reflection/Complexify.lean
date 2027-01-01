import Ising.Shared.DifferentialEquations.Reflection.RotLog

/-!
# Complexification of a rational local expansion

A finite sum `Σ_i (a - t)^{λ_i} log^{k_i}(a - t) h_i(t)` with rational exponents `λ_i` and
coefficients `h_i` real-analytic at `a`, given for real `t` to the left of `a`, is the
restriction of a function `F` that is holomorphic on a ball around `a` minus the downward
vertical ray from `a` and has moderate growth at `a`.

* `bypass_exists_complexify` — a function real-analytic at `a` is, near `a`, the restriction
  to the real axis of a function holomorphic on a complex ball around `a`;
* `bypass_exists_pos_le_finset` — finitely many positive radii have a common positive lower
  bound;
* `bypassNilsson` — the sum `F(w) = Σ_i exp(λ_i L(a - w)) L(a - w)^{k_i} H_i(w)`, with the
  rotated logarithm `L` of `BypassRotLog.lean`;
* `bypassNilsson_differentiableAt` — `F` is holomorphic at `w` if the `H_i` are and `Im w > 0`
  or `Re w ≠ a`;
* `bypassNilsson_ofReal_left` — at real `t < a` it is the real expansion;
* `bypassNilsson_norm_mul_le` — moderate growth: `‖F(w)‖ ‖w - a‖^N ≤ M Σ_i (1 + 3π/2)^{k_i}`
  if `‖H_i(w)‖ ≤ M`, `k_i - λ_i ≤ N` and `0 < ‖w - a‖ < 1`;
* `bypass_analyticAt_re_ofReal` — in the other direction, the real part of a function
  holomorphic at a real point is real-analytic along the real axis.
-/

noncomputable section

open Complex

namespace Ising3D

/-! ## Complexification of a real-analytic function -/

/-- **Complexification.** A function `h` real-analytic at `a` is, on a real interval around `a`, the
restriction of a function `H` holomorphic on a complex ball around `a`: the Taylor series of `h` at
`a`, with its coefficients cast to `ℂ`, converges on such a ball and has the same sum at real
points. -/
theorem bypass_exists_complexify {h : ℝ → ℝ} {a : ℝ} (hh : AnalyticAt ℝ h a) :
    ∃ (H : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ DifferentiableOn ℂ H (Metric.ball (a : ℂ) ρ) ∧
      ∀ t : ℝ, |t - a| < ρ → H t = (h t : ℂ) := by
  set c : ℕ → ℝ := fun n ↦ iteratedDeriv n h a / n.factorial
  obtain ⟨r, hr⟩ := hh.hasFPowerSeriesAt
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  set p := FormalMultilinearSeries.ofScalars ℝ c
  set q := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ)
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hr.r_le)
  have hqr : (ρ : ENNReal) ≤ q.radius := by
    refine q.le_radius_of_bound C fun n ↦ ?_
    have e : ‖q n‖ = ‖p n‖ := by
      simp only [q, p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    rw [e]
    exact hC n
  have hρ0' : (0 : ENNReal) < ρ := hρ0
  have hq := q.hasFPowerSeriesOnBall (hρ0'.trans_le hqr)
  refine ⟨fun w ↦ q.sum (w - a), ρ, by exact_mod_cast hρ0, ?_, ?_⟩
  · intro w hw
    have hw' : w - a ∈ Metric.eball (0 : ℂ) q.radius := by
      refine Metric.mem_eball.2 (lt_of_lt_of_le ?_ hqr)
      rw [edist_zero_right]
      have : ‖w - a‖ < ρ := by simpa [dist_eq] using hw
      exact_mod_cast (eNorm_lt_coe.2 (by exact_mod_cast this) : ‖w - a‖ₑ < ρ)
    exact ((hq.analyticAt_of_mem hw').differentiableAt.comp w
      (differentiableAt_id.sub_const _)).differentiableWithinAt
  · intro t ht
    have ht' : ((t - a : ℝ)) ∈ Metric.eball (0 : ℝ) r := by
      refine Metric.mem_eball.2 (lt_trans ?_ hρr)
      rw [edist_zero_right]
      exact_mod_cast (eNorm_lt_coe.2 (by
        rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]; exact ht) : ‖t - a‖ₑ < ρ)
    have h1 := hr.sum ht'
    rw [add_sub_cancel] at h1
    rw [h1]
    have e1 : p.sum (t - a) = ∑' n, c n • (t - a) ^ n :=
      FormalMultilinearSeries.ofScalars_sum_eq (E := ℝ) c (t - a)
    have e2 : q.sum ((t : ℂ) - a) = ∑' n, (c n : ℂ) • ((t : ℂ) - a) ^ n :=
      FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) (fun n ↦ (c n : ℂ)) ((t : ℂ) - a)
    simp only [smul_eq_mul] at e1 e2
    show q.sum ((t : ℂ) - a) = ((p.sum (t - a) : ℝ) : ℂ)
    rw [e1, e2, Complex.ofReal_tsum]
    push_cast
    rfl

/-- Finitely many positive reals `ρ i`, `i ∈ I`, have a common positive lower bound. -/
theorem bypass_exists_pos_le_finset {ι : Type*} (I : Finset ι) (ρ : ι → ℝ) (h : ∀ i ∈ I, 0 < ρ i) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ i ∈ I, ρ₀ ≤ ρ i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert j I hj ih =>
    obtain ⟨ρ₀, h0, hle⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ρ₀ (ρ j), lt_min h0 (h j (Finset.mem_insert_self _ _)), fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i hi)

/-- The real part of a complex-analytic function along the real axis is real-analytic: if `g` is
analytic at the real point `c`, then so is `t ↦ Re g(t)`. -/
theorem bypass_analyticAt_re_ofReal {g : ℂ → ℂ} {c : ℝ} (hg : AnalyticAt ℂ g c) :
    AnalyticAt ℝ (fun t : ℝ ↦ (g t).re) c := by
  have h1 : AnalyticAt ℝ g (Complex.ofRealCLM c) := hg.restrictScalars
  have h2 : AnalyticAt ℝ (fun t : ℝ ↦ g (Complex.ofRealCLM t)) c :=
    h1.comp (Complex.ofRealCLM.analyticAt c)
  exact (Complex.reCLM.analyticAt _).comp h2

/-! ## The complexified expansion -/

/-- The complexified local expansion built from exponent–log-power pairs `i = (λ, k) ∈ I` and
complex coefficient functions `H i`:
`F(w) = Σ_{(λ,k) ∈ I} exp(λ L(a - w)) L(a - w)^k H_{λ,k}(w)`, with `L` the rotated logarithm.
At real `t < a` it is the Nilsson-class sum `Σ (a - t)^λ log^k(a - t) H_{λ,k}(t)`. -/
def bypassNilsson (I : Finset (ℚ × ℕ)) (H : ℚ × ℕ → ℂ → ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  ∑ i ∈ I, Complex.exp ((i.1 : ℂ) * bypassRotLog (a - w)) * bypassRotLog (a - w) ^ i.2 * H i w

/-- The complexified expansion is holomorphic at every point `w` off the downward vertical ray from
`a` (that is, `Im w > 0` or `Re w ≠ a`) at which its coefficients are holomorphic. -/
theorem bypassNilsson_differentiableAt {I : Finset (ℚ × ℕ)} {H : ℚ × ℕ → ℂ → ℂ} {a : ℝ} {w : ℂ}
    (hH : ∀ i ∈ I, DifferentiableAt ℂ (H i) w) (hw : 0 < w.im ∨ w.re ≠ a) :
    DifferentiableAt ℂ (bypassNilsson I H a) w := by
  have hL : DifferentiableAt ℂ (fun w : ℂ ↦ bypassRotLog (a - w)) w := by
    refine (bypassRotLog_differentiableAt ?_).comp w
      (differentiableAt_const _ |>.sub differentiableAt_id)
    rcases hw with h | h
    · left; simp; linarith
    · right; simp; intro h'; exact h (by linarith)
  unfold bypassNilsson
  refine DifferentiableAt.fun_sum fun i hi ↦ ?_
  exact (((hL.const_mul _).cexp).mul (hL.pow _)).mul (hH i hi)

/-- At a real point `t < a` the complexified expansion is the real expansion
`Σ (a - t)^λ log^k(a - t) h_{λ,k}(t)`, provided the complex coefficients `H i` take the real
values `h i t` at `t`. -/
theorem bypassNilsson_ofReal_left {I : Finset (ℚ × ℕ)} {H : ℚ × ℕ → ℂ → ℂ} {h : ℚ × ℕ → ℝ → ℝ}
    {a t : ℝ} (ht : t < a) (hH : ∀ i ∈ I, H i t = h i t) :
    bypassNilsson I H a t =
      ((∑ i ∈ I, (a - t) ^ ((i.1 : ℚ) : ℝ) * Real.log (a - t) ^ i.2 * h i t : ℝ) : ℂ) := by
  have hpos : 0 < a - t := sub_pos.2 ht
  have hL : bypassRotLog ((a : ℂ) - t) = (Real.log (a - t) : ℂ) := by
    rw [← Complex.ofReal_sub]; exact bypassRotLog_ofReal_pos hpos
  unfold bypassNilsson
  push_cast
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hL, hH i hi, Real.rpow_def_of_pos hpos]
  push_cast
  ring_nf

/-- **Moderate growth of the complexified expansion.** If `‖H i w‖ ≤ M` and `k - λ ≤ N` for all
`i = (λ, k) ∈ I`, then for `0 < ‖w - a‖ < 1` one has
`‖F(w)‖ ‖w - a‖^N ≤ M Σ_{(λ,k) ∈ I} (1 + 3π/2)^k`: the term of `(λ, k)` has modulus
`‖a - w‖^λ ‖L(a - w)‖^k ‖H i w‖`, and `‖L(z)‖ ≤ (1 + 3π/2)/‖z‖`. -/
theorem bypassNilsson_norm_mul_le {I : Finset (ℚ × ℕ)} {H : ℚ × ℕ → ℂ → ℂ} {a : ℝ} {w : ℂ} {M : ℝ}
    {N : ℕ} (hM : ∀ i ∈ I, ‖H i w‖ ≤ M) (hN : ∀ i ∈ I, (i.2 : ℝ) - i.1 ≤ N)
    (hw0 : w ≠ a) (hw1 : ‖w - a‖ < 1) :
    ‖bypassNilsson I H a w‖ * ‖w - a‖ ^ N ≤ M * ∑ i ∈ I, (1 + 3 * Real.pi / 2) ^ i.2 := by
  set z : ℂ := (a : ℂ) - w with hz
  have hzn : ‖z‖ = ‖w - a‖ := by rw [hz, norm_sub_rev]
  have hz0 : z ≠ 0 := by rw [hz]; exact sub_ne_zero.2 (Ne.symm hw0)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hz1 : ‖z‖ < 1 := by rwa [hzn]
  set c : ℝ := 1 + 3 * Real.pi / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hM0 : ∀ i ∈ I, 0 ≤ M := fun i hi ↦ (norm_nonneg _).trans (hM i hi)
  unfold bypassNilsson
  rw [← hzn, ← hz]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hexp : ‖Complex.exp ((i.1 : ℂ) * bypassRotLog z)‖ = ‖z‖ ^ ((i.1 : ℚ) : ℝ) := by
    rw [Complex.norm_exp, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul, bypassRotLog_re,
      Real.rpow_def_of_pos hn, mul_comm]
  have hLk : ‖bypassRotLog z ^ i.2‖ ≤ (c / ‖z‖) ^ i.2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (bypassRotLog_norm_le hz0 hz1) _
  have hpow : ‖z‖ ^ ((i.1 : ℚ) : ℝ) * (1 / ‖z‖) ^ i.2 * ‖z‖ ^ N ≤ 1 := by
    have e : ‖z‖ ^ ((i.1 : ℚ) : ℝ) * (1 / ‖z‖) ^ i.2 * ‖z‖ ^ N =
        ‖z‖ ^ (((i.1 : ℚ) : ℝ) - i.2 + N) := by
      rw [Real.rpow_add hn, Real.rpow_sub hn, Real.rpow_natCast, Real.rpow_natCast, one_div,
        inv_pow, div_eq_mul_inv]
    rw [e]
    exact Real.rpow_le_one hn.le hz1.le (by linarith [hN i hi])
  calc ‖Complex.exp ((i.1 : ℂ) * bypassRotLog z) * bypassRotLog z ^ i.2 * H i w‖ * ‖z‖ ^ N
      = ‖z‖ ^ ((i.1 : ℚ) : ℝ) * ‖bypassRotLog z ^ i.2‖ * ‖H i w‖ * ‖z‖ ^ N := by
        rw [norm_mul, norm_mul, hexp]
    _ ≤ ‖z‖ ^ ((i.1 : ℚ) : ℝ) * (c / ‖z‖) ^ i.2 * M * ‖z‖ ^ N := by
        gcongr
        · exact hM i hi
    _ = M * c ^ i.2 * (‖z‖ ^ ((i.1 : ℚ) : ℝ) * (1 / ‖z‖) ^ i.2 * ‖z‖ ^ N) := by
        rw [div_eq_mul_one_div c, mul_pow]; ring
    _ ≤ M * c ^ i.2 * 1 := by
        gcongr
        exact mul_nonneg (hM0 i hi) (pow_nonneg hc0 _)
    _ = M * c ^ i.2 := mul_one _

end Ising3D
