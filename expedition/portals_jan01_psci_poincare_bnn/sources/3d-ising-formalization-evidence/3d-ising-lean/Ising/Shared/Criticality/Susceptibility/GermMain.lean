import Ising.Shared.Criticality.Susceptibility.GermLimit
import Ising.Shared.Criticality.Susceptibility.GermInteger
import Ising.Shared.Criticality.Susceptibility.GermMontel

/-!
# The high-temperature germ of the susceptibility at `v = 0`, with integer coefficients

There is a sequence of integers `c_k` with `|c_k| ≤ 27 · 20^k` such that for every real
`v ∈ [0, 1/20)`

`χ(artanh v) = Σ_k c_k v^k`

(`suscGerm_exists`). The power series `suscGerm ∈ ℚ⟦X⟧` is defined from such a sequence by
`Classical.choose` (the sequence is unique by the identity theorem; its values are never
computed). Proof: the fixed-origin cube sums `suscGermCubeFn n` are quotients of integer
polynomials with denominator `1 + O(v)`, so their Taylor coefficients at `0` are integers
(`suscGerm_taylorCoeff_int`); they are holomorphic and bounded by `27` on `|v| < 1/20`
(`suscGerm_norm_cubeFn_le`), so by Montel a subsequence converges on the disc, with convergence
of the Taylor coefficients, to a power series whose coefficients are limits of integers, hence
integers; and on `[0, 1/20)` the cube sums converge to the susceptibility
(`suscGerm_tendsto_cubeFn`).

Main statements: `suscGerm`, `suscGerm_coeff_int`, `suscGerm_hasSum`, `suscGermSum`,
`suscGerm_hasFPowerSeriesOnBall`, `suscGerm_sum_eq`, `suscGerm_summable_twoPoint_artanh`,
`suscGerm_exists_continuation`.
-/

open Filter Topology

open scoped Polynomial

namespace Ising3D

/-- The cube sum is a quotient of two integer polynomials. -/
theorem suscGerm_cubeFn_eq_div (n : ℕ) (z : ℂ) :
    suscGermCubeFn n z =
      ((∑ x ∈ cube n, suscGermPoly (bonds (cube n)) (symmDiff {0} {x})).map
          (Int.castRingHom ℂ)).eval z /
        ((suscGermPoly (bonds (cube n)) ∅).map (Int.castRingHom ℂ)).eval z := by
  rw [suscGermCubeFn, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [suscGerm_poly_eval, suscGerm_poly_eval]

/-- The Taylor coefficients at `0` of the cube sums are integers. -/
theorem suscGerm_cubeFn_taylorCoeff_int (n k : ℕ) :
    ∃ m : ℤ, ottLimitTaylorCoeff (suscGermCubeFn n) k = m := by
  rw [show suscGermCubeFn n = fun z : ℂ ↦
      ((∑ x ∈ cube n, suscGermPoly (bonds (cube n)) (symmDiff {0} {x})).map
          (Int.castRingHom ℂ)).eval z /
        ((suscGermPoly (bonds (cube n)) ∅).map (Int.castRingHom ℂ)).eval z from
    funext (suscGerm_cubeFn_eq_div n)]
  exact suscGerm_taylorCoeff_int _ _ (suscGerm_poly_coeff_zero _) k

/-- **Existence of the germ.** There are integers `c_k` with `|c_k| (1/20)^k ≤ 27` such that
`χ(artanh v) = Σ_k c_k v^k` for every real `v ∈ [0, 1/20)`. -/
theorem suscGerm_exists : ∃ c : ℕ → ℤ, (∀ k, |(c k : ℝ)| * (1 / 20) ^ k ≤ 27) ∧
    ∀ v : ℝ, 0 ≤ v → v < 1 / 20 →
      HasSum (fun k ↦ (c k : ℝ) * v ^ k) (susceptibilityOfTanh v) := by
  have hε : (0 : ℝ) < 1 / 20 := by norm_num
  obtain ⟨a, φ, hφ, ha, hcoef, hconv⟩ := suscGerm_exists_subseq_tendsto hε suscGermCubeFn
    (fun n ↦ (suscGerm_cubeFn_differentiableOn n).mono (Metric.ball_subset_ball (by norm_num)))
    (fun n z hz ↦ suscGerm_norm_cubeFn_le n z (by
      rw [mem_ball_zero_iff] at hz
      exact hz.le))
  have hint : ∀ k, ∃ m : ℤ, a k = m := fun k ↦
    suscGerm_int_of_tendsto (fun n ↦ suscGerm_cubeFn_taylorCoeff_int (φ n) k) (hcoef k)
  choose c hc using hint
  refine ⟨c, fun k ↦ ?_, fun v h0 h1 ↦ ?_⟩
  · have h := ha k
    rw [hc k, Complex.norm_intCast] at h
    exact h
  · have hv1 : v ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hβ : 0 ≤ Real.artanh v := Real.artanh_nonneg h0
    have htanh : Real.tanh (Real.artanh v) = v := Real.tanh_artanh hv1
    have hz : (v : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 20) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0]
      exact h1
    obtain ⟨hsum, hT⟩ := hconv (v : ℂ) hz
    have hlim : Tendsto (fun n ↦ suscGermCubeFn (φ n) (v : ℂ)) atTop
        (𝓝 ((susceptibilityOfTanh v : ℝ) : ℂ)) := by
      have h := suscGerm_tendsto_cubeFn hβ (by rw [htanh]; linarith)
      rw [htanh] at h
      exact h.comp hφ.tendsto_atTop
    have heq : ((susceptibilityOfTanh v : ℝ) : ℂ) = ∑' k, a k * (v : ℂ) ^ k :=
      tendsto_nhds_unique hlim hT
    have hs := ((Complex.hasSum_iff _ _).1 hsum.hasSum).1
    rw [← heq, Complex.ofReal_re] at hs
    convert hs using 2 with k
    rw [hc k, ← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.intCast_re]

/-- **The high-temperature germ of the susceptibility** in the variable `v = tanh β`: a power
series with rational (in fact integer) coefficients whose sum is `χ(artanh v)` on `[0, 1/20)`.
The coefficients are chosen by `Classical.choose` from `suscGerm_exists`. -/
noncomputable def suscGerm : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ ((Classical.choose suscGerm_exists k : ℤ) : ℚ)

/-- The coefficients of the germ are the chosen integers. -/
theorem suscGerm_coeff (k : ℕ) :
    PowerSeries.coeff k suscGerm = ((Classical.choose suscGerm_exists k : ℤ) : ℚ) :=
  PowerSeries.coeff_mk _ _

/-- The coefficients of the germ are integers. -/
theorem suscGerm_coeff_int (k : ℕ) : ∃ m : ℤ, PowerSeries.coeff k suscGerm = (m : ℚ) :=
  ⟨_, suscGerm_coeff k⟩

/-- The coefficients of the germ grow at most like `27 · 20^k`. -/
theorem suscGerm_coeff_bound (k : ℕ) :
    |((PowerSeries.coeff k suscGerm : ℚ) : ℝ)| * (1 / 20) ^ k ≤ 27 := by
  rw [suscGerm_coeff, Rat.cast_intCast]
  exact (Classical.choose_spec suscGerm_exists).1 k

/-- **The germ sums to the susceptibility.** For real `v ∈ [0, 1/20)`,
`χ(artanh v) = Σ_k (coeff k suscGerm) v^k`, the series being convergent. -/
theorem suscGerm_hasSum {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1 / 20) :
    HasSum (fun k ↦ ((PowerSeries.coeff k suscGerm : ℚ) : ℝ) * v ^ k)
      (susceptibilityOfTanh v) := by
  simp_rw [suscGerm_coeff, Rat.cast_intCast]
  exact (Classical.choose_spec suscGerm_exists).2 v h0 h1

/-- The sum of the germ, as a function on `ℝ` (it is meaningful for `|v| < 1/20`). -/
noncomputable def suscGermSum (v : ℝ) : ℝ :=
  ∑' k : ℕ, ((PowerSeries.coeff k suscGerm : ℚ) : ℝ) * v ^ k

/-- On `[0, 1/20)` the sum of the germ is the susceptibility in the variable `v = tanh β`. -/
theorem suscGerm_sum_eq {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1 / 20) :
    suscGermSum v = susceptibilityOfTanh v :=
  (suscGerm_hasSum h0 h1).tsum_eq

/-- The real power series of the germ has radius of convergence at least `1/20`. -/
theorem suscGerm_le_radius :
    ENNReal.ofReal (1 / 20) ≤ (FormalMultilinearSeries.ofScalars ℝ
      fun k ↦ ((PowerSeries.coeff k suscGerm : ℚ) : ℝ)).radius := by
  rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 20)]
  refine FormalMultilinearSeries.le_radius_of_bound _ 27 fun k ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, NNReal.coe_mk]
  exact suscGerm_coeff_bound k

/-- The sum of the germ has the germ as power series on the ball of radius `1/20` around `0`. -/
theorem suscGerm_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall suscGermSum
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ ((PowerSeries.coeff k suscGerm : ℚ) : ℝ))
      0 (ENNReal.ofReal (1 / 20)) := by
  have hr : (0 : ENNReal) < ENNReal.ofReal (1 / 20) := ENNReal.ofReal_pos.mpr (by norm_num)
  have h := ((FormalMultilinearSeries.ofScalars ℝ fun k ↦
    ((PowerSeries.coeff k suscGerm : ℚ) : ℝ)).hasFPowerSeriesOnBall
      (hr.trans_le suscGerm_le_radius)).mono hr suscGerm_le_radius
  have hsum : (FormalMultilinearSeries.ofScalars ℝ fun k ↦
      ((PowerSeries.coeff k suscGerm : ℚ) : ℝ)).sum = suscGermSum := by
    funext t
    exact FormalMultilinearSeries.ofScalars_sum_eq _ t
  rwa [hsum] at h

/-- The sum of the germ has the germ as power series at `0`. -/
theorem suscGerm_hasFPowerSeriesAt :
    HasFPowerSeriesAt suscGermSum
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ ((PowerSeries.coeff k suscGerm : ℚ) : ℝ))
      0 :=
  suscGerm_hasFPowerSeriesOnBall.hasFPowerSeriesAt

/-- The sum of the germ is real-analytic at every `v` with `|v| < 1/20`. -/
theorem suscGerm_analyticAt_sum {v : ℝ} (hv : |v| < 1 / 20) : AnalyticAt ℝ suscGermSum v := by
  apply suscGerm_hasFPowerSeriesOnBall.analyticAt_of_mem
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hv

/-- **Finite susceptibility near `v = 0`.** For real `v ∈ [0, 1/10)` the two-point function at
`β = artanh v` is summable. -/
theorem suscGerm_summable_twoPoint_artanh {v : ℝ} (h0 : 0 ≤ v) (h1 : v < 1 / 10) :
    Summable (twoPoint (Real.artanh v)) :=
  suscGerm_summable_twoPoint (Real.artanh_nonneg h0) (by
    rw [Real.tanh_artanh ⟨by linarith, by linarith⟩]
    exact h1)

/-- **Continuation of the germ.** If `v ↦ χ(artanh v)` is real-analytic on `(0, s)`, there is a
function `g`, real-analytic near `[0, s)`, whose power series at `0` is the germ `suscGerm` and
which agrees with `v ↦ χ(artanh v)` on `[0, ∞)`. -/
theorem suscGerm_exists_continuation {s : ℝ}
    (han : AnalyticOnNhd ℝ susceptibilityOfTanh (Set.Ioo 0 s)) :
    ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Set.Ico 0 s) ∧
      HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ
        fun k ↦ ((PowerSeries.coeff k suscGerm : ℚ) : ℝ)) 0 ∧
      Set.EqOn g susceptibilityOfTanh (Set.Ici 0) := by
  set g : ℝ → ℝ := fun v ↦ if v < 1 / 40 then suscGermSum v else susceptibilityOfTanh v
    with hg
  have hgS : ∀ v : ℝ, v < 1 / 40 → g v = suscGermSum v := fun v hv ↦ by
    simp only [hg, hv, ↓reduceIte]
  have hgR : ∀ v : ℝ, 0 ≤ v → g v = susceptibilityOfTanh v := by
    intro v hv
    by_cases h : v < 1 / 40
    · rw [hgS v h, suscGerm_sum_eq hv (by linarith)]
    · simp only [hg, h, ↓reduceIte]
  have hnear : ∀ t : ℝ, t < 1 / 40 → g =ᶠ[𝓝 t] suscGermSum := fun t ht ↦ by
    filter_upwards [Iio_mem_nhds ht] with y hy using hgS y hy
  refine ⟨g, fun t ht ↦ ?_, ?_, fun v hv ↦ hgR v hv⟩
  · by_cases h : t < 1 / 40
    · exact (suscGerm_analyticAt_sum (by rw [abs_of_nonneg ht.1]; linarith)).congr
        (hnear t h).symm
    · have htpos : 0 < t := by linarith
      have heq : susceptibilityOfTanh =ᶠ[𝓝 t] g := by
        filter_upwards [Ioi_mem_nhds htpos] with y hy using (hgR y (le_of_lt hy)).symm
      exact (han t ⟨htpos, ht.2⟩).congr heq
  · exact suscGerm_hasFPowerSeriesAt.congr (hnear 0 (by norm_num)).symm

end Ising3D
