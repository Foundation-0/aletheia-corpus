import Ising.PaperI.ComplexAnalysis.Coverings.Definitions

/-!
# The Poisson integral on a disc (helpers for `CombRSTools`)

Elementary facts about the Poisson kernel `poissonKernel c w` on the circle `|ζ - c| = r`
(two-sided bounds, positivity, average `1`) and harmonicity of the Poisson integral
`combRS_poisson φ c r` of a circle-integrable function in the open disc (real part of the
Herglotz-Riesz integral).
-/

open Filter Topology Metric
open scoped ContDiff

namespace Ising3D

noncomputable section

/-- Upper bound for the Poisson kernel on the circle:
`P(w, ζ) ≤ (r + |w - c|) / (r - |w - c|)` for `|ζ - c| = r` and `|w - c| < r`. -/
theorem combRS_tools_poissonKernel_le {c w ζ : ℂ} {r : ℝ} (hζ : ζ ∈ sphere c r)
    (hw : w ∈ ball c r) :
    poissonKernel c w ζ ≤ (r + ‖w - c‖) / (r - ‖w - c‖) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact re_herglotzRieszKernel_le hζ hw

/-- Lower bound for the Poisson kernel on the circle:
`(r - |w - c|) / (r + |w - c|) ≤ P(w, ζ)` for `|ζ - c| = r` and `|w - c| < r`. -/
theorem combRS_tools_le_poissonKernel {c w ζ : ℂ} {r : ℝ} (hζ : ζ ∈ sphere c r)
    (hw : w ∈ ball c r) :
    (r - ‖w - c‖) / (r + ‖w - c‖) ≤ poissonKernel c w ζ := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact le_re_herglotzRieszKernel hζ hw

/-- The Poisson kernel is nonnegative on the circle. -/
theorem combRS_tools_poissonKernel_nonneg {c w ζ : ℂ} {r : ℝ} (hζ : ζ ∈ sphere c r)
    (hw : w ∈ ball c r) :
    0 ≤ poissonKernel c w ζ := by
  refine le_trans ?_ (combRS_tools_le_poissonKernel hζ hw)
  have h1 : ‖w - c‖ < r := by rwa [mem_ball, dist_eq_norm] at hw
  have h0 : 0 ≤ ‖w - c‖ := norm_nonneg _
  exact div_nonneg (by linarith) (by linarith)

/-- The Poisson kernel has circle average `1` (Poisson formula for the constant `1`). -/
theorem combRS_tools_circleAverage_poissonKernel {c w : ℂ} {r : ℝ} (hw : w ∈ ball c r) :
    Real.circleAverage (poissonKernel c w) c r = 1 := by
  have h := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
    (f := fun _ ↦ (1 : ℝ)) (c := c) (R := r)
    (fun _ _ ↦ InnerProductSpace.harmonicAt_const (1 : ℝ)) hw
  have he : (poissonKernel c w • fun _ ↦ (1 : ℝ)) = poissonKernel c w := by
    funext z
    simp
  rwa [he] at h

/-- The Poisson integral of a circle-integrable function is the real part of the
Herglotz-Riesz integral of its translate to the origin, evaluated at `w - c`. -/
theorem combRS_tools_poisson_eq_re {φ : ℂ → ℝ} {c w : ℂ} {r : ℝ}
    (hφ : CircleIntegrable (fun ζ ↦ φ (ζ + c)) 0 r) (hw : w ∈ ball c r) :
    combRS_poisson φ c r w = (Real.circleAverage
      (fun ζ ↦ herglotzRieszKernel 0 (w - c) ζ • ((φ (ζ + c) : ℝ) : ℂ)) 0 r).re := by
  have hw' : w - c ∉ sphere (0 : ℂ) |r| := by
    intro h
    rw [mem_sphere, dist_zero_right] at h
    rw [mem_ball, dist_eq_norm] at hw
    have := le_abs_self r
    linarith
  rw [re_circleAverage_herglotzRieszKernel_smul hφ hw', combRS_poisson,
    ← Real.circleAverage_map_add_const]
  congr 1
  funext ζ
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  simp only [Pi.smul_apply', Function.comp_apply, herglotzRieszKernel_add_const]

/-- **Harmonicity of the Poisson integral.** The Poisson integral of a circle-integrable
function is harmonic in the open disc. -/
theorem combRS_tools_poisson_harmonic {φ : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (hφ : CircleIntegrable φ c r) :
    InnerProductSpace.HarmonicOnNhd (combRS_poisson φ c r) (ball c r) := by
  have hg : CircleIntegrable (fun ζ ↦ φ (ζ + c)) 0 r := by
    have he : (fun θ : ℝ ↦ φ (circleMap 0 r θ + c)) = fun θ ↦ φ (circleMap c r θ) := by
      funext θ
      rw [← circleMap_sub_center, sub_add_cancel]
    simp only [CircleIntegrable] at hφ ⊢
    rw [he]
    exact hφ
  have hgc : CircleIntegrable (fun ζ ↦ ((φ (ζ + c) : ℝ) : ℂ)) 0 r := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
    exact Complex.ofRealCLM.integrable_comp hg
  have hFa := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc
  intro w hw
  have hw' : w - c ∈ (sphere (0 : ℂ) |r|)ᶜ := by
    intro h
    rw [mem_sphere, dist_zero_right] at h
    rw [mem_ball, dist_eq_norm] at hw
    have := le_abs_self r
    linarith
  have h1 : InnerProductSpace.HarmonicAt (fun z ↦ (Real.circleAverage
      (fun ζ ↦ herglotzRieszKernel 0 (z - c) ζ • ((φ (ζ + c) : ℝ) : ℂ)) 0 r).re) w := by
    apply AnalyticAt.harmonicAt_re
    have h2 : AnalyticAt ℂ (fun z : ℂ ↦ z - c) w := analyticAt_id.sub analyticAt_const
    have h3 := AnalyticAt.comp (f := fun z : ℂ ↦ z - c) (x := w) (hFa (w - c) hw') h2
    exact h3
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 h1
  filter_upwards [isOpen_ball.mem_nhds hw] with z hz using combRS_tools_poisson_eq_re hg hz

/-- The Poisson kernel `poissonKernel c w` is continuous on the circle `|ζ - c| = r` when
`|w - c| < r`. -/
theorem combRS_tools_continuousOn_poissonKernel {c w : ℂ} {r : ℝ} (hw : w ∈ ball c r) :
    ContinuousOn (poissonKernel c w) (sphere c r) := by
  have hr : 0 < r := pos_of_mem_ball hw
  have hw' : w ∉ sphere c |r| := by
    rw [abs_of_pos hr]
    intro h
    rw [mem_sphere] at h
    rw [mem_ball] at hw
    linarith
  have h := continuousOn_poissonKernel_sphere hw'
  rwa [abs_of_pos hr] at h

/-- The Poisson integral reproduces constants: for `|w - c| < r`, the circle average of
`P(w, ·) * (φ - a)` is `combRS_poisson φ c r w - a`, provided `φ` is circle integrable. -/
theorem combRS_tools_circleAverage_poisson_sub {φ : ℂ → ℝ} {c w : ℂ} {r : ℝ}
    (hφ : CircleIntegrable φ c r) (hw : w ∈ ball c r) (a : ℝ) :
    Real.circleAverage (fun z ↦ poissonKernel c w z * (φ z - a)) c r =
      combRS_poisson φ c r w - a := by
  have hPc := combRS_tools_continuousOn_poissonKernel hw
  have hr : 0 < r := pos_of_mem_ball hw
  have hP : CircleIntegrable (poissonKernel c w) c r := hPc.circleIntegrable hr.le
  have hPφ : CircleIntegrable (fun z ↦ poissonKernel c w z * φ z) c r := by
    have := hφ.continuousOn_mul (g := poissonKernel c w) (by rwa [abs_of_pos hr])
    exact this
  have hPa : CircleIntegrable (fun z ↦ a * poissonKernel c w z) c r := by
    have := hP.const_smul (a := a)
    exact this
  have h1 : (fun z ↦ poissonKernel c w z * (φ z - a)) =
      fun z ↦ poissonKernel c w z * φ z - a * poissonKernel c w z := by
    funext z
    ring
  have h2 : Real.circleAverage (fun z ↦ a * poissonKernel c w z) c r = a := by
    have := Real.circleAverage_fun_smul (a := a) (f := poissonKernel c w) (c := c) (R := r)
    simp only [smul_eq_mul] at this
    rw [this, combRS_tools_circleAverage_poissonKernel hw, mul_one]
  rw [h1, Real.circleAverage_fun_sub hPφ hPa, h2]
  rfl

/-- **Boundary values of the Poisson integral.** The Poisson integral of a function continuous
on the circle `|ζ - c| = r` tends to the boundary value at every point of the circle
(approximate-identity property of the Poisson kernel). -/
theorem combRS_tools_poisson_tendsto {φ : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : ContinuousOn φ (sphere c r)) {ζ : ℂ} (hζ : ζ ∈ sphere c r) :
    Tendsto (combRS_poisson φ c r) (𝓝[ball c r] ζ) (𝓝 (φ ζ)) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere c r).exists_bound_of_continuousOn hφ
  have hsph : ∀ z ∈ sphere c r, ‖z - c‖ = r := fun z hz ↦ by
    rwa [mem_sphere, dist_eq_norm] at hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousOn_iff.1 hφ ζ hζ (ε / 2) (by positivity)
  set A : ℝ := 2 * |M| * 4 / δ ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have hK : Tendsto (fun w : ℂ ↦ A * (r ^ 2 - ‖w - c‖ ^ 2)) (𝓝 ζ) (𝓝 0) := by
    have hcont : Continuous (fun w : ℂ ↦ A * (r ^ 2 - ‖w - c‖ ^ 2)) := by fun_prop
    have h0 : A * (r ^ 2 - ‖ζ - c‖ ^ 2) = 0 := by
      rw [hsph ζ hζ]
      ring
    have := hcont.tendsto ζ
    rwa [h0] at this
  have h1 : ∀ᶠ w in 𝓝[ball c r] ζ, A * (r ^ 2 - ‖w - c‖ ^ 2) < ε / 2 :=
    nhdsWithin_le_nhds (hK.eventually (gt_mem_nhds (by positivity)))
  have h3 : ∀ᶠ w in 𝓝[ball c r] ζ, dist w ζ < δ / 2 :=
    nhdsWithin_le_nhds (ball_mem_nhds ζ (by positivity))
  filter_upwards [h1, self_mem_nhdsWithin, h3] with w h1 h2 h3
  have hwc : ‖w - c‖ < r := by rwa [mem_ball, dist_eq_norm] at h2
  have hQ : 0 ≤ r ^ 2 - ‖w - c‖ ^ 2 := by nlinarith [norm_nonneg (w - c)]
  have hPc := combRS_tools_continuousOn_poissonKernel h2
  have hI1 : CircleIntegrable (fun z ↦ poissonKernel c w z * (φ z - φ ζ)) c r :=
    (hPc.mul (hφ.sub continuousOn_const)).circleIntegrable hr.le
  have hI2 : CircleIntegrable
      (fun z ↦ ε / 2 * poissonKernel c w z + A * (r ^ 2 - ‖w - c‖ ^ 2)) c r :=
    ((continuousOn_const.mul hPc).add continuousOn_const).circleIntegrable hr.le
  have hpt : ∀ z ∈ sphere c |r|, |poissonKernel c w z * (φ z - φ ζ)| ≤
      ε / 2 * poissonKernel c w z + A * (r ^ 2 - ‖w - c‖ ^ 2) := by
    intro z hz
    rw [abs_of_pos hr] at hz
    have hP0 := combRS_tools_poissonKernel_nonneg hz h2
    rw [abs_mul, abs_of_nonneg hP0]
    by_cases hzd : dist z ζ < δ
    · have h4 := hδφ z hz hzd
      rw [Real.dist_eq] at h4
      have h5 : poissonKernel c w z * |φ z - φ ζ| ≤ poissonKernel c w z * (ε / 2) :=
        mul_le_mul_of_nonneg_left h4.le hP0
      nlinarith [mul_nonneg hA0 hQ]
    · push Not at hzd
      have hzw : δ / 2 ≤ ‖z - w‖ := by
        have := dist_triangle z w ζ
        rw [dist_eq_norm z w] at this
        linarith
      have hφb : |φ z - φ ζ| ≤ 2 * |M| := by
        have h6 := hM z hz
        have h7 := hM ζ hζ
        rw [Real.norm_eq_abs] at h6 h7
        have := abs_sub (φ z) (φ ζ)
        have := le_abs_self M
        linarith
      have hPb : poissonKernel c w z ≤ (r ^ 2 - ‖w - c‖ ^ 2) * 4 / δ ^ 2 := by
        rw [poissonKernel_def, hsph z hz, sub_sub_sub_cancel_right]
        have hzw2 : (δ / 2) ^ 2 ≤ ‖z - w‖ ^ 2 := by
          gcongr
        have hpos : 0 < ‖z - w‖ ^ 2 := by
          have : 0 < δ / 2 := by positivity
          nlinarith
        rw [div_le_div_iff₀ hpos (by positivity)]
        nlinarith
      calc poissonKernel c w z * |φ z - φ ζ|
          ≤ poissonKernel c w z * (2 * |M|) := mul_le_mul_of_nonneg_left hφb hP0
        _ ≤ (r ^ 2 - ‖w - c‖ ^ 2) * 4 / δ ^ 2 * (2 * |M|) :=
          mul_le_mul_of_nonneg_right hPb (by positivity)
        _ = A * (r ^ 2 - ‖w - c‖ ^ 2) := by
          rw [hA]
          ring
        _ ≤ ε / 2 * poissonKernel c w z + A * (r ^ 2 - ‖w - c‖ ^ 2) := by
          nlinarith
  have hmono := Real.circleAverage_mono hI1.abs hI2 hpt
  have heq1 := combRS_tools_circleAverage_poisson_sub
    ((hφ.circleIntegrable hr.le)) h2 (φ ζ)
  have heq2 : Real.circleAverage
      (fun z ↦ ε / 2 * poissonKernel c w z + A * (r ^ 2 - ‖w - c‖ ^ 2)) c r =
      ε / 2 + A * (r ^ 2 - ‖w - c‖ ^ 2) := by
    have hP : CircleIntegrable (poissonKernel c w) c r := hPc.circleIntegrable hr.le
    have hPa : CircleIntegrable (fun z ↦ ε / 2 * poissonKernel c w z) c r := by
      have := hP.const_smul (a := ε / 2)
      exact this
    rw [Real.circleAverage_fun_add hPa (circleIntegrable_const _ _ _),
      Real.circleAverage_const]
    have := Real.circleAverage_fun_smul (a := ε / 2) (f := poissonKernel c w) (c := c) (R := r)
    simp only [smul_eq_mul] at this
    rw [this, combRS_tools_circleAverage_poissonKernel h2, mul_one]
  rw [Real.dist_eq, ← heq1]
  calc |Real.circleAverage (fun z ↦ poissonKernel c w z * (φ z - φ ζ)) c r|
      ≤ Real.circleAverage |fun z ↦ poissonKernel c w z * (φ z - φ ζ)| c r :=
        Real.abs_circleAverage_le_circleAverage_abs
    _ ≤ ε / 2 + A * (r ^ 2 - ‖w - c‖ ^ 2) := by
        rw [← heq2]
        exact hmono
    _ < ε := by linarith

end

end Ising3D
