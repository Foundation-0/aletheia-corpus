import Ising.Shared.Analysis.PowerSeries.SeriesCalcDeriv
import Ising.Shared.Isotropic.Coupling.KSeriesBounds
import Ising.Shared.Isotropic.Coupling.KSeriesValues

/-!
# The `K`-derivatives of the physical pressure are the sums of `θ^i Ψ` at `tanh K`
-/

open scoped Topology

namespace Ising3D

/-- The derivative of the real `tanh`. -/
theorem hasDerivAt_real_tanh (K : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh K ^ 2) K := by
  have h := (Real.hasDerivAt_sinh K).div (Real.hasDerivAt_cosh K) (Real.cosh_pos K).ne'
  convert h using 1
  · funext w
    exact Real.tanh_eq_sinh_div_cosh w
  · rw [Real.tanh_eq_sinh_div_cosh]
    have hc := (Real.cosh_pos K).ne'
    field_simp

/-- Near `0`, `tanh K` lies in the disc `tanh² K < 1/100`. -/
theorem eventually_tanh_sq_lt :
    ∀ᶠ K : ℝ in 𝓝 0, Real.tanh K ^ 2 < 1 / 100 := by
  have hc : ContinuousAt (fun K : ℝ ↦ Real.tanh K ^ 2) 0 :=
    (hasDerivAt_real_tanh 0).continuousAt.pow 2
  exact hc.tendsto.eventually_lt_const (by simp)

/-- If `tanh² K < 1/100`, then `‖tanh K‖ * 10 < 1`. -/
theorem norm_tanh_mul_lt {K : ℝ} (hK : Real.tanh K ^ 2 < 1 / 100) :
    ‖((Real.tanh K : ℝ) : ℂ)‖ * 10 < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : Real.tanh K ^ 2 < (1 / 10) ^ 2 := by norm_num; linarith
  have h : |Real.tanh K| < 1 / 10 := abs_lt_of_sq_lt_sq h2 (by norm_num)
  linarith

/-- Chain rule: the derivative of `K ↦ Σ (θ^i Ψ) (tanh K)` (real `K`) is
`Σ (θ^(i+1) Ψ) (tanh K)`. -/
theorem hasDerivAt_seriesSum_iterate_real_tanh (i : ℕ) {K : ℝ}
    (hK : Real.tanh K ^ 2 < 1 / 100) :
    HasDerivAt (fun K' : ℝ ↦ seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
        pressureSeriesC) ((Real.tanh K' : ℝ) : ℂ))
      (seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i + 1] pressureSeriesC)
        ((Real.tanh K : ℝ) : ℂ)) K := by
  have hB := geomBounded_iterate_thetaOp_pressureSeriesC i
  have ht := norm_tanh_mul_lt hK
  have h1 := hasDerivAt_seriesSum (by norm_num) hB ht
  have h3 : HasDerivAt (fun K' : ℝ ↦ ((Real.tanh K' : ℝ) : ℂ))
      ((1 - Real.tanh K ^ 2 : ℝ) : ℂ) K := (hasDerivAt_real_tanh K).ofReal_comp
  have h2 := HasDerivAt.comp (h := fun K' : ℝ ↦ ((Real.tanh K' : ℝ) : ℂ)) K h1 h3
  rw [Function.iterate_succ_apply', seriesSum_thetaOp (by norm_num) hB ht, h1.deriv, mul_comm]
  have he : ((1 - Real.tanh K ^ 2 : ℝ) : ℂ) = 1 - ((Real.tanh K : ℝ) : ℂ) ^ 2 := by
    push_cast
    rfl
  rwa [he] at h2

/-- Near `K = 0`, the `i`-th derivative of the physical pressure is the sum of the series
`θ^i Ψ` at `x = tanh K`. -/
theorem iteratedDeriv_isoPressure_eq (i : ℕ) :
    ∀ᶠ K : ℝ in 𝓝 0, ((iteratedDeriv i isoPressure K : ℝ) : ℂ) =
      seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC)
        ((Real.tanh K : ℝ) : ℂ) := by
  induction i with
  | zero =>
    filter_upwards [eventually_tanh_sq_lt] with K hK
    rw [iteratedDeriv_zero, Function.iterate_zero_apply, seriesSum_pressureSeriesC_tanh K hK]
  | succ i ih =>
    filter_upwards [ih.eventually_nhds, eventually_tanh_sq_lt] with K hK hW
    have hd := (hasDerivAt_seriesSum_iterate_real_tanh i hW).congr_of_eventuallyEq hK
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt K hd
    have hu : HasDerivAt (iteratedDeriv i isoPressure)
        (Complex.reCLM (seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i + 1]
          pressureSeriesC) ((Real.tanh K : ℝ) : ℂ))) K := by
      convert hre using 1
      funext K'
      simp
    rw [iteratedDeriv_succ, hu.deriv]
    exact hu.ofReal_comp.unique hd

end Ising3D
