import Ising.Shared.Analysis.PowerSeries.SeriesCalcDeriv
import Ising.Shared.Isotropic.Coupling.KSeriesBounds

/-!
# The energy as an analytic function of complex `K` near `0`, and its ODE
-/

open scoped Polynomial Topology

namespace Ising3D

/-- The energy as a function of complex `K` near `0`: the sum of `E₀` at `x = tanh K`. -/
noncomputable def energyFun (K : ℂ) : ℂ :=
  seriesSum (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX) (Complex.tanh K)

/-- The derivative of the complex `tanh` where `cosh` does not vanish. -/
theorem hasDerivAt_complex_tanh {K : ℂ} (hK : Complex.cosh K ≠ 0) :
    HasDerivAt Complex.tanh (1 - Complex.tanh K ^ 2) K := by
  have h := (Complex.hasDerivAt_sinh K).div (Complex.hasDerivAt_cosh K) hK
  convert h using 1
  · funext w
    exact Complex.tanh_eq_sinh_div_cosh w
  · rw [Complex.tanh_eq_sinh_div_cosh]
    field_simp

/-- Near `0`, `cosh K ≠ 0` and `tanh K` lies in the disc of convergence `‖z‖ * 10 < 1`. -/
theorem eventually_cosh_ne_zero_tanh :
    ∀ᶠ K : ℂ in 𝓝 0, Complex.cosh K ≠ 0 ∧ ‖Complex.tanh K‖ * 10 < 1 := by
  have h1 : ∀ᶠ K : ℂ in 𝓝 0, Complex.cosh K ≠ 0 :=
    Complex.continuous_cosh.continuousAt.eventually_ne (by simp)
  have hc : ContinuousAt Complex.tanh 0 :=
    (hasDerivAt_complex_tanh (by simp)).continuousAt
  have h2 : ∀ᶠ K : ℂ in 𝓝 0, ‖Complex.tanh K‖ * 10 < 1 := by
    have hd := disc_mem_nhds_zero 10
    rw [← Complex.tanh_zero] at hd
    exact hc.preimage_mem_nhds hd
  exact h1.and h2

/-- Chain rule: the derivative of `K ↦ Σ (θ^i E₀) (tanh K)` is `Σ (θ^(i+1) E₀) (tanh K)`. -/
theorem hasDerivAt_seriesSum_iterate_tanh (i : ℕ) {K : ℂ} (hc : Complex.cosh K ≠ 0)
    (ht : ‖Complex.tanh K‖ * 10 < 1) :
    HasDerivAt (fun w : ℂ ↦ seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
        (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) (Complex.tanh w))
      (seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i + 1]
        (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) (Complex.tanh K)) K := by
  have hB := geomBounded_iterate_thetaOp_energySeriesC i
  have h1 := hasDerivAt_seriesSum (by norm_num) hB ht
  have h2 := h1.comp K (hasDerivAt_complex_tanh hc)
  rw [Function.iterate_succ_apply', seriesSum_thetaOp (by norm_num) hB ht, h1.deriv, mul_comm]
  exact h2

/-- `seriesSum` of a finite sum of geometrically bounded series, inside the disc. -/
theorem seriesSum_finset_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hF : ∀ i, GeomBounded (F i) R) {z : ℂ} (hz : ‖z‖ * R < 1) :
    seriesSum (∑ i ∈ s, F i) z = ∑ i ∈ s, seriesSum (F i) z := by
  classical
  have key : GeomBounded (∑ i ∈ s, F i) R ∧
      seriesSum (∑ i ∈ s, F i) z = ∑ i ∈ s, seriesSum (F i) z := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (0 : PowerSeries ℂ) = PowerSeries.C 0 := (map_zero _).symm
      rw [Finset.sum_empty, Finset.sum_empty, h0, seriesSum_C]
      exact ⟨geomBounded_C 0 R hR, rfl⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨geomBounded_add hR (hF a) ih.1, ?_⟩
      rw [seriesSum_add hR (hF a) ih.1 hz, ih.2]
  exact key.2

/-- `energyFun` is analytic at `0`. -/
theorem analyticAt_energyFun : AnalyticAt ℂ energyFun 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
    eventually_cosh_ne_zero_tanh.mono fun _ hK ↦
      (hasDerivAt_seriesSum_iterate_tanh 0 hK.1 hK.2).differentiableAt

/-- Near `0`, the `i`-th derivative of `energyFun` is the sum of `θ^i E₀` at `tanh K`. -/
theorem iteratedDeriv_energyFun (i : ℕ) :
    ∀ᶠ K : ℂ in 𝓝 0, iteratedDeriv i energyFun K =
      seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
        (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) (Complex.tanh K) := by
  induction i with
  | zero => exact Filter.Eventually.of_forall fun K ↦ by rw [iteratedDeriv_zero]; rfl
  | succ i ih =>
    filter_upwards [ih.eventually_nhds, eventually_cosh_ne_zero_tanh] with K hK hV
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hK]
    exact (hasDerivAt_seriesSum_iterate_tanh i hV.1 hV.2).deriv

/-- A formal constant-coefficient relation `Q(θ) E₀ = β` gives the ODE
`Q(d/dK) energyFun = β` near `0`. -/
theorem energyFun_ode (Q : ℂ[X]) (β : ℂ)
    (h : (Q.sum fun i q ↦ q • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
        (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) = PowerSeries.C β) :
    ∀ᶠ K : ℂ in 𝓝 0, (Q.sum fun i q ↦ q * iteratedDeriv i energyFun K) = β := by
  have hall := (Filter.eventually_all_finset Q.support).mpr fun i _ ↦ iteratedDeriv_energyFun i
  filter_upwards [hall, eventually_cosh_ne_zero_tanh] with K hK hV
  rw [Polynomial.sum_def] at h ⊢
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hK i hi]]
  have hs := congrArg (fun P : PowerSeries ℂ ↦ seriesSum P (Complex.tanh K)) h
  rw [seriesSum_finset_sum _ _ (by norm_num)
    (fun i ↦ geomBounded_smul _ (geomBounded_iterate_thetaOp_energySeriesC i)) hV.2,
    seriesSum_C] at hs
  simp_rw [seriesSum_smul] at hs
  exact hs

end Ising3D
