import Ising.Shared.Isotropic.Coupling.KFormalDefs
import Ising.Shared.Arithmetic.Integrality.GaussSeq
import Ising.Shared.Isotropic.Coupling.EnergyKODE
import Ising.Shared.DifferentialEquations.Linear.EntireExtension
import Ising.Shared.Analysis.Convergence.UnitDiscBound
import Ising.Shared.Analysis.Convergence.BoundedDerivInteger

/-!
# An integer series solving a constant-coefficient ODE in `K` is a polynomial over `(1 - x²)^M`
-/

open scoped Polynomial Topology

namespace Ising3D

/-- If the energy series satisfies a nontrivial constant-coefficient linear ODE in `θ = d/dK`
with constant right-hand side, then `(1 - x²)^M E₀` is a polynomial for some `M`. -/
theorem exists_polynomial_of_const_coeff_ode (Q : ℂ[X]) (hQ : Q ≠ 0) (β : ℂ)
    (h : (Q.sum fun i q ↦ q • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
        (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) = PowerSeries.C β) :
    ∃ (M : ℕ) (H : ℚ[X]),
      (1 - PowerSeries.X ^ 2) ^ M * energySeriesX = (H : PowerSeries ℚ) := by
  obtain ⟨F, A, B, hF, hFg, hA, hB, hbd⟩ := exists_entire_extension_of_const_coeff_ode energyFun
    analyticAt_energyFun Q hQ β (energyFun_ode Q β h)
  obtain ⟨M, C, hdiff, hC⟩ := exists_bounded_deriv_of_exp_type F A B hF hA hB hbd
  obtain ⟨Fint, hFint⟩ := exists_int_energySeriesX
  set Ec : PowerSeries ℂ := PowerSeries.map (algebraMap ℚ ℂ) energySeriesX with hEc
  set Pint : PowerSeries ℤ := (1 - PowerSeries.X ^ 2) ^ M * Fint with hPint
  have hP : PowerSeries.map (Int.castRingHom ℂ) Pint =
      (((1 - Polynomial.X ^ 2) ^ M : ℂ[X]) : PowerSeries ℂ) * Ec := by
    have hE : Ec = PowerSeries.map (Int.castRingHom ℂ) Fint := by
      ext n
      simp [hEc, hFint, PowerSeries.coeff_map]
    rw [hE, hPint, map_mul, map_pow, map_sub, map_one, map_pow, PowerSeries.map_X,
      Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
  have hEcb : GeomBounded Ec 10 := geomBounded_iterate_thetaOp_energySeriesC 0
  have hPb : GeomBounded (PowerSeries.map (Int.castRingHom ℂ) Pint) 10 := by
    rw [hP]
    exact geomBounded_mul (by norm_num) (geomBounded_polynomial _ 10 (by norm_num)) hEcb
  have hcont : Filter.Tendsto cartanh (𝓝 0) (𝓝 0) := by
    have := (hasDerivAt_cartanh 0 (by simp)).continuousAt.tendsto
    rwa [cartanh_zero] at this
  have hGeq : (fun z : ℂ ↦ (1 - z ^ 2) ^ M * F (cartanh z)) =ᶠ[𝓝 0]
      seriesSum (PowerSeries.map (Int.castRingHom ℂ) Pint) := by
    filter_upwards [hcont.eventually hFg, disc_mem_nhds_zero 10] with z hz hz10
    have hz1 : ‖z‖ < 1 := by
      have : 0 ≤ ‖z‖ := norm_nonneg z
      linarith
    rw [hz, energyFun, ← hEc, tanh_cartanh z hz1, hP,
      seriesSum_mul (by norm_num) (geomBounded_polynomial _ 10 (by norm_num)) hEcb hz10,
      seriesSum_polynomial]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  obtain ⟨N, hN⟩ := eventually_zero_of_bounded_deriv (fun n ↦ PowerSeries.coeff n Pint)
    (fun z : ℂ ↦ (1 - z ^ 2) ^ M * F (cartanh z)) C hdiff hC fun n ↦ by
      rw [hGeq.iteratedDeriv_eq n, iteratedDeriv_seriesSum_zero (by norm_num) hPb,
        PowerSeries.coeff_map]
      rfl
  have hQ' : (1 - PowerSeries.X ^ 2) ^ M * energySeriesX =
      PowerSeries.map (Int.castRingHom ℚ) Pint := by
    rw [hFint, hPint, map_mul, map_pow, map_sub, map_one, map_pow, PowerSeries.map_X]
  refine ⟨M, PowerSeries.trunc N ((1 - PowerSeries.X ^ 2) ^ M * energySeriesX), ?_⟩
  ext n
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · rw [hQ', PowerSeries.coeff_map, hN n (by omega), map_zero]

end Ising3D
