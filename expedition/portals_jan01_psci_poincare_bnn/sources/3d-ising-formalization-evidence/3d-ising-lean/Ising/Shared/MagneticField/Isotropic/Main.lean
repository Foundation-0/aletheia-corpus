import Ising.Shared.MagneticField.Isotropic.Coefficients
import Ising.Shared.MagneticField.Isotropic.DifferentialLemma
import Ising.Shared.MagneticField.Isotropic.Arith
import Ising.Shared.LowTemperature.Expansion.Normalize
import Ising.Shared.LowTemperature.Expansion.Onsager

/-!
# The isotropic model in a magnetic field: no algebraic differential equation in the temperature
variable, and no closed form of Onsager type

The nearest-neighbour Ising model on `ℤ³` with one coupling `K` and a magnetic field `h`, at low
temperature or high field, in the variables `μ = e^{-2h}` and `w = e^{-4K}`. The formal reduced
pressure `f(μ, w) = lim L^{-3} log Ξ_L` (`isoFld_freeEnergy`) is `Σ_m B_m(μ) w^m` with
`B_m ∈ ℚ[μ]` of degree at most `(m/3)^{3/2}`, attained for `m = 3k²` (cubes). Hence `f` satisfies
no algebraic differential equation in `w` over `ℂ(μ, w)` (`isoFld_formal_main`), and it is not of
Onsager type, in the variables `(e^{-2h}, e^{-4K})` or `(e^{-h}, e^{-2K})`
(`isoFld_not_onsagerType`, `isoFld_not_onsagerType_sqrt`).

Unlike `isingPressure_not_onsagerType` and `lowT_not_onsagerType`, which need two different
couplings, this concerns the isotropic model; the second variable is the field. The zero-field
isotropic model is the specialisation `μ = 1`, which these statements do not reach.
-/

open Filter Topology

namespace Ising3D

/-- **Normalisation.** The plus-boundary partition function with coupling `K` and field `h` is
`exp(3K(L³ + L²) + hL³) Ξ_L(e^{-2h}, e^{-4K})`. -/
theorem isoFld_normalization (L : ℕ) (hL : 1 ≤ L) (K h : ℝ) :
    isoFld_Z L K h = Real.exp (3 * K * ((L : ℝ) ^ 3 + (L : ℝ) ^ 2) + h * (L : ℝ) ^ 3) *
      MvPolynomial.eval ![Real.exp (-2 * h), Real.exp (-4 * K)]
        (MvPolynomial.map (Int.castRingHom ℝ) (isoFld_Xi L)) := by
  rw [isoFld_Z, quickEvalHt_sum, isoFld_Xi, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hK : (fun _ : Fin 3 ↦ K) = ![K, K, K] := by
    funext i
    fin_cases i <;> rfl
  rw [hK, lowTM_energy_eq L hL K K (Finset.mem_powerset.1 hS), isoFld_half_eq]
  simp only [map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- `f` satisfies no algebraic differential equation in `w` (Euler derivative). -/
theorem isoFld_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) := by
  refine isoFld_not_ADEu_of_gap _ isoFld_phi (fun a m h ↦ ?_) (fun C h ↦ ?_)
  · refine isoFld_le_phi (isoFld_coeff_law.1 a m ?_).2
    intro h0
    apply h
    rw [MvPowerSeries.coeff_map, h0, map_zero]
  · obtain ⟨k, hk, hC, hl⟩ := isoFld_phi_gap C h
    refine ⟨3 * k ^ 2, k ^ 3, hC, ?_, hl⟩
    rw [MvPowerSeries.coeff_map]
    have h1 := isoFld_coeff_law.2 k hk
    intro h0
    have h2 : MvPowerSeries.coeff (lowT_mono (k ^ 3) (3 * k ^ 2)) isoFld_freeEnergy = 0 :=
      (algebraMap ℚ ℂ).injective (by rw [h0, map_zero])
    rw [h2] at h1
    norm_num at h1

/-- **The isotropic model in a field, formal form.** The coefficient limit exists; a monomial
`μ^n w^m` of `f` has `n ≥ 1` and `27 n² ≤ m³`; the coefficient of `μ^{k³} w^{3k²}` is at least
`1`; and `f` satisfies no algebraic differential equation in `w` over `ℂ(μ, w)`, for the Euler
derivative `w ∂/∂w` or the ordinary derivative `∂/∂w`. -/
theorem isoFld_formal_main :
    (∀ e : Fin 2 →₀ ℕ, Tendsto
        (fun L : ℕ ↦ ((MvPowerSeries.coeff e (isoFld_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
        (𝓝 ((MvPowerSeries.coeff e isoFld_freeEnergy : ℚ) : ℝ))) ∧
      (∀ n m : ℕ, MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy ≠ 0 →
        1 ≤ n ∧ 27 * n ^ 2 ≤ m ^ 3) ∧
      (∀ k : ℕ, 1 ≤ k →
        1 ≤ MvPowerSeries.coeff (lowT_mono (k ^ 3) (3 * k ^ 2)) isoFld_freeEnergy) ∧
      ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) ∧
      ¬ lowT_SatisfiesADEuOrd (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) :=
  ⟨isoFld_coeff_tendsto, isoFld_coeff_law.1, isoFld_coeff_law.2, isoFld_not_ADEu,
    fun h ↦ isoFld_not_ADEu (lowT_ADEu_of_ADEuOrd _ h)⟩

/-- **No Onsager-type formula for the isotropic model in a field.** The formal reduced pressure
`f(μ, w)`, `μ = e^{-2h}`, `w = e^{-4K}`, is not a constant plus a finite `ℂ`-linear combination
of torus means of logarithms of polynomials in `μ, w` with Laurent-polynomial coefficients in
the angles (normalised by `P(0, z) = 1`). -/
theorem isoFld_not_onsagerType :
    ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy) := fun h ↦
  isoFld_not_ADEu (lowTO_ADEu_of_ode (onsager_ode_of_type h 1))

/-- **No Onsager-type formula in `e^{-h}, e^{-2K}`.** The series `f(s², v²)`, the formal reduced
pressure in the variables `s = e^{-h}`, `v = e^{-2K}`, is not of Onsager type. -/
theorem isoFld_not_onsagerType_sqrt :
    ¬ OnsagerType (onsager_sq (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_freeEnergy)) :=
  fun h ↦ isoFld_not_ADEu (lowTO_ADEu_of_ode (onsager_ode_of_sq 1 (onsager_ode_of_type h 1)))

end Ising3D
