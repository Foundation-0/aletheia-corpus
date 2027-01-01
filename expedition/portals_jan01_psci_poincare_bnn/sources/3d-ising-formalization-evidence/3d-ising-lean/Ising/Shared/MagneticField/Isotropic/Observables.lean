import Ising.Shared.DifferentialEquations.Linear.GenDegCriterion
import Ising.Shared.MagneticField.Isotropic.Slice

/-!
# The isotropic model in a field: magnetisation and susceptibility

The general criterion of `GenDegCriterion` (superlinear degrees exclude algebraic differential
equations and closed forms of Onsager type) applies to the formal reduced pressure `f(μ, w)` of
the isotropic model in a field and to its field derivatives. With `Ψ = 3K + h + f(e^{-2h}, w)`,
the magnetisation per site is `∂Ψ/∂h = 1 - 2 μ ∂f/∂μ` and the susceptibility is
`∂²Ψ/∂h² = 4 (μ ∂/∂μ)² f`, as formal series. The operator `μ ∂/∂μ` multiplies the coefficient of
`μ^n w^m` by `n`, so it keeps the support of `f` and its nonzero coefficients at
`μ^{k³} w^{3k²}`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The Euler derivative `μ ∂/∂μ` of a formal series in `(μ, w)`: the coefficient of `μ^n w^m`
is multiplied by `n`. -/
noncomputable def isoFld_eulerMu (G : MvPowerSeries (Fin 2) ℚ) : MvPowerSeries (Fin 2) ℚ :=
  fun e ↦ (e 0 : ℚ) * MvPowerSeries.coeff e G

/-- The formal magnetisation per site `∂Ψ/∂h = 1 - 2 μ ∂f/∂μ` of the isotropic model in a
field. -/
noncomputable def isoFld_magnetization : MvPowerSeries (Fin 2) ℚ :=
  1 - (2 : ℚ) • isoFld_eulerMu isoFld_freeEnergy

/-- The formal susceptibility `∂²Ψ/∂h² = 4 (μ ∂/∂μ)² f` of the isotropic model in a field. -/
noncomputable def isoFld_susceptibility : MvPowerSeries (Fin 2) ℚ :=
  (4 : ℚ) • isoFld_eulerMu (isoFld_eulerMu isoFld_freeEnergy)

/-- The coefficients of `μ ∂G/∂μ`. -/
theorem isoFld_coeff_eulerMu (G : MvPowerSeries (Fin 2) ℚ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (isoFld_eulerMu G) = (e 0 : ℚ) * MvPowerSeries.coeff e G := rfl

/-- For every `A` there is `k ≥ 1` with `A (3k² + 1) < k³`. -/
theorem isoFld_cubic_witness (A : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ A * (3 * k ^ 2 + 1) < k ^ 3 := by
  refine ⟨4 * A + 1, by omega, ?_⟩
  have h1 : 1 ≤ (4 * A + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : (4 * A + 1) ^ 3 = (4 * A + 1) * (4 * A + 1) ^ 2 := by ring
  have h3 : A ≤ A * (4 * A + 1) ^ 2 := Nat.le_mul_of_pos_right A (by omega)
  nlinarith

/-- **Superlinear degrees.** For every `A` some monomial `μ^a w^m` of `f` has `a > A (m + 1)`:
the monomials `μ^{k³} w^{3k²}`. -/
theorem isoFld_superlinear (A : ℕ) : ∃ a m : ℕ, A * (m + 1) < a ∧
    MvPowerSeries.coeff (lowT_mono a m) isoFld_freeEnergy ≠ 0 := by
  obtain ⟨k, hk, h⟩ := isoFld_cubic_witness A
  refine ⟨k ^ 3, 3 * k ^ 2, h, fun h0 ↦ ?_⟩
  have h1 := isoFld_coeff_law.2 k hk
  rw [h0] at h1
  norm_num at h1

/-- The coefficients of the magnetisation at monomials with positive `μ`-exponent. -/
theorem isoFld_coeff_magnetization {a : ℕ} (m : ℕ) (ha : 1 ≤ a) :
    MvPowerSeries.coeff (lowT_mono a m) isoFld_magnetization =
      -(2 * (a : ℚ) * MvPowerSeries.coeff (lowT_mono a m) isoFld_freeEnergy) := by
  have hne : lowT_mono a m ≠ 0 := fun h ↦ by
    have := congrArg (fun e : Fin 2 →₀ ℕ ↦ e 0) h
    simp only [lowTM_mono_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    omega
  rw [isoFld_magnetization, map_sub, MvPowerSeries.coeff_one, map_smul,
    isoFld_coeff_eulerMu, lowTM_mono_zero, smul_eq_mul]
  simp only [hne, ↓reduceIte]
  ring

/-- The coefficients of the susceptibility. -/
theorem isoFld_coeff_susceptibility (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a m) isoFld_susceptibility =
      4 * (a : ℚ) ^ 2 * MvPowerSeries.coeff (lowT_mono a m) isoFld_freeEnergy := by
  rw [isoFld_susceptibility, map_smul, isoFld_coeff_eulerMu, isoFld_coeff_eulerMu,
    lowTM_mono_zero, smul_eq_mul]
  ring

/-- **The magnetisation.** The formal magnetisation of the isotropic model in a field satisfies
no algebraic differential equation in `w` over `ℂ(μ, w)`. -/
theorem isoFld_magnetization_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_magnetization) := by
  refine genDeg_map_hyp _ (fun m ↦ m ^ 2) (fun m a ha ↦ ?_) (fun A ↦ ?_)
  · rw [isoFld_coeff_magnetization m (by omega), isoFld_coeff_van m a ha]
    ring
  · obtain ⟨k, hk, h⟩ := isoFld_cubic_witness A
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
    refine ⟨k ^ 3, 3 * k ^ 2, h, ?_⟩
    rw [isoFld_coeff_magnetization _ hk3]
    have h1 := isoFld_coeff_law.2 k hk
    have h2 : (0 : ℚ) < ((k ^ 3 : ℕ) : ℚ) := by exact_mod_cast hk3
    have h3 : (0 : ℚ) <
        MvPowerSeries.coeff (lowT_mono (k ^ 3) (3 * k ^ 2)) isoFld_freeEnergy := by linarith
    have := mul_pos h2 h3
    linarith

/-- **The susceptibility.** The formal susceptibility of the isotropic model in a field
satisfies no algebraic differential equation in `w` over `ℂ(μ, w)`. -/
theorem isoFld_susceptibility_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_susceptibility) := by
  refine genDeg_map_hyp _ (fun m ↦ m ^ 2) (fun m a ha ↦ ?_) (fun A ↦ ?_)
  · rw [isoFld_coeff_susceptibility, isoFld_coeff_van m a ha]
    ring
  · obtain ⟨k, hk, h⟩ := isoFld_cubic_witness A
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
    refine ⟨k ^ 3, 3 * k ^ 2, h, ?_⟩
    rw [isoFld_coeff_susceptibility]
    have h1 := isoFld_coeff_law.2 k hk
    have h2 : (0 : ℚ) < ((k ^ 3 : ℕ) : ℚ) := by exact_mod_cast hk3
    have h3 : (0 : ℚ) <
        MvPowerSeries.coeff (lowT_mono (k ^ 3) (3 * k ^ 2)) isoFld_freeEnergy := by linarith
    have := mul_pos (mul_pos h2 h2) h3
    nlinarith

/-- **No Onsager-type formula for the magnetisation or the susceptibility** of the isotropic
model in a field. -/
theorem isoFld_observables_not_onsagerType :
    ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_magnetization) ∧
      ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) isoFld_susceptibility) :=
  ⟨fun h ↦ isoFld_magnetization_not_ADEu (lowTO_ADEu_of_ode (onsager_ode_of_type h 1)),
    fun h ↦ isoFld_susceptibility_not_ADEu (lowTO_ADEu_of_ode (onsager_ode_of_type h 1))⟩

end Ising3D
