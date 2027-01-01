import Ising.Shared.ClosedForms.Onsager.ODE
import Ising.Shared.ClosedForms.Onsager.ToADE
import Ising.Shared.LowTemperature.Expansion.FormalObstruction

/-!
# No Onsager-type closed form at low temperature

The formal low-temperature reduced pressure `f(q, u)` of the plus-boundary Ising model on `ℤ³`
with `K_y = K_z = K_⊥`, `q = e^{-4K_x}`, `u = e^{-4K_⊥}` (`lowT_freeEnergy`), is not of Onsager
type, neither in the variables `q, u` nor in `e^{-2K_x}, e^{-2K_⊥}` (that is, after the squaring
substitution `f(s², v²)`).

An Onsager-type series satisfies a nonzero ordinary linear differential equation
`Σ c_{α,k} t^α δ_u^k F = 0` in the single Euler operator `δ_u = u ∂/∂u`
(`onsager_ode_of_type` with `j = 1`); for `f(s², v²)` the parity split
`δ_v (F(v²)) = 2 (δ_u F)(v²)` (`onsager_ode_of_sq`) gives such an equation for `f`. A nonzero
equation of this form is a nonzero polynomial relation, linear in the jets `δ_u^k f` with
coefficients in `ℂ[q, u]`, that is `lowT_SatisfiesADEu f`, which `lowT_formal_main` excludes.
-/

namespace Ising3D

/-- The jet `δ_u^k G` of `mixedJet` (no `q`-derivative) is the Euler power `δ^{k e_1} G`. -/
theorem lowTO_mixedJet_eq_eulerPow (G : MvPowerSeries (Fin 2) ℂ) (k : ℕ) :
    mixedJet G k 0 = onsager_eulerPow (Finsupp.single 1 k) G := by
  ext e
  rw [mixedJet, Function.iterate_zero, id, onsager_ade_coeff_euler_one_iterate]
  change _ = (∏ i, ((e i : ℕ) : ℂ) ^ (Finsupp.single (1 : Fin 2) k) i) *
    MvPowerSeries.coeff e G
  rw [Fin.prod_univ_two]
  simp

/-- A nonzero ordinary linear differential equation `Σ c_{α,k} t^α δ_u^k G = 0` in the Euler
operator `δ_u = u ∂/∂u` is an algebraic differential equation in `u` over `ℂ(q, u)`: the
polynomial `Σ_{α,k} c_{α,k} t^α X_k` is nonzero and vanishes on the jets `δ_u^k G`. -/
theorem lowTO_ADEu_of_ode {G : MvPowerSeries (Fin 2) ℂ} (h : onsager_ode_Annihilated 1 G) :
    lowT_SatisfiesADEu G := by
  classical
  obtain ⟨c, hc, hcG⟩ := h
  set P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ) :=
    ∑ p ∈ c.support, MvPolynomial.C (MvPolynomial.monomial p.1 (c p)) * MvPolynomial.X p.2
    with hP
  refine ⟨P, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hc
    have key : (P.coeff (Finsupp.single q₀.2 1)).coeff q₀.1 =
        ∑ p ∈ c.support, if p = q₀ then c p else 0 := by
      simp only [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.2 = q₀.2 <;> by_cases h2 : p.1 = q₀.1 <;>
        simp [h1, h2, MvPolynomial.coeff_monomial, Prod.ext_iff]
    simp only [Finset.sum_ite_eq' c.support q₀, hq₀, ↓reduceIte] at key
    intro hP0
    rw [hP0] at key
    exact Finsupp.mem_support_iff.mp hq₀ key.symm
  · rw [hP, map_sum, ← hcG, Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, onsager_ade_algebraMap_monomial,
      lowTO_mixedJet_eq_eulerPow, onsager_eulerMono, ← smul_mul_assoc, ← map_smul, smul_eq_mul,
      mul_one]

/-- **No Onsager-type formula in `q, u`.** The formal low-temperature reduced pressure
`f(q, u)`, `q = e^{-4K_x}`, `u = e^{-4K_⊥}`, is not a constant plus a finite `ℂ`-linear
combination of torus means of logarithms of polynomials in `q, u` with Laurent-polynomial
coefficients in the angles (normalised by `P(0, z) = 1`). -/
theorem lowT_not_onsagerType :
    ¬ OnsagerType (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) := fun h ↦
  lowT_formal_main.2.2.2.1 (lowTO_ADEu_of_ode (onsager_ode_of_type h 1))

/-- **No Onsager-type formula in `e^{-2K_x}, e^{-2K_⊥}`.** The series `f(s², v²)`, the formal
low-temperature reduced pressure in the variables `s = e^{-2K_x}`, `v = e^{-2K_⊥}`, is not of
Onsager type. -/
theorem lowT_not_onsagerType_sqrt :
    ¬ OnsagerType (onsager_sq (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy)) :=
  fun h ↦ lowT_formal_main.2.2.2.1
    (lowTO_ADEu_of_ode (onsager_ode_of_sq 1 (onsager_ode_of_type h 1)))

end Ising3D
