import Ising.Shared.Anisotropic.DifferentialEquations.Definitions

/-!
# Onsager-type closed forms: definitions

Onsager's solution of the two-dimensional Ising model writes the free energy as a torus mean
`(2π)^{-2} ∫∫ log P(t, e^{iθ₁}, e^{iθ₂}) dθ₁ dθ₂` of the logarithm of a Laurent polynomial in
the angle variables whose coefficients are polynomials in the couplings `t_d = tanh K_d`. The
Kaufman, Kac–Ward and free-fermion (Pfaffian) solutions have the same shape, with `m` angles and
`P` a determinant. This file fixes the class precisely, at the level of high-temperature
expansions (all objects are formal power series in the couplings).

* `onsager_Angle m`: Laurent polynomials in `m` angle variables `z_j = e^{iθ_j}`.
* `onsager_Ser n m`: formal power series in `n` couplings with coefficients in `onsager_Angle m`.
* `onsager_torusMean`: the torus mean, i.e. the constant term in the angles, coefficientwise.
* `onsager_log P`: the series `log P` for `P(0, z) = 1`.
* `OnsagerType F`: `F` is a constant plus a finite `ℂ`-linear combination of torus means of
  logarithms of such `P`.
* `onsager_pressureSeries`: the high-temperature expansion of the zero-field pressure of the
  anisotropic nearest-neighbour Ising model on `ℤ³` in the variables `t_d = tanh K_d`.

For the proof that this series is not of Onsager type the file also defines the operators used
in the elimination argument: Euler operators `δ_i = t_i ∂/∂t_i` in the couplings, derivatives
`∂/∂z_j` in the angles, the residue in the angles, the rational series `A/B`, and the property of
being annihilated by a nonzero linear partial differential operator with polynomial
coefficients.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- Laurent polynomials in `m` angle variables `z_j = e^{iθ_j}` (the monoid algebra of `ℤ^m`). -/
abbrev onsager_Angle (m : ℕ) : Type := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)

/-- Formal power series in `n` coupling variables whose coefficients are Laurent polynomials in
`m` angle variables. -/
abbrev onsager_Ser (n m : ℕ) : Type := MvPowerSeries (Fin n) (onsager_Angle m)

/-- The torus mean `(2π)^{-m} ∫_{[0,2π]^m} f(t, e^{iθ}) dθ`, computed coefficientwise: the
coefficient of `t^e` is the constant term (coefficient of `z^0`) of the coefficient of `t^e`. -/
noncomputable def onsager_torusMean {n m : ℕ} (f : onsager_Ser n m) : MvPowerSeries (Fin n) ℂ :=
  fun e ↦ (MvPowerSeries.coeff e f).coeff 0

/-- The logarithm `log P = Σ_{k ≥ 1} (-1)^{k+1} (P - 1)^k / k` of a polynomial `P` in the
couplings with Laurent-polynomial coefficients in the angles; it is the expansion of `log P`
when `P(0, z) = 1`. -/
noncomputable def onsager_log {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m)) :
    onsager_Ser n m :=
  (PowerSeries.log ℂ).subst ((P : onsager_Ser n m) - 1)

/-- **Onsager-type closed form.** A series `F` in `n` couplings is of Onsager type if, for some
number `m` of angles, it is a constant plus a finite `ℂ`-linear combination of torus means
`(2π)^{-m} ∫ log P_i(t, e^{iθ}) dθ`, where each `P_i` is a polynomial in the couplings with
Laurent-polynomial coefficients in the angles and `P_i(0, z) = 1` (the integrand is trivial at
infinite temperature; a nonzero constant value can be absorbed into the constant). -/
def OnsagerType {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) : Prop :=
  ∃ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ) (P : Fin k → MvPolynomial (Fin n) (onsager_Angle m)),
    (∀ i, MvPolynomial.constantCoeff (P i) = 1) ∧
      F = MvPowerSeries.C c + ∑ i, lam i • onsager_torusMean (onsager_log (P i))

/-- The squaring substitution `F(t) ↦ F(t₀², …, t_{n-1}²)`. -/
noncomputable def onsager_sq {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ :=
  MvPowerSeries.subst (fun i : Fin n ↦ (MvPowerSeries.X i : MvPowerSeries (Fin n) ℂ) ^ 2) F

/-- The high-temperature expansion of the zero-field pressure of the nearest-neighbour Ising
model on `ℤ³` with couplings `K_0, K_1, K_2`, in the variables `t_d = tanh K_d`:
`ψ = ln 2 - ½ Σ_d ln(1 - t_d²) + f(t_0², t_1², t_2²)`, where `f = htFreeEnergy`. On an explicit
polydisc the series sums to the pressure (`pressure_eq_elementary_add_series_aniso`). -/
noncomputable def onsager_pressureSeries : MvPowerSeries (Fin 3) ℂ :=
  MvPowerSeries.C (Real.log 2 : ℂ) -
      (1 / 2 : ℂ) • ∑ d : Fin 3,
        (PowerSeries.log ℂ).subst (-(MvPowerSeries.X d : MvPowerSeries (Fin 3) ℂ) ^ 2) +
    onsager_sq (MvPowerSeries.map (algebraMap ℚ ℂ) htFreeEnergy)

/-! ## Operators for the elimination argument -/

/-- The Euler operator power `δ^a = ∏_i (t_i ∂/∂t_i)^{a_i}`: it multiplies the coefficient of
`t^e` by `∏_i e_i^{a_i}`. -/
noncomputable def onsager_eulerPow {n : ℕ} {R : Type*} [CommSemiring R] (a : Fin n →₀ ℕ)
    (F : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun e ↦ (∏ i, ((e i : ℕ) : R) ^ a i) * MvPowerSeries.coeff e F

/-- A single Euler operator `δ_j = t_j ∂/∂t_j`. -/
noncomputable def onsager_euler {n : ℕ} {R : Type*} [CommSemiring R] (j : Fin n)
    (F : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  onsager_eulerPow (Finsupp.single j 1) F

/-- The operator monomial `t^α δ^a` applied to a series. -/
noncomputable def onsager_eulerMono {n : ℕ} (α a : Fin n →₀ ℕ) (F : MvPowerSeries (Fin n) ℂ) :
    MvPowerSeries (Fin n) ℂ :=
  MvPowerSeries.monomial α 1 * onsager_eulerPow a F

/-- `F` is annihilated by a nonzero linear partial differential operator with polynomial
coefficients, written in Euler form: `Σ_{α, a} c_{α,a} t^α δ^a F = 0` with `c ≠ 0`. -/
def onsager_EulerAnnihilated {n : ℕ} (F : MvPowerSeries (Fin n) ℂ) : Prop :=
  ∃ c : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) →₀ ℂ, c ≠ 0 ∧
    (c.sum fun p r ↦ r • onsager_eulerMono p.1 p.2 F) = 0

/-- `g = A / B` for polynomials `A, B` in the couplings with Laurent-polynomial coefficients in
the angles and `B(0, z) = 1`. -/
def onsager_IsRat {n m : ℕ} (g : onsager_Ser n m) : Prop :=
  ∃ A B : MvPolynomial (Fin n) (onsager_Angle m), MvPolynomial.constantCoeff B = 1 ∧
    (B : onsager_Ser n m) * g = A

/-- The derivative `∂/∂z_j` on Laurent polynomials in the angles: `z^b ↦ b_j z^{b - e_j}`. -/
noncomputable def onsager_dz {m : ℕ} (j : Fin m) : Module.End ℂ (onsager_Angle m) :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap ∘ₗ
    (Finsupp.lsum ℂ fun b : Fin m →₀ ℤ ↦
      ((b j : ℤ) : ℂ) • Finsupp.lsingle (b - Finsupp.single j 1)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The angle derivative power `∂_z^γ = ∏_j (∂/∂z_j)^{γ_j}`. -/
noncomputable def onsager_dzPow {m : ℕ} (γ : Fin m →₀ ℕ) : Module.End ℂ (onsager_Angle m) :=
  ((List.finRange m).map fun j ↦ onsager_dz j ^ γ j).prod

/-- The operator monomial `t^α δ^a ∂_z^γ` on series with Laurent-polynomial coefficients: the
angle derivative acts coefficientwise, then the Euler power, then multiplication by `t^α`. -/
noncomputable def onsager_op {n m : ℕ} (α a : Fin n →₀ ℕ) (γ : Fin m →₀ ℕ)
    (g : onsager_Ser n m) : onsager_Ser n m :=
  MvPowerSeries.monomial α 1 *
    onsager_eulerPow a (fun e ↦ onsager_dzPow γ (MvPowerSeries.coeff e g))

/-- A finite `ℂ`-linear combination `Σ c_{α,a,γ} t^α δ^a ∂_z^γ` of operator monomials, applied
to a series. No multiplication by the angle variables occurs. -/
noncomputable def onsager_opApply {n m : ℕ}
    (c : ((Fin n →₀ ℕ) × (Fin n →₀ ℕ)) × (Fin m →₀ ℕ) →₀ ℂ) (g : onsager_Ser n m) :
    onsager_Ser n m :=
  c.sum fun p r ↦ r • onsager_op p.1.1 p.1.2 p.2 g

/-- The exponent `(-1, …, -1) ∈ ℤ^m`. -/
noncomputable def onsager_negOne (m : ℕ) : Fin m →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun _ ↦ -1

/-- The residue in the angles: the coefficient of `z_0^{-1} ⋯ z_{m-1}^{-1}`, coefficientwise
in the couplings. -/
noncomputable def onsager_residue {n m : ℕ} (h : onsager_Ser n m) : MvPowerSeries (Fin n) ℂ :=
  fun e ↦ (MvPowerSeries.coeff e h).coeff (onsager_negOne m)

/-- Multiplication by the angle monomial `z_0^{-1} ⋯ z_{m-1}^{-1}`. -/
noncomputable def onsager_zInv {n m : ℕ} (g : onsager_Ser n m) : onsager_Ser n m :=
  MvPowerSeries.C (AddMonoidAlgebra.single (onsager_negOne m) (1 : ℂ)) * g

end Ising3D
