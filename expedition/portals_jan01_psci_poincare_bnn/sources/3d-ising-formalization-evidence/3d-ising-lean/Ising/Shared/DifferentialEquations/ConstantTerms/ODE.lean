import Ising.Shared.DifferentialEquations.ConstantTerms.Rational
import Ising.Shared.DifferentialEquations.Linear.PRecToODE

/-!
# The constant term of a rational function is D-finite

The theorem `T_CT` in its differential form: with `G ∈ K[v^{±1}]⟦y, u⟧` rational and
`Φ = CT_v G` having finitely supported rows, the series `φ(y) = Φ(y, 1)` is annihilated by a
non-zero linear differential operator with polynomial coefficients (`ctRational_ode`); over
`ℂ` this is the library's predicate `IsDFinite` (`ctRational_isDFinite`).  These are
`ctRational_isPRecursive` followed by the passage `ode_of_isPRecursive` from a recurrence to a
differential equation.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **T_CT, differential form.** If `G ∈ K[v^{±1}]⟦y, u⟧` is rational and every row of
`Φ_{h,k} = CT_v [y^h u^k] G` is finitely supported with sum `f h`, then `φ = ∑_h f_h y^h`
(that is, `Φ(y, 1)`) satisfies a non-trivial linear differential equation
`∑_i q_i(y) φ^{(i)} = 0` with polynomial coefficients. -/
theorem ctRational_ode {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {G : ctSeries K ι (Fin 2)} (hG : ctRational G) (f : ℕ → K)
    (hf : ∀ h : ℕ, ∃ B : ℕ, (∀ k : ℕ, B ≤ k → ctCoeff G (ctPair h k) 0 = 0) ∧
      f h = ∑ k ∈ Finset.range B, ctCoeff G (ctPair h k) 0) :
    ∃ q : ℕ →₀ K[X], q ≠ 0 ∧
      (q.sum fun i c ↦ (c : K⟦X⟧) *
        (⇑(PowerSeries.derivative (R := K)))^[i] (PowerSeries.mk f)) = 0 :=
  ode_of_isPRecursive f (ctRational_isPRecursive hG f hf)

/-- **T_CT over `ℂ`, D-finite form.** With the notation of `ctRational_ode` and `K = ℂ`, the
series `Φ(y, 1) = ∑_h f_h y^h` is D-finite. -/
theorem ctRational_isDFinite {ι : Type*} [Fintype ι] {G : ctSeries ℂ ι (Fin 2)}
    (hG : ctRational G) (f : ℕ → ℂ)
    (hf : ∀ h : ℕ, ∃ B : ℕ, (∀ k : ℕ, B ≤ k → ctCoeff G (ctPair h k) 0 = 0) ∧
      f h = ∑ k ∈ Finset.range B, ctCoeff G (ctPair h k) 0) :
    IsDFinite (PowerSeries.mk f) :=
  isDFinite_of_isPRecursive f (ctRational_isPRecursive hG f hf)

/-- **T_CT over `ℂ` without the variable `u`, D-finite form.** If `G ∈ ℂ[v^{±1}]⟦y⟧` is
rational then `CT_v G = ∑_n (CT_v [y^n] G) y^n` is D-finite. -/
theorem ctRational_isDFinite_unit {ι : Type*} [Fintype ι] {G : ctSeries ℂ ι Unit}
    (hG : ctRational G) :
    IsDFinite (PowerSeries.mk fun n ↦ ctCoeff G (Finsupp.single () n) 0) :=
  isDFinite_of_isPRecursive _ (ctRational_isPRecursive_unit hG)

end Ising3D
