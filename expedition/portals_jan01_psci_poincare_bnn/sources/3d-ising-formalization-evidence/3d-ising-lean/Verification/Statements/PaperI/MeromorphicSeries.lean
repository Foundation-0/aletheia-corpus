import Verification.Statements.PaperI.PressureSeries

noncomputable section

namespace Ising3D

/-! ## Series for the meromorphic transcendence theorem

In Theorem 4.6, `artMerF`, `artMerH`, `artMerP` and `artMerEnergy` have the
same formulas as their `artIndep` counterparts in 4.4. The coefficient
field changes. Here `G` denotes the normalized partition function.
-/

section
noncomputable section
open PowerSeries Filter Topology
open scoped Polynomial

/-- The reduced free energy `F(z) = p(z²)` in `ℂ⟦z⟧`. -/
def artMerF : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) (expand 2 two_ne_zero isotropicSeries)

/-- The same germ with rational coefficients, `F(z) = p(z²) ∈ ℚ⟦z⟧`. -/
def artMerFQ : ℚ⟦X⟧ := expand 2 two_ne_zero isotropicSeries

/-- `H = F'` in `ℂ⟦z⟧`. -/
def artMerH : ℂ⟦X⟧ := PowerSeries.derivative artMerF

/-- The normalised unit `G = exp F`, i.e. `G(z) = E(z²)` with `E = exp p`. -/
def artMerG : ℂ⟦X⟧ :=
  map (algebraMap ℚ ℂ)
    (expand 2 two_ne_zero ((PowerSeries.exp ℚ).subst isotropicSeries : ℚ⟦X⟧))

/-- The pressure `P = log 2 - (3/2) log(1 - z²) + F`; the middle term is
`Σ_{n ≥ 2, n even} (3/n) zⁿ`. -/
def artMerP : ℂ⟦X⟧ :=
  C (Real.log 2 : ℂ) + mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artMerF

/-- The energy per site `u = -J (3z + (1 - z²) H)` for a coupling `J`. -/
def artMerEnergy (J : ℂ) : ℂ⟦X⟧ := -(C J * (3 * X + (1 - X ^ 2) * artMerH))

/-- The sum `h(z) = Σ hₙ zⁿ` of a complex power series (meaningful on its disc of convergence). -/
def artMerSum (h : ℂ⟦X⟧) (z : ℂ) : ℂ := ∑' n, coeff n h * z ^ n

end

end

end Ising3D
