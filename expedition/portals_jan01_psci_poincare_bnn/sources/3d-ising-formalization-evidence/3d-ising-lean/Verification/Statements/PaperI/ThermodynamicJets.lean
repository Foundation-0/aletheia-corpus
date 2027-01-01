import Verification.Statements.PaperI.PressureSeries
import Verification.Statements.PaperI.ModTwoJets

noncomputable section

namespace Ising3D

/-! ## Thermodynamic series and weighted jet spans

Theorem 4.4 studies pairs and triples of ordinary derivatives over `ℂ(z)`.
Theorem 4.5 instead counts monomials of bounded weight in normalized Hasse
derivatives over `𝔽₂`. The order `j` contributes weight `j` per factor.
-/

section
noncomputable section
open PowerSeries

/-- The reduced free energy `F(z) = p(z²)` in `ℂ⟦z⟧`. -/
def artIndepF : ℂ⟦X⟧ := map (algebraMap ℚ ℂ) (expand 2 two_ne_zero isotropicSeries)

/-- `H = F'` in `ℂ⟦z⟧`. -/
def artIndepH : ℂ⟦X⟧ := PowerSeries.derivative artIndepF

/-- The pressure `P = log 2 - (3/2) log(1 - z²) + F`; the middle term is
`Σ_{n ≥ 2, n even} (3/n) zⁿ`. -/
def artIndepP : ℂ⟦X⟧ :=
  C (Real.log 2 : ℂ) + mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artIndepF

/-- The energy per site `u = -J (3z + (1 - z²) H)` for a coupling `J`. -/
def artIndepEnergy (J : ℂ) : ℂ⟦X⟧ := -(C J * (3 * X + (1 - X ^ 2) * artIndepH))

/-- The weighted polynomial span `𝒲_f(N) ⊆ F₂⸨z⸩`: the `F₂`-span of the monomials
`z^k Π_j a_j(f)^{e_j}` of weight `k + Σ_j j e_j ≤ N`, `a_j(f) = ∂^{[j]} f / f` (Section 4). -/
def artIndepWeightSpan (f : (ZMod 2)⟦X⟧) (N : ℕ) :
    Submodule (ZMod 2) (LaurentSeries (ZMod 2)) :=
  Submodule.span (ZMod 2) {w | ∃ (k : ℕ) (e : ℕ →₀ ℕ), k + e.sum (fun j m ↦ j * m) ≤ N ∧
    w = ((X : (ZMod 2)⟦X⟧) : LaurentSeries (ZMod 2)) ^ k * e.prod (fun j m ↦ modTwoJet f j ^ m)}

end

end

end Ising3D
