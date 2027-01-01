import Ising.Shared.Consequences.DifferentialEquations.Artanh
import Ising.Shared.Consequences.Correlations.Misc
import Ising.Shared.Lattice.Currents.SourceDefs

/-!
# Strips, their transfer recursion and rational slices: definitions
-/

open scoped Polynomial PowerSeries

noncomputable section

namespace Ising3D

/-- The cross-section of a strip: the `W × W'` rectangle in the plane `x₀ = 0`. -/
def crossSection (W W' : ℕ) : Finset Site := box ![1, W, W']

/-- The source polynomial of the cross-section: the generating polynomial of the bond sets of
the cross-section whose set of odd-degree sites is `D`. -/
def sourcePoly (W W' : ℕ) (D : Finset Site) : MvPolynomial (Fin 3) ℤ :=
  ∑ B ∈ (bonds (crossSection W W')).powerset.filter (fun B ↦ oddSites B = D),
    ∏ b ∈ B, MvPolynomial.X b.2

/-- The transfer kernel: the layer `S` of occupied longitudinal bonds is followed by a
cross-section bond set with odd sites `S ∆ S'`. -/
def transferKernel (W W' : ℕ) (S' S : Finset Site) : MvPolynomial (Fin 3) ℤ :=
  sourcePoly W W' (symmDiff S S') * MvPolynomial.X 0 ^ S.card

/-- The strip vector: `stripVec W W' L S` is the generating polynomial of the bond sets of the
strip of length `L` whose odd sites are the copy of `S` in the last layer. -/
def stripVec (W W' : ℕ) : ℕ → Finset Site → MvPolynomial (Fin 3) ℤ
  | 0, S => if S = ∅ then 1 else 0
  | L + 1, S' =>
    ∑ S ∈ (crossSection W W').powerset, transferKernel W W' S' S * stripVec W W' L S

/-- An integer polynomial as a power series with rational coefficients. -/
def toSeries (p : MvPolynomial (Fin 3) ℤ) : MvPowerSeries (Fin 3) ℚ :=
  ((MvPolynomial.map (Int.castRingHom ℚ) p : MvPolynomial (Fin 3) ℚ) : MvPowerSeries (Fin 3) ℚ)

/-- The limiting normalised strip vector: its coefficient at `n` is that of
`v_L(S) / v_L(∅)` for `L = n 0 + 1` (the coefficient is stable from there on). -/
def stripEig (W W' : ℕ) (S : Finset Site) : MvPowerSeries (Fin 3) ℚ := fun n ↦
  MvPowerSeries.coeff n
    (toSeries (stripVec W W' (n 0 + 1) S) * (toSeries (stripVec W W' (n 0 + 1) ∅))⁻¹)

/-- The limiting ratio `Z_{L+1} / Z_L` of the strip partition functions: its coefficient at `n`
is that of the ratio for `L = n 0`. -/
def stripRatio (W W' : ℕ) : MvPowerSeries (Fin 3) ℚ := fun n ↦
  MvPowerSeries.coeff n
    (toSeries (stripVec W W' (n 0 + 1) ∅) * (toSeries (stripVec W W' (n 0) ∅))⁻¹)

/-- A power series is rational: `D · g = N` for polynomials `N`, `D` with `D(0) ≠ 0`. -/
def IsRatSeries (g : ℚ⟦X⟧) : Prop :=
  ∃ N D : ℚ[X], D.coeff 0 ≠ 0 ∧ (D : ℚ⟦X⟧) * g = (N : ℚ⟦X⟧)

end Ising3D
