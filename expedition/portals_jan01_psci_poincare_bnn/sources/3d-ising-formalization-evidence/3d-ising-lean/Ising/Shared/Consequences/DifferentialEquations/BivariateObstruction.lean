import Ising.Shared.Anisotropic.Poles.TransversePolesOfWitness
import Ising.Shared.Anisotropic.Poles.CatWitness

/-!
# No algebraic differential equation for `F(q, u)`: statement C23 of `Challenge_full.lean`

The equal-transverse germ `F(q, u) = f(q, u, u)` of the anisotropic high-temperature free energy
satisfies no algebraic differential equation over `ℂ(q, u)`.

The proof joins three developments. The strip normal form (`BondNormalForm.lean`) and its bridge
to the slices (`TransversePole.lean`) show that the coefficient `T_n(q)` of `uⁿ` is regular at a
primitive `r`-th root of unity for `n < 2r - 1`, and that the residue of `T_{2r-1}` there is a sum
of squares of real tree amplitudes. The caterpillar (`CatWitness.lean`) is a tree whose amplitude
does not vanish. Hence `T_{2r-1}` has a pole at every primitive `r`-th root of unity, for every
prime `r`, and the linearisation argument of `ADECore.lean` excludes a differential equation.
-/

namespace Ising3D

/-- The coefficients `T_n(q)` of the equal-transverse germ have the pole structure
`TransversePoles`: for every prime `r` and every primitive `r`-th root of unity `ζ`, the
coefficients `T_n` with `n < 2r - 1` are regular at `ζ` and `T_{2r-1}` is not. -/
theorem transversePoles_holds : TransversePoles :=
  transversePoles_of_oddTreeWitness fun _ hr _ hζ ↦
    exists_caterpillar_witness hr.one_lt.le hζ

/-- **C23** (Theorem A45 (N1)): `F(q, u)` satisfies no algebraic differential equation over
`ℂ(q, u)`. -/
theorem equalTransverse_no_ADE :
    ¬ SatisfiesADE₂ (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) :=
  equalTransverse_no_ADE_of_poles transversePoles_holds

end Ising3D
