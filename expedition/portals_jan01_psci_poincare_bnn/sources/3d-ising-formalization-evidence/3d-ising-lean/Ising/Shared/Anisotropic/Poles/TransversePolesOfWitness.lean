import Ising.Shared.Anisotropic.Poles.TransversePole
import Ising.Shared.Anisotropic.DifferentialEquations.Transverse

/-!
# The pole structure `TransversePoles` from one tree witness per prime

Glue between the residue computation of `TransversePole.lean` and the hypothesis
`TransversePoles` of the conditional form of C23 (`ADETransverse.lean`): regularity of `T_n` for
`n < 2r - 1` is unconditional (`transverseCoeff_regAt`), and the pole of `T_{2r-1}` follows from
an `OddTreeWitness r ζ` (`transverseCoeff_notMem_regAt_of_tree`).
-/

namespace Ising3D

/-- If for every prime `r` and every primitive `r`-th root of unity `ζ` there is a planar set of
`2r` sites with a unique all-odd spanning tree whose creation amplitude does not vanish at `ζ`,
then the transverse coefficients have the pole structure `TransversePoles`. -/
theorem transversePoles_of_oddTreeWitness
    (h : ∀ r : ℕ, r.Prime → ∀ ζ : ℂ, IsPrimitiveRoot ζ r → OddTreeWitness r ζ) :
    TransversePoles := by
  intro r hr ζ hζ
  have h2 := hr.two_le
  exact ⟨fun n hn R hR ↦ transverseCoeff_regAt hζ (by omega) R hR,
    fun R hR ↦ transverseCoeff_notMem_regAt_of_tree hζ (by omega) (h r hr ζ hζ) R hR⟩

end Ising3D
