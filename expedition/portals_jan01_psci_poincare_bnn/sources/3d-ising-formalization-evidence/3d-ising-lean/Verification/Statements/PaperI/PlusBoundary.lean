import Verification.Statements.PaperI.Spins

noncomputable section

namespace Ising3D

/-! ## Plus boundary conditions and the finite-volume sum

For the low-temperature expansion, count each bond meeting the box once.
Only spins inside the box vary. This convention determines `lowT_Z` below.
-/

section
noncomputable section
open Filter Topology

/-- The bonds `{x, x + e_d}` of `ℤ³`, encoded as `(x, d)`, with at least one end in `Λ`: the
internal bonds of `Λ` and the bonds crossing its boundary. -/
def quickEvalHt_plusBonds (Λ : Finset Site) : Finset (Site × Fin 3) :=
  (Λ ×ˢ Finset.univ) ∪ (Λ ×ˢ Finset.univ).image fun b ↦ (b.1 - unitVec b.2, b.2)

/-- The energy `Σ_{(x, d) ∈ E} K_d σ_x σ_{x + e_d}` of the bonds `E` in the configuration with set
of minus spins `S`. -/
def quickEvalHt_energy (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ) (S : Finset Site) : ℝ :=
  ∑ b ∈ E, K b.2 * (spin S b.1 * spin S (b.1 + unitVec b.2))

/-- The unnormalised expectation `Σ_{S ⊆ Λ} A(S) exp(energy_E(S))`. The spins outside `Λ` are `+1`
(as `S ⊆ Λ`); the partition function is the value at the observable `1`. -/
def quickEvalHt_sum (Λ : Finset Site) (E : Finset (Site × Fin 3)) (K : Fin 3 → ℝ)
    (A : Finset Site → ℝ) : ℝ :=
  ∑ S ∈ Λ.powerset, A S * Real.exp (quickEvalHt_energy E K S)

end

end

end Ising3D
