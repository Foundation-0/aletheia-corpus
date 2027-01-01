import Ising.Shared.Foundations.PressureSeries

/-!
# The physical model: Gibbs weights, partition function, pressure

The definitions of `Challenge_full.lean` (handoff package §0), verbatim: a spin configuration on
a finite region is given by its set of minus spins; the pressure is the `limUnder` limit over
boxes with free boundary and all sides tending to infinity.
-/

noncomputable section

open Filter Topology

namespace Ising3D

/-- The spin at `x` in the configuration whose set of minus spins is `S`. -/
def spin {α : Type*} [DecidableEq α] (S : Finset α) (x : α) : ℝ := if x ∈ S then -1 else 1

/-- The Boltzmann weight `exp(Σ_{⟨x,y⟩} K_d σ_x σ_y + h Σ_x σ_x)` on the region `Λ` with free
boundary; the configuration is given by its set `S ⊆ Λ` of minus spins. -/
def boltzmann (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (S : Finset Site) : ℝ :=
  Real.exp (∑ b ∈ bonds Λ, K b.2 * spin S b.1 * spin S (b.1 + unitVec b.2) +
    h * ∑ x ∈ Λ, spin S x)

/-- The partition function `Z_Λ(K, h)`. -/
def partitionFn (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  ∑ S ∈ Λ.powerset, boltzmann Λ K h S

/-- The pressure `lim_N N⁻¹ ln Z_N(K, h)`, the limit over boxes with all sides tending to
infinity. -/
def pressure (K : Fin 3 → ℝ) (h : ℝ) : ℝ :=
  limUnder atTop fun L : Fin 3 → ℕ ↦
    Real.log (partitionFn (box L) K h) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)

/-- The isotropic zero-field pressure `ψ(K)`. -/
def isoPressure (K : ℝ) : ℝ := pressure (fun _ ↦ K) 0

end Ising3D
