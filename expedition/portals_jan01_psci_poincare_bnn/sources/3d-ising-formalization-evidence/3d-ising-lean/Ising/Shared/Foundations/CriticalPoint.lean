import Ising.Shared.Foundations.GibbsModel

/-!
# The critical point, the reduced physical pressure and the hypothesis `H-sing_L`

Definitions of `Challenge_full.lean` (handoff package §0), verbatim.
-/

noncomputable section

open Filter Topology

namespace Ising3D

/-- The centred cube `[-n, n]³`. -/
def cube (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) n

/-- The finite-volume Gibbs expectation `⟨A⟩_{Λ,K,h}` of an observable `A`, a function of the
set of minus spins. -/
def gibbs (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (A : Finset Site → ℝ) : ℝ :=
  (∑ S ∈ Λ.powerset, A S * boltzmann Λ K h S) / partitionFn Λ K h

/-- The reduced physical pressure as a function of `t = tanh² K`:
`ψ(K) - ln 2 + (3/2) ln(1 - t)`. On the convergence domain it is the sum of the series `p(t)`. -/
def reducedPressure (t : ℝ) : ℝ :=
  isoPressure (Real.artanh (Real.sqrt t)) - Real.log 2 + 3 / 2 * Real.log (1 - t)

/-- The infinite-volume, zero-field, isotropic expectation `⟨A⟩_β`, the limit of the free
boundary expectations over the centred cubes. -/
def gibbsInf (β : ℝ) (A : Finset Site → ℝ) : ℝ :=
  limUnder atTop fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ β) 0 A

/-- The two-point function `G(x) = ⟨σ₀ σ_x⟩_β`. -/
def twoPoint (β : ℝ) (x : Site) : ℝ := gibbsInf β fun S ↦ spin S 0 * spin S x

/-- The critical coupling `K_c = β_c`, the supremum of the couplings with finite
susceptibility. -/
def criticalCoupling : ℝ := sSup {β : ℝ | 0 ≤ β ∧ Summable (twoPoint β)}

/-- `t_c = tanh² K_c`. -/
def criticalT : ℝ := Real.tanh criticalCoupling ^ 2

/-- `H-sing_L`: the high-temperature germ `p`, continued analytically along `[0, t_c)`, cannot be
continued analytically across `t_c`; that is, no function analytic near the whole closed interval
`[0, t_c]` has `p` as its germ at `0`. -/
def HSingL : Prop :=
  ¬ ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g (Set.Icc 0 criticalT) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), g t = ∑' n : ℕ, ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ) * t ^ n

end Ising3D
