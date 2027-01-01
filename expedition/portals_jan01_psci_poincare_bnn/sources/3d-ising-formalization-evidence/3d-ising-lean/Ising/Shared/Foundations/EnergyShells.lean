import Ising.Shared.Foundations.BondCovariance

/-!
# Energy correlations and doubling shells: definitions

Verbatim from `Challenge_full.lean`.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The energy density `ε_x = Σ_j σ_x σ_{x + e_j}`. -/
def energyAt (x : Site) (S : Finset Site) : ℝ := ∑ d : Fin 3, spin S x * spin S (x + unitVec d)

/-- The truncated energy correlation `⟨ε_x ; ε_y⟩_β`. -/
def energyCov (β : ℝ) (x y : Site) : ℝ :=
  gibbsInf β (fun S ↦ energyAt x S * energyAt y S) -
    gibbsInf β (energyAt x) * gibbsInf β (energyAt y)

/-- `(EE∞)`: `χ_E(β_c) = Σ_x ⟨ε₀ ; ε_x⟩_{β_c} = ∞`. -/
def EnergyDivergence : Prop := ¬ Summable fun x : Site ↦ energyCov criticalCoupling 0 x

/-- The cumulative bubble mass `B_n = Σ_{x ∈ [-n, n]³} G(x)²`. -/
def bubble (β : ℝ) (n : ℕ) : ℝ := ∑ x ∈ cube n, twoPoint β x ^ 2

/-- The radius at which the cumulative bubble mass first reaches `2^j`. -/
def doublingRadius (β : ℝ) (j : ℕ) : ℕ := sInf {n : ℕ | (2 : ℝ) ^ j ≤ bubble β n}

/-- The `j`-th shell on which the cumulative bubble mass doubles. -/
def doublingShell (β : ℝ) (j : ℕ) : Finset Site :=
  cube (doublingRadius β (j + 1)) \ cube (doublingRadius β j)

/-- `p̄_j`: the `G²`-weighted average of `p(x)` over the `j`-th doubling shell. -/
def shellAvoidance (β : ℝ) (j : ℕ) : ℝ :=
  (∑ x ∈ doublingShell β j, twoPoint β x ^ 2 * avoidanceProb β x) /
    ∑ x ∈ doublingShell β j, twoPoint β x ^ 2

/-- The target (T-shell), in the following reading of "doubling shells": `Σ_j 2^j p̄_j = ∞` at
`β_c`, with shells `[-R_{j+1}, R_{j+1}]³ \ [-R_j, R_j]³`, `R_j` the first radius at which the
bubble mass reaches `2^j`. -/
def TShell : Prop := ¬ Summable fun j : ℕ ↦ (2 : ℝ) ^ j * shellAvoidance criticalCoupling j

end

end Ising3D
