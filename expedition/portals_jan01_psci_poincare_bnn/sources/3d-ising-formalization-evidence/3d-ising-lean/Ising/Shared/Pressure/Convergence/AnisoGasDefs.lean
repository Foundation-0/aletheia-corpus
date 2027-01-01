import Ising.Shared.Lattice.Clusters.ClusterDefs

/-!
# The even-subgraph gas with direction-dependent complex bond weights: definitions

`gasZ v Λ = Σ_{E ⊆ bonds Λ even} Π_{b ∈ E} v_{b.2}` and its polymers, the connected even bond
sets.
-/

noncomputable section

namespace Ising3D

/-- The weight `Π_{b ∈ E} v_{b.2}` of a bond set. -/
def bondWeight (v : Fin 3 → ℂ) (E : Finset Bond) : ℂ := ∏ b ∈ E, v b.2

/-- The even-subgraph partition function of the region `Λ` with bond weights `v`. -/
def gasZ (v : Fin 3 → ℂ) (Λ : Finset Site) : ℂ := ∑ E ∈ evenSubsets (bonds Λ), bondWeight v E

/-- The graph on the sites whose edges are the bonds of `E`. -/
def bondGraph (E : Finset Bond) : SimpleGraph Site :=
  SimpleGraph.fromRel fun x y ↦ ∃ b ∈ E, b.1 = x ∧ b.1 + unitVec b.2 = y

open Classical in
/-- The polymers of the region `Λ` through the site `x`: the even bond sets of `Λ` that meet `x`
and are connected. -/
def polymersAt (Λ : Finset Site) (x : Site) : Finset (Finset Bond) :=
  (evenSubsets (bonds Λ)).filter fun γ ↦
    x ∈ sitesOf γ ∧ ∀ y ∈ sitesOf γ, (bondGraph γ).Reachable x y

open Classical in
/-- The connected component of the site `x` in the bond set `E`: the bonds of `E` whose base
point is joined to `x` by bonds of `E`. -/
def component (E : Finset Bond) (x : Site) : Finset Bond :=
  E.filter fun b ↦ (bondGraph E).Reachable x b.1

/-- The displacement of a step: `(d, true)` is `+e_d`, `(d, false)` is `-e_d`. -/
def stepVec (s : Fin 3 × Bool) : Site := if s.2 then unitVec s.1 else -unitVec s.1

/-- The bond traversed by the step `s` from the site `y`. -/
def stepBond (y : Site) (s : Fin 3 × Bool) : Bond :=
  if s.2 then (y, s.1) else (y - unitVec s.1, s.1)

/-- The bonds traversed by the walk from `y` with steps `l`, in order. -/
def walkBonds : Site → List (Fin 3 × Bool) → List Bond
  | _, [] => []
  | y, s :: l => stepBond y s :: walkBonds (y + stepVec s) l

/-- A run of `|n|` steps along the axis `k`, in the direction of the sign of `n`. -/
def runSteps (k : Fin 3) (n : ℤ) : List (Fin 3 × Bool) :=
  List.replicate n.natAbs (k, decide (0 ≤ n))

/-- The walk coded by an initial run `n₀` along `k` followed by blocks (a step, then a run
along `k`). -/
def expandCode (k : Fin 3) (n₀ : ℤ) (bl : List ((Fin 3 × Bool) × ℤ)) : List (Fin 3 × Bool) :=
  runSteps k n₀ ++ bl.flatMap fun p ↦ p.1 :: runSteps k p.2

/-- `R · β_T`: the total weight of one block (a transverse step followed by a run). -/
def walkRho (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ) : ℝ :=
  (1 + β (σ 0)) / (1 - β (σ 0)) * (2 * β (σ 1) + 2 * β (σ 2))

/-- The bound for the total weight of the closed walks without reversals along the strong
axis `σ 0`. -/
def walkBound (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ) : ℝ :=
  (1 + β (σ 0) ^ 2) / (1 - β (σ 0) ^ 2) * β (σ 1) * walkRho σ β / (1 - walkRho σ β ^ 2)

/-- The weight of a coded walk. -/
def codeWeight (σ : Equiv.Perm (Fin 3)) (β : Fin 3 → ℝ)
    (c : ℤ × List ((Fin 3 × Bool) × ℤ)) : ℝ :=
  β (σ 0) ^ c.1.natAbs * (c.2.map fun p ↦ β p.1.1 * β (σ 0) ^ p.2.natAbs).prod

end Ising3D
