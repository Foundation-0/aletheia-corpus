module
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.WeightedConstraints
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace SortingNetworks
open Finset SpectralPoints
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P : Type} [Fintype V]
  {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ} {en : P → Bool → V} {n n' : P → ℕ}
  {g g' : (V → Λ → W) → E}

lemma ind_ne {p : Prop} (h : (ind p : E) ≠ 0) : p := by by_contra hp; simp [hp] at h

def NetworkCondition {k : ℕ} (en : P → Bool → V) (n : P → ℕ) (y : V → P × Fin k → W) : Prop :=
  ∀ p (j : Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)

end
end SortingNetworks
