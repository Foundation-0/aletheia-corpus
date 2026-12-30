module

public import AbcConjecture.Foundations.HadamardValuedLattices.Geodesic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

class HCone (X : Type*) [MetricSpace X] extends Zero X, MulAction ℝ≥0 X where
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  dist_smul' : ∀ (a : ℝ≥0) (x y : X), dist (a • x) (a • y) = a * dist x y
  dist_ray : ∀ (a b : ℝ≥0) (x : X), dist (a • x) (b • x) = |(a:ℝ) - b| * dist x 0

namespace HCone
variable {X : Type*} [MetricSpace X] [HCone X]
def nrm (x : X) : ℝ := dist x 0
def ip (x y : X) : ℝ := (nrm x ^ 2 + nrm y ^ 2 - dist x y ^ 2) / 2
variable [Hadamard X]
def box (x y : X) : X := (2 : ℝ≥0) • Hadamard.mid x y
scoped infixl:65 " ⊞₂ " => box
structure FlatCone (K : Set X) : Prop where
  zero : (0 : X) ∈ K
  smul : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  box : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K
  add : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, ip z (x ⊞₂ y) = ip z x + ip z y
def Par (n n' z : X) : Prop := ip z n + ip z n' = 0
def boxSum (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => boxSum x n ⊞₂ x n
end HCone

end AbcFoundations
