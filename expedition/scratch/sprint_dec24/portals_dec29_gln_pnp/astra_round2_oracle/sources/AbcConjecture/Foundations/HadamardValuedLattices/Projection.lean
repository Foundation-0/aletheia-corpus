module

public import AbcConjecture.Foundations.HadamardValuedLattices.GeodesicLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.Barycenters.Minimizers

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Hadamard
variable {X : Type*} [MetricSpace X] [Hadamard X]

theorem exists_proj (K : Set X) (x : X) : ∃ p : X, IsClosedConvexNonempty K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := Barycenters.exists_proj K x
def proj (K : Set X) (x : X) : X := (exists_proj K x).choose
theorem exists_bary {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := Barycenters.exists_bary s w x
def bary {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (exists_bary s w x).choose
structure Commuting {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, IsClosedConvexNonempty (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  proj_mem : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end Hadamard

end AbcFoundations
