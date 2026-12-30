module

public import AbcConjecture.Foundations.HadamardValuedLattices.Hadamard
import AbcConjecture.Foundations.HadamardValuedLattices.Geodesics.Existence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace Hadamard
variable {X : Type*} [MetricSpace X] [Hadamard X]

theorem exists_geo (x y : X) (t : ℝ) : ∃ p : X, t ∈ Set.Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  Geodesics.exists_isPt x y t
def geo (x y : X) (t : ℝ) : X := (exists_geo x y t).choose
def mid (x y : X) : X := geo x y (1 / 2)
theorem dist_geodesic_sq_le (x y z : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : dist z (geo x y t) ^ 2 ≤
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  (exists_geo x y t).choose_spec ht z
def GConvex (K : Set X) : Prop := ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0:ℝ) 1, geo x y t ∈ K
def GConcave (f : X → ℝ) : Prop :=
  ∀ x y, ∀ t ∈ Set.Icc (0:ℝ) 1, (1 - t) * f x + t * f y ≤ f (geo x y t)
structure IsClosedConvexNonempty (K : Set X) : Prop where
  closed : IsClosed K
  convex : GConvex K
  ne : K.Nonempty
def indMean (x : ℕ → X) : ℕ → X
  | 0 => x 0
  | n + 1 => geo (indMean x n) (x (n + 1)) (1 / (n + 2))
def IsRay (γ : ℝ≥0 → X) (c : ℝ) : Prop := ∀ s t, dist (γ s) (γ t) = c * |(s:ℝ) - t|
def auxiliaryFunction₃ (γ : ℝ≥0 → X) (n : X) : ℝ :=
  limUnder atTop fun t : ℝ≥0 => (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)
end Hadamard

end AbcFoundations
