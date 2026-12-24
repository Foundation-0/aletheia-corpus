/- Reading edition
Packages basic matrix exponential facts and a local transitivity statement for orbits
under exponentiated adjoint actions, and records that several structural hypotheses
together imply local transitivity.
-/

import P.PureShimura.P.PeriodDomainChartSpecifications

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N
open Matrix Complex Filter Topology PureShimura2.Datum2 NormedSpace

def MatrixExpFacts : Prop := (∀ (n : ℕ) (A : SquareMatrix n ℝ), (∀ (c : ℝ) v, A *ᵥ v = c • v → exp A *ᵥ v = Real.exp c • v) ∧
    (∀ S : Submodule ℝ (Vec2 n ℝ), (∀ v ∈ S, A *ᵥ v ∈ S) → ∀ v ∈ S, exp A *ᵥ v ∈ S) ∧ exp A * exp (-A) = 1) ∧
  ∀ D : Datum2, Continuous (fun Z => exp (ad D.L ℝ Z)) ∧
    ∀ Z, ad D.L ℝ Z ^ 3 = 0 → (exp (ad D.L ℝ Z)).map ofReal = D.e2 (permutationTags Z)
def LT : Prop := ∀ (D : Datum2) (S : Submodule ℝ (Vec2 D.n ℝ)), (∀ y ∈ D.X, ∀ v, ∃ s ∈ S, monoElt D ℝ y (v - s) = 0) →
  (∀ y ∈ D.X, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y) ∧
  ∀ p : Vec2 D.n ℝ → Prop, (∀ x ∈ D.X, ∀ Z ∈ S, p x → p (exp (ad D.L ℝ Z) *ᵥ x)) → ∀ x ∈ D.X, ∀ y ∈ D.X, p x → p y
def LocalTransitivityReduction : Prop := BoundedFrobeniusPrime → domainAutomorphismProperties → AdaptedValuationEstimates → MatrixExpFacts → LT
def AlgebraicDerivativeBounds : Prop := ∀ (D : Datum2), ∀ K ⊆ D.X, IsCompact K → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D.twistedKillingForm x *ᵥ v
def ProjectiveThetaImageInvariance : Prop := ∀ (n r : ℕ) (V : ℕ → RationalSubspace n) (S : ℕ → Vec2 n ℝ) (O : ℕ → Set (Vec2 n ℝ)), Monotone V → V 0 = ⊥ →
  (∀ i < r, S i ∈ project2 (V (i + 1)) ∧ S i ∉ project2 (V i) ∧ O i ∈ 𝓝 (S i)) →
  ∃ (m : ℕ) (N : Fin m → Vec2 n ℤ) (k : Fin m → ℕ) (c : Fin m → Vec2 n ℝ →ₗ[ℝ] ℝ), LinearIndependent ℤ N ∧
    (∀ j, k j < r ∧ matrixCentralizer (N j) ∈ V (k j + 1) ∧ (∃ s : ℝ, 0 < s ∧ s • countable_algebraicClosure_rat (matrixCentralizer (N j)) ∈ O (k j)) ∧ 0 < c j (S (k j)) ∧
      ∀ v ∈ project2 (V (k j)), c j v = 0) ∧ ∀ v ∈ project2 (V r), v = ∑ j, c j v • countable_algebraicClosure_rat (matrixCentralizer (N j))

end PureShimura2.N
