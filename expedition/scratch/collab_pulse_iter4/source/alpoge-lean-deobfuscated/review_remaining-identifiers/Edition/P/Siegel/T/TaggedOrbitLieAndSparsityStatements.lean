/- Reading edition
Defines statements producing holomorphic commutator lifts, many special points with
bounded Lie data, propagation of small commutators, common bounded Lie subalgebras, and
congruence sparsity for twisted and unipotent orbits.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.R.ReductionDependencyStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def HolomorphicCommutatorKernelLift : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ y : TensorMatrix g ℝ, ∃ F : Point3 g → TensorMatrix g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ heightSubmodule g, (DomainSizeBound (imagPartMatrix w) (imagPartMatrix w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → Control B (imagPartMatrix w) →
    (Control μ y → Control (B ^ c * μ) (F w)) ∧ (Control μ (F w) → Control (B ^ c * μ) ((DomainSizeBound (imagPartMatrix w) (imagPartMatrix w) ^ 2) y))
def ManySpecialPointsBoundedVector : Prop := ∀ g c₀, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y Z : ℝ),
  TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (τ₀ false)) → Y ≤ Z → ∃ (v : TensorMatrix g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ Control (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, IsSubalgebraAdmissible 𝔥 (τ false) ∧ IsCellProjection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def SmallOrbitCommutatorVanishes : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 (A : Set G) (B η : ℝ) (v : TensorMatrix g ℤ),
  StructuralData ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → TaggedSlotIndex (ρ false) A B → Control B v → ∀ τ ∈ 𝒯, Control B (hcLe2 (τ false)) →
  DomainSizeBound (hcLe2 (τ false)) (hcLe2 (τ false)) (toReal2 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, IsShortProduct A c γ →
    Control η ((DomainSizeBound (hcLe2 (act2 (ρ false γ).1 (τ false))) (hcLe2 (act2 (ρ false γ).1 (τ false))) ^ 2) (toReal2 v))) →
  ∀ τ' ∈ 𝒯, DomainSizeBound (hcLe2 (τ' false)) (hcLe2 (τ' false)) (toReal2 v) = 0
def CommonBoundedLieSubalgebra : Prop := ∀ g c₀, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ),
  TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), IsSubalgebraAdmissible 𝔥 (τ false) ∧
    PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, TorsionMatrixCompatibility 𝔥 (τ' false)
def TwistedCongruenceSparsity : Prop := ∀ g c₀, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ) (α κ : SubFamily g) b 𝔥 N v
  (K : ℕ), TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (act2 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsSubalgebraAdmissible 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ siegelProof g → (fun j => cond j (act2 κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (act2 κ.1 b) → s true ≠ act2 κ.1 (s false) →
  Small2 (s false) (Y ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator →
    ∀ v' : TensorMatrix g ℤ, IsSpanQuotient K c fun γ =>
      placeDividesInt l (adjointKron (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * κ * (ρ false γ)⁻¹))
def UnipotentCongruenceSparsity : Prop := ∀ g c₀, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ) (α : SubFamily g) (T : G) 𝔥 N v
  (K : ℕ), TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (act2 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, IsSubalgebraAdmissible 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (act2 (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsInfinitesimallySymplectic ((ρ false T).1 - 1) →
  Small2 (s false) (Y ^ c) ∨ ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator →
    IsSpanQuotient K c fun γ => placeDividesInt l (adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1))

end Siegel2.uniformHeightOrSubspace
