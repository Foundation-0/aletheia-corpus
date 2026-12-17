/- Reading edition
Defines effective statements on integer lattices, twisted conjugation orbits, Hodge
positive forms and cell projections, giving that orbits either commute with a vector or
have congruence moduli bounded by B^c.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.A.AdjointLatticeCongruenceStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IntegerLatticeCramerBounds : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, countable_algebraicClosure_rat z ∈ Submodule.span ℚ (countable_algebraicClosure_rat '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def CongruenceDichotomy : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → TensorMatrix g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → IsAffineModFour y → 2 ≤ B → (∀ k γ, IsShortProduct A k γ → Control (B ^ (k + 1)) (y γ)) →
  ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ φ : TensorMatrix g ℤ →+ TensorMatrix g ℤ,
    (∀ γ, placeDividesInt l (φ (y γ))) ∨ IsSpanQuotient K c fun γ => placeDividesInt l (φ (y γ))
def TwistedOrbitSpanGenerators : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* SubFamily g) (A : Set G) (y : TensorMatrix g ℤ) (B : ℝ), 2 ≤ B →
  Control B y → (∀ a ∈ A, Control B (σ a).1 ∧ Control B (σ a)⁻¹.1 ∧ Control B (σ' a).1 ∧ Control B (σ' a)⁻¹.1) →
  (∀ k γ, IsShortProduct A k γ → Control ((B ^ c) ^ (k + 1)) (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹) ∧ Control ((B ^ c) ^ (k + 1)) (adjointKron (σ γ)) ∧
    Control ((B ^ c) ^ (k + 1)) (adjointKron (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, IsShortProduct A c (w i)) ∧
    LinearIndependent ℝ (fun i => toReal2 (adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      toReal2 (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹) ∈ realSpan3 (Set.range fun i => adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹)
def SiegelPositiveFormRealization : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ GrowthBounds.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ siegelProof g, ∃ H : TensorMatrix g ℝ, H.PosDef ∧
  (∀ y z, weightedTracePairing y (thetaTerm7 (hcLe2 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, Control B (hcLe2 τ) → Control (B ^ 2) H ∧ Control (B ^ 2) H⁻¹) ∧
  ∀ A B : MatrixFamily g ℝ, (fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * hcLe2 τ * B * hcLe2 τ * J (Fin g) ℝ).trace
def CellProjectionCommutatorBounds : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ GrowthBounds.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, TorsionMatrixCompatibility 𝔩 τ → IsCellProjection 𝔩 N v → DomainSizeBound (hcLe2 τ) (hcLe2 τ) (toReal2 v) = 0 ∧
  (∀ y, weightedTracePairing (y * toReal2 v - toReal2 v * y) (thetaTerm7 (hcLe2 τ) (y * toReal2 v - toReal2 v * y)) ≤ 4 * N ^ 2 * weightedTracePairing y (thetaTerm7 (hcLe2 τ) y)) ∧
  (∀ B, 1 ≤ B → Control B (hcLe2 τ) → Control (C * N * B ^ 4) v) ∧ (∀ x, DomainSizeBound x x (toReal2 v) = 0 → x ∈ project2 𝔩.normalizer) ∧
  ∀ (α : SubFamily g) liePrime, HasBoundedDuplicationModel (intToRat α.1) 𝔩 liePrime → IsCellProjection liePrime N (adjointKron α * v * adjointKron α⁻¹)
def CommutingOrBoundedPrimeModulus : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → TensorMatrix g ℤ) (B : ℝ), TorsionMatrixCompatibility 𝔩 τ → IsCellProjection 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, Control B (x i)) → LinearIndependent ℝ (fun i => toReal2 (x i)) →
  Stab (DomainSizeBound (hcLe2 τ) (hcLe2 τ)) (Set.range x) → (∀ y ∈ realSpan3 (Set.range x), y * toReal2 v = toReal2 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, placeDividesInt l (x i * v - v * x i)) → l ∣ m
def TwistedCommutatorBound : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, StructuralData ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, TaggedSlotIndex (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, TorsionMatrixCompatibility 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : TensorMatrix g ℤ), (∀ γ, placeDividesInt l (adjointKron (ρ true γ * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def UnipotentConjugatesCoreOrModulus : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  StructuralData ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → TaggedSlotIndex (ρ false) A B → Control B (adTensor ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsInfinitesimallySymplectic ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, TorsionMatrixCompatibility 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, placeDividesInt l (adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def SmallCoreStatement : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 𝔥 hPrime7 (N : ℕ), StructuralData ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, IsSubalgebraAdmissible 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → IsSubalgebraAdmissible hPrime7 (τ false) → PrimePowerOrbitLocalSpec (hPrime7 : Set (MatrixFamily g ℚ)) N →
  TorsionMatrixCompatibility hPrime7 (s false) → Small2 (s false) ((N + 2) ^ c)

end Siegel2.uniformHeightOrSubspace
