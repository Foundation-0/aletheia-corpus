/- Reading edition
States orbit escape, span denominator, Gram trace and Hodge form estimates for adjoint
actions on matrix lattices, with assembly implications producing bounded divisors when
commutation fails.
-/

import P.Siegel.S.SiegelPeriodComparisonStatements
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def IsAffineModFour {G V : Type} [Group G] [AddCommGroup V] (y : G → V) : Prop :=
  ∀ γ, ∃ M : V →+ V, ∀ δ, y (γ * δ) = y δ + 4 • M (y δ)
def countable_algebraicClosure_rat {p : Type} (x : p → ℤ) : p → ℚ := fun i => x i

def ShortWordNonvanishing : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (m : ℕ) (P : MvPolynomial p ℚ),
  Submonoid.closure A = ⊤ → IsAffineModFour y → P.totalDegree ≤ m → (∃ γ, eval (countable_algebraicClosure_rat (y γ)) P ≠ 0) →
    ∃ γ, IsShortProduct A ((m + 1) ^ Fintype.card p) γ ∧ eval (countable_algebraicClosure_rat (y γ)) P ≠ 0
def CommonNonvanishingElement : Prop := ∀ (G V : Type) [Group G] [AddCommGroup V] (y : G → V) (Φ : Finset (V →+ ℤ)), IsAffineModFour y →
  (∀ φ ∈ Φ, ∃ γ, φ (y γ) ≠ 0) → ∃ γ, ∀ φ ∈ Φ, φ (y γ) ≠ 0
def GlobalPositivityFromOnePoint : Prop := ∀ (G p : Type) [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G) (K : ℕ),
  Submonoid.closure A = ⊤ → IsAffineModFour y → ∃ w : Fin K → G,
    (∀ j, IsShortProduct A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧ ∀ s : Finset (Fin K),
      Fintype.card p ≤ s.card → ∀ γ, countable_algebraicClosure_rat (y γ) ∈ Submodule.span ℚ ((fun j => countable_algebraicClosure_rat (y (w j))) '' s)
def PositivityFromSlTwoFamily : Prop := ShortWordNonvanishing → CommonNonvanishingElement → GlobalPositivityFromOnePoint
def LatticeSpanDenominatorBound : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, countable_algebraicClosure_rat z ∈ Submodule.span ℚ (countable_algebraicClosure_rat '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def QuadraticFieldExtensionBound : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → TensorMatrix g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → IsAffineModFour y → 2 ≤ B → (∀ k γ, IsShortProduct A k γ → Control (B ^ (k + 1)) (y γ)) →
  ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ φ : TensorMatrix g ℤ →+ TensorMatrix g ℤ,
    (∀ γ, placeDividesInt l (φ (y γ))) ∨ IsSpanQuotient K c fun γ => placeDividesInt l (φ (y γ))
def QuadraticExtensionFromExt : Prop := GlobalPositivityFromOnePoint → LatticeSpanDenominatorBound → QuadraticFieldExtensionBound
def StabilizerFixesCentralizerModLevel : Prop := ∀ g, (∀ γ δ : SubFamily g, adjointKron (γ * δ) = adjointKron γ * adjointKron δ) ∧ adjointKron (1 : SubFamily g) = 1 ∧
  (∀ γ : SubFamily g, CongruentMod 4 γ.1 1 → placeDividesInt 4 (adjointKron γ - 1)) ∧ (∀ x : MatrixFamily g ℤ, toReal2 (adTensor x) = adTensor (toR (intToRat x))) ∧
  (∀ x : MatrixFamily g ℝ, (adTensor x).map ofReal = adTensor (toC x)) ∧
  ∀ (R : Type) [CommRing R], (∀ (y z : TensorMatrix g R) A, map_mem2 (y * z) A = map_mem2 y (map_mem2 z A)) ∧
    (∀ y z : TensorMatrix g R, (∀ A, map_mem2 y A = map_mem2 z A) → y = z) ∧ (∀ x A : MatrixFamily g R, map_mem2 (adTensor x) A = x * A - A * x) ∧
    (∀ (γ : SubFamily g) (A : MatrixFamily g R), map_mem2 ((adjointKron γ).map (Int.cast : ℤ → R)) A = conjAction3 R γ A ∧
      (adjointKron γ).map (Int.cast : ℤ → R) * adTensor A = adTensor (conjAction3 R γ A) * (adjointKron γ).map (Int.cast : ℤ → R)) ∧
    (∃ φ : MatrixFamily g R →ₗ[R] TensorMatrix g R, ∀ x, φ x = adTensor x) ∧
    (∀ x y : MatrixFamily g R, adTensor (x * y - y * x) = adTensor x * adTensor y - adTensor y * adTensor x) ∧
    ∀ a : MatrixFamily g R, a * a = -1 → DomainSizeBound a a * (DomainSizeBound a a ^ 2 + 4) * (DomainSizeBound a a ^ 2 + 16) = 0
def SpanCongruenceBound : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* SubFamily g) (A : Set G) (y : TensorMatrix g ℤ) (B : ℝ), 2 ≤ B →
  Control B y → (∀ a ∈ A, Control B (σ a).1 ∧ Control B (σ a)⁻¹.1 ∧ Control B (σ' a).1 ∧ Control B (σ' a)⁻¹.1) →
  (∀ k γ, IsShortProduct A k γ → Control ((B ^ c) ^ (k + 1)) (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹) ∧ Control ((B ^ c) ^ (k + 1)) (adjointKron (σ γ)) ∧
    Control ((B ^ c) ^ (k + 1)) (adjointKron (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, IsShortProduct A c (w i)) ∧
    LinearIndependent ℝ (fun i => toReal2 (adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      toReal2 (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹) ∈ realSpan3 (Set.range fun i => adjointKron (σ (w i)) * y * adjointKron (σ' (w i))⁻¹)
def SpanCongruenceAssembly : Prop := StabilizerFixesCentralizerModLevel → SpanCongruenceBound
def GramTraceBound : Prop := ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (θ φ : Module.End ℝ V)
  (n : ℕ) (x : Fin n → V) (N : ℝ) (G A : Matrix (Fin n) (Fin n) ℝ), (∀ u w, Q u (θ w) = Q w (θ u)) →
  (∀ u, u ≠ 0 → 0 < Q u (θ u)) → θ * φ = φ * θ → (∀ u, Q (φ u) (θ (φ u)) ≤ N * Q u (θ u)) → LinearIndependent ℝ x →
  (∀ i, θ (x i) ∈ Submodule.span ℝ (Set.range x)) → (∀ i j, G i j = Q (x i) (x j) ∧ A i j = Q (φ (x i)) (φ (x j))) →
  (∀ i, φ (x i) = 0) ∨ ((G.adjugate * A).trace ≠ 0 ∧ |(G.adjugate * A).trace| ≤ n * N * |G.det|)
def WeightedTensor (g : ℕ) (R : Type) [CommRing R] : TensorMatrix g R := kroneckerMap (· * ·) (J (Fin g) R) (J (Fin g) R)
def weightedTracePairing {R : Type} [CommRing R] (y z : TensorMatrix g R) : R := (y * WeightedTensor g R * zᵀ * WeightedTensor g R).trace
def thetaTerm7 (a : MatrixFamily g ℝ) : Module.End ℝ (TensorMatrix g ℝ) := 1 + (1 / 24 : ℝ) • (DomainSizeBound a a ^ 2 * (DomainSizeBound a a ^ 2 + 16))
def HodgeFormRealization : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ siegelProof g, ∃ H : TensorMatrix g ℝ, H.PosDef ∧
  (∀ y z, weightedTracePairing y (thetaTerm7 (hcLe2 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, Control B (hcLe2 τ) → Control (B ^ 2) H ∧ Control (B ^ 2) H⁻¹) ∧
  ∀ A B : MatrixFamily g ℝ, (fun p : SymplecticIndex g × SymplecticIndex g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * hcLe2 τ * B * hcLe2 τ * J (Fin g) ℝ).trace
def HodgeFormAssembly : Prop := coefficientNorm2 → StabilizerFixesCentralizerModLevel → HodgeFormRealization
def CellProjectionEstimates : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, TorsionMatrixCompatibility 𝔩 τ → IsCellProjection 𝔩 N v → DomainSizeBound (hcLe2 τ) (hcLe2 τ) (toReal2 v) = 0 ∧
  (∀ y, weightedTracePairing (y * toReal2 v - toReal2 v * y) (thetaTerm7 (hcLe2 τ) (y * toReal2 v - toReal2 v * y)) ≤ 4 * N ^ 2 * weightedTracePairing y (thetaTerm7 (hcLe2 τ) y)) ∧
  (∀ B, 1 ≤ B → Control B (hcLe2 τ) → Control (C * N * B ^ 4) v) ∧ (∀ x, DomainSizeBound x x (toReal2 v) = 0 → x ∈ project2 𝔩.normalizer) ∧
  ∀ (α : SubFamily g) liePrime, HasBoundedDuplicationModel (intToRat α.1) 𝔩 liePrime → IsCellProjection liePrime N (adjointKron α * v * adjointKron α⁻¹)
def CellProjectionAssembly : Prop := coefficientNorm2 → hCoordBounds → LocalUniformization → SpecialLieStructure → StabilizerFixesCentralizerModLevel → HodgeFormRealization → CellProjectionEstimates
def LatticeCommutantBound : Prop := ∀ g, ∃ c : ℕ, ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → TensorMatrix g ℤ) (B : ℝ), TorsionMatrixCompatibility 𝔩 τ → IsCellProjection 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, Control B (x i)) → LinearIndependent ℝ (fun i => toReal2 (x i)) →
  Stab (DomainSizeBound (hcLe2 τ) (hcLe2 τ)) (Set.range x) → (∀ y ∈ realSpan3 (Set.range x), y * toReal2 v = toReal2 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, placeDividesInt l (x i * v - v * x i)) → l ∣ m
def CommutatorDivisorAssembly : Prop := GramTraceBound → HodgeFormRealization → CellProjectionEstimates → LatticeCommutantBound
def GradedFamilyClosureStable : Prop := ∀ g, (∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, hcLe2 τ * hcLe2 τ' = hcLe2 τ' * hcLe2 τ → τ = τ') ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯, StructuralData ρ 𝒯 → StructuralData ρ (closure 𝒯 ∩ {τ | ∀ j, τ j ∈ siegelProof g}) ∧
    ∀ i j (Λ : Set (TensorMatrix g ℤ)), (∀ γ, ∀ y ∈ Λ, adjointKron (ρ j γ) * y * adjointKron (ρ i γ)⁻¹ ∈ Λ) → ∀ τ ∈ 𝒯, ∀ y ∈ Λ,
      DomainSizeBound (hcLe2 (τ j)) (hcLe2 (τ i)) (toReal2 y) ∈ realSpan3 Λ → ∀ γ, DomainSizeBound (hcLe2 (τ j)) (hcLe2 (τ i)) (toReal2 (adjointKron (ρ j γ) * y * adjointKron (ρ i γ)⁻¹)) ∈ realSpan3 Λ
def GradedFamilyClosureAssembly : Prop := coefficientNorm2 → GramDeterminantBounds → StabilizerFixesCentralizerModLevel → GradedFamilyClosureStable
def Core {G : Type} [Group G] (σ : G →* SubFamily g) (𝔥 : Lie g) (τ : CoordinateFamily g) : Prop :=
  ∃ x : MatrixFamily g ℝ, IsInfinitesimallySymplectic x ∧ (∀ γ, conjAction3 ℝ (σ γ) x ∈ project2 𝔥.normalizer) ∧ x * hcLe2 τ ≠ hcLe2 τ * x
def TaggedSlotIndex {G : Type} [Group G] (σ : G →* SubFamily g) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, Control B (σ a).1 ∧ Control B (σ a)⁻¹.1
def hSizeBound8 : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, StructuralData ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, TaggedSlotIndex (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, TorsionMatrixCompatibility 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : TensorMatrix g ℤ), (∀ γ, placeDividesInt l (adjointKron (ρ true γ * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def MainImplication7 : Prop := coefficientNorm2 → StabilizerFixesCentralizerModLevel → SpanCongruenceBound → CellProjectionEstimates → LatticeCommutantBound → GradedFamilyClosureStable → hSizeBound8
def hVolumeBound : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  StructuralData ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → TaggedSlotIndex (ρ false) A B → Control B (adTensor ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsInfinitesimallySymplectic ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, TorsionMatrixCompatibility 𝔥 (s false) →
  IsCellProjection 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, placeDividesInt l (adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def evalReductionFromSupInf : Prop := coefficientNorm2 → StabilizerFixesCentralizerModLevel → SpanCongruenceBound → CellProjectionEstimates → LatticeCommutantBound → hVolumeBound
def LieEnvelopeDimensionCondition : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 𝔥 hPrime7 (N : ℕ), StructuralData ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, IsSubalgebraAdmissible 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → IsSubalgebraAdmissible hPrime7 (τ false) → PrimePowerOrbitLocalSpec (hPrime7 : Set (MatrixFamily g ℚ)) N →
  TorsionMatrixCompatibility hPrime7 (s false) → Small2 (s false) ((N + 2) ^ c)
def LieEnvelopeReduction : Prop := coefficientNorm2 → GramDeterminantBounds → hCoordBounds → LocalUniformization → SpecialLieStructure → SubvarietyBasicProperties → MinimalLieDomainProperties → BlockLieProducts → LieDomainTransportByIsomorphism → LatticeIndexBound → LieEnvelopeDimensionCondition
end Siegel2.uniformHeightOrSubspace
