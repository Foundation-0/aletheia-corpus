/- Reading edition
Packages paired monodromy data with orbit divisibility, unipotent level bounds, valuation
domination counts and dimension reduction statements, and chains them into assemblies
giving counting curves and uniform level existence.
-/

import P.Siegel.A.AdjointLatticeCongruenceStatements
import P.MixedShimura.S.SpecialLocusAndLocalCaseData

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSmallRationalPoint IsSpanQuotient upper_companion bracket2 StructuralData IsShortProduct IsValuationCompatible isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def ModPrimeOrbitDivisibilityStatement : Prop := ∀ (p : Type) [Fintype p], ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → p → ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → Siegel2.uniformHeightOrSubspace.IsAffineModFour y → 2 ≤ B → (∀ k γ, IsShortProduct A k γ → ∀ i, |(y γ i : ℝ)| ≤ B ^ (k + 1)) →
  ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ φ : (p → ℤ) →+ ℤ, (∀ γ, φ (y γ) = 0) ∨
    ∃ j : ℕ, IsSpanQuotient K c fun γ => ∃ γ', ∃ s : ℤ, (∀ i, (l : ℤ) ∣ y γ i - s * y γ' i) ∧ (l : ℤ) ^ (j + 1) ∣ φ (y γ')
structure PairedMonodromyData {G : Type} [Group G] (ρ : Bool → G →* SubFamily (g + r)) (π : Bool → G →* SubFamily g) (𝒯 : Set (Bool → CoordinateFamily (g + r))) : Prop where
  mem : ∀ T ∈ 𝒯, ∀ j, T j ∈ siegelBlockMatrices g r
  rho_spec : ∀ j γ, FixesLowVectors (ρ j γ) ∧ (π j γ).1 = castBlock (ρ j γ).1
  diagonal_equalizer_stable : ∀ γ, ∀ T ∈ 𝒯, (fun j => act2 (ρ j γ).1 (T j)) ∈ 𝒯
  pure : StructuralData π ((fun T j => tau2 (T j)) '' 𝒯)
  mon : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G), ∀ Y : MatrixFamily (augmentedCoordinates g r) ℚ, IsParabolicInfinitesimal Y →
    let D := inducedMap (reindexedBlockDiagonal (T false) (T true)) - inducedMap (reindexedBlockDiagonal (T' false) (T' true))
    D * toC Y - toC Y * D = ∑ i, c i • toC (intToRat (left_auxiliary_condition_proof (ρ false (γ i)).1 (ρ true (γ i)).1) * Y *
      intToRat (left_auxiliary_condition_proof (ρ false (γ i))⁻¹.1 (ρ true (γ i))⁻¹.1) - Y)
def UnipotentGeneratedTorusAction : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (𝔲 : Sub r), PairedMonodromyData ρ π 𝒯 → depth4 𝔲 → ∀ s ∈ 𝒯,
  ∃ 𝔞 : Lie (g + r), (∀ A, A ∈ 𝔞 ↔ ∀ γ, intToRat (ρ true γ).1 * A * intToRat (ρ true γ)⁻¹.1 ∈ beta2 𝔲 (s true)) ∧
    (∀ T ∈ 𝒯, MixedShimura2.TorsionMatrixCompatibility 𝔞 (T true)) ∧ MixedShimura2.lieLocus 𝔞 (s true) ⊆ MixedShimura2.lieLocus (specialHull 𝔲 (s true)) (s true) ∧
    ∀ A, IsParabolicInfinitesimal A → A ∈ (beta2 𝔲 (s true)).normalizer → A ∈ beta2 𝔲 (s true)
def GraphDifferenceInComplexification : Prop := ∀ g r (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (𝔲 : Sub r) b, PairedMonodromyData ρ π 𝒯 → depth4 𝔲 →
  b ∈ siegelBlockMatrices g r → (fun _ => b) ∈ closure 𝒯 → ∀ s ∈ 𝒯,
  (∀ γ, Siegel2.HasBoundedDuplicationModel (intToRat (ρ true γ * (ρ false γ)⁻¹).1) (beta2 𝔲 (s true)) (beta2 𝔲 (s true))) →
    ∀ T ∈ 𝒯, inducedMap (T true) - inducedMap (T false) ∈ degreeBlock (beta2 𝔲 (s true))
def PairedSegmentOutputStatement : Prop := ∀ g r M (Y : ℕ), ∃ B : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (𝔲 : Sub r) b
  (κ : SubFamily (g + r)) (N : ℕ) t, PairedMonodromyData ρ π 𝒯 → depth4 𝔲 → FixesLowVectors κ → Control Y κ.1 → b ∈ siegelBlockMatrices g r →
  (fun j => cond j (act2 κ.1 b) b) ∈ closure 𝒯 → ∀ a ∈ 𝒯, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) N →
  SpannedByBounded (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))).toSubmodule Y → (∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (reindexedBlockDiagonal (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, Siegel2.HasBoundedDuplicationModel (intToRat (ρ true γ * κ * (ρ false γ)⁻¹).1) (beta2 𝔲 (s false)) (beta2 𝔲 (s true))) →
    ∀ α : Bool → SubFamily (g + r), (∀ j, FixesLowVectors (α j)) → (α true)⁻¹ * κ * α false ∈ degree_closure_realization g r M →
      SegmentOutputs (M := M) 𝔲 N B (act2 (α false)⁻¹.1 (s false)) (act2 (α true)⁻¹.1 (s true)) (.inl t)
def NilpotentNormalizerReduction : Prop := ∀ g (𝔥 : Lie g) (τ : CoordinateFamily g) (ν : MatrixFamily g ℚ), Siegel2.IsAdmissibleExtension 𝔥 τ → ν ∈ 𝔥.normalizer → IsInfinitesimallySymplectic ν → IsNilpotent ν → ν ≠ 0 →
  ∃ (𝔰 : Lie g) (ε : MatrixFamily g ℚ), (∀ 𝔞 : Lie g, ν ∈ 𝔞 → Siegel2.partner τ ≤ 𝔞.normalizer → Siegel2.hFinMod 𝔥 τ = Siegel2.sd τ → 𝔰 ≤ 𝔞) ∧ 𝔰 ≤ 𝔥 ∧
    ε * ε = ε ∧ εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε ∧ ε ∈ Algebra.adjoin ℚ (𝔰 : Set (MatrixFamily g ℚ)) ∧
    (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ A ∈ 𝔰, ε * A = A) ∧
    (∀ (κ : Type) (U : Submodule ℚ (Matrix (SymplecticIndex g) κ ℚ)), (∀ A ∈ 𝔰, ∀ v ∈ U, A * v ∈ U) → ∀ v ∈ U,
      ε * v ∈ Submodule.span ℚ {x | ∃ A ∈ 𝔰, ∃ w ∈ U, x = A * w}) ∧
    ∀ τ', Siegel2.IsAdmissibleExtension 𝔥 τ' → 0 < Siegel2.hFinMod 𝔰 τ' ∧ ∀ Y ∈ project2 𝔥 ⊓ anticommutingSubmodule τ', toR ε * Y ∈ project2 𝔰
def UnipotentLevelBoundStatement : Prop := ∀ g r, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (R : G) (N : ℕ), PairedMonodromyData ρ π 𝒯 →
  ((ρ true R).1 - 1) * ((ρ true R).1 - 1) = 0 → IsInfinitesimallySymplectic ((ρ true R).1 - 1) → castBlock (ρ true R).1 ≠ 1 →
  ∀ a ∈ 𝒯, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) N → (∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (reindexedBlockDiagonal (T false) (T true))) →
  ∀ s ∈ 𝒯, (∀ γ, intToRat ((ρ true (γ * R * γ⁻¹)).1 - 1) ∈ (beta2 (symmetricSpan r) (s true)).normalizer) → isSpecialUpTo ((N + 2) ^ c) (s true)
def paired_common_condition_proof {d e : Type} (S : Set (ParameterFiberPair (augmentedCoordinates g r) d e)) : Set (Bool → CoordinateFamily (g + r)) := (fun p j => principalSymmetricBlock j p.2.1) '' S
def MonodromyNormalizationStatement : Prop := ∀ (g r c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ (X : ℕ) (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (augmentedCoordinates g r) (Option d) e)) Γ ρ, 2 ≤ X → MvPolynomial.X none ∣ h →
  ApproximableFamily c₀ X h S Γ ρ → ∃ s y n β remaining_condition T π, ∃ (A : Set Γ) (α : Bool → SubFamily (g + r)), PeriodicBranchData (complexify2 h) S Γ ρ X s y n β remaining_condition T ∧
    PairedMonodromyData ρ π (paired_common_condition_proof S) ∧ Submonoid.closure A = ⊤ ∧ (∀ j, FixesLowVectors (α j) ∧ ∀ γ ∈ A ∪ Set.range T,
      Control (2 ^ X ^ c) (α j * ρ j γ * (α j)⁻¹).1 ∧ Control (2 ^ X ^ c) (α j * (ρ j γ)⁻¹ * (α j)⁻¹).1) ∧
    (∀ i (κ : SubFamily (g + r)) b, FixesLowVectors κ → isCuspLimit (fun u => principalSymmetricBlock false (β i u).1) b → isCuspLimit (fun u => principalSymmetricBlock true (β i u).1) (act2 κ.1 b) →
      Control (2 ^ X ^ c) (α true * κ * (α false)⁻¹).1) ∧ ∃ a ∈ paired_common_condition_proof S, SizeAtMost2 (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (X ^ c) ∧
      SpannedByBounded (beta2 ⊥ (reindexedBlockDiagonal (act2 (α false).1 (a false)) (act2 (α true).1 (a true)))).toSubmodule (2 ^ X ^ c) ∧
      ∀ P ∈ paired_common_condition_proof S, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (reindexedBlockDiagonal (a false) (a true))) (reindexedBlockDiagonal (P false) (P true))
def CountingCurveAssembly : Prop := Siegel2.uniformHeightOrSubspace.StabilizerFixesCentralizerModLevel → Siegel2.uniformHeightOrSubspace.SpanCongruenceBound → ConjugationTransportStatement → ProductCompatibilityStatement → ModPrimeOrbitDivisibilityStatement → PairedSegmentOutputStatement → UnipotentLevelBoundStatement → MonodromyNormalizationStatement → ApproximationLevelStatement

def WeightedTensor : Prop := ∀ (k : ComplexSubfield) [NumberField k], (∀ (ι : Type) (s : Finset ι) (P : ι → ValuationSubring ℂ → Prop) (t : ι → ℝ) Q,
    (∀ i ∈ s, LaurentPoly k (P i) (t i)) → (∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ∃ i ∈ s, P i O) →
      LaurentPoly k Q (∑ i ∈ s, t i)) ∧
  (∀ N : ℕ, 0 < N → LaurentPoly k (fun O => O.valuation (N : ℂ) < 1) (Real.log N)) ∧
  (∀ (x : k) (A : ℕ), x ≠ 0 → 0 < A → LaurentPoly k (fun O => ∃ π : k, O.valuation (π : ℂ) < 1 ∧
    O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A) (Height.logHeight₁ x / Module.finrank ℚ k / A)) ∧
  ∀ (k' : ComplexSubfield) [NumberField k'] P t (e : ℕ), k ≤ k' → (LaurentPoly k P t → LaurentPoly k' P t) ∧
    (Module.finrank ℚ k' ≤ e * Module.finrank ℚ k → LaurentPoly k' P t → LaurentPoly k P (e * t))
def ValuationDominationCountStatement : Prop := ∀ (k : ComplexSubfield) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ),
  x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B → 0 < M₀ →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  LaurentPoly k (fun O => O.valuation (z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) →
    O'.valuation x ≤ O'.valuation (z : ℂ) ^ M₀) ((Real.log B + D * ht y) / M₀)
def boundedRowTransition : Prop := ∀ g M, Lw g M → ∀ r (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y (O : ValuationSubring ℂ) (π : k)
  (c : UpperIndex r → LayeredIndex g M) (κ : ReducedFourVertexData r ℚ) (a : weights5 r → ℤ), specializationData4 M T k y → O.valuation (M : ℂ) = 1 → maximalThetaAtPlace M T O →
  O.valuation (π : ℂ) < 1 → π ≠ 0 → κ.IsSymm → (∀ o c', O.valuation (MixedShimura2.co M T (o, c')) ≤ O.valuation (MixedShimura2.co M T (o, c o))) →
  (∀ o, pairIndicatorQuadraticValue κ o = a o ∧ O.valuation (MixedShimura2.co M T (some o, c (some o)) / MixedShimura2.co M T (none, c none)) = O.valuation (π : ℂ) ^ a o) →
    toSubmodule2 0 0 0 κ ∈ MixedShimura2.partner T
def SmallSubSpecialStatement : Prop := ∀ g r, ∃ c : ℕ, ∀ (X : ℝ) (𝔲 : Sub r), depth4 𝔲 → ∀ T ∈ siegelBlockMatrices g r, isSpecialUpTo X T → hasSmallSubSpecial 𝔲 (⌊(X + 2) ^ c⌋₊) T
def DimensionReductionStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, ∃ c : ℕ, ∀ (X : ℝ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, 2 ≤ X →
  specializationData4 M T k y → isSpecialUpTo X T → ∃ g₀ < g, ∃ (T₀ : CoordinateFamily (g₀ + r)) (uPrime2 : Sub r) (k₀ : ComplexSubfield) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ specializationData4 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ depth4 uPrime2 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' baseTwin 𝔲 (Y : ℝ), depth4 𝔲 → σ (Special2.seq2 M) = Special2.seq2 M → F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T' →
      F.GaloisRelated (siegelBlockMatrices g₀ r) (MixedShimura2.co M) σ T₀ baseTwin → smallAdmissibleCorrespondence (𝔲 ⊔ uPrime2) Y baseTwin T₀ → smallAdmissibleCorrespondence 𝔲 ((X + Y) ^ c) T' T
def LatticeModel : Prop := ∀ g, EventuallyOnPositiveMultiples (Lw g)
def MaximalThetaPlaceAssembly : Prop := LatticeModel → WeightedTensor → boundedRowTransition → hBOne → isBoundedMeasurable2 → MixedCoordinateStatement → MumfordTateAlgebraStatement → UnipotentDecompositionStatement → ProductCompatibilityStatement → IntegerSolutionBoundStatement → NonsplitPlaceCountStatement → MaximalThetaPlaceCountStatement
def UniformLevelExistenceAssembly : Prop := LatticeModel → WeightedTensor → GaloisTransportExists → unipotentGrowth → SmallSubSpecialStatement → DimensionReductionStatement → MaximalThetaPlaceCountStatement → SpecialOrSmallPlaces → UniformLevelExistenceCondition
end MixedShimura2.Special2
