/- Reading edition
Defines arithmetic bounds for mixed coordinates, rational translations, trace exponentials
and Lie normalizers, and specifies implications combining these bounds under external
hypotheses.
-/

import P.MixedShimura.T.ThetaArithmeticStatementInterfaces
import P.MixedShimura.S.SpecialLocusAndLocalCaseData
import P.Siegel.P.PreliminaryHeightFrameAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure beta2 depth4 UniformFrobeniusCondition GaloisTransportOfNormalizer GlobalSections2 HasPairedFlagTransfer hNPos4 BoundedSeminormKernelGenerators)
open Siegel2.ThetaAndLieBounds (Support2 HasIntegralHeightBound IsOptimalLieSubalgebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def HasBoundedArithmeticData (M : ℕ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) (X : ℝ) : Prop := T ∈ siegelBlockMatrices g r ∧ FiniteDimensional ℚ k ∧ Special2.seq2 M ∈ k ∧
  firstRadius k (co M T) ∧ Module.finrank ℚ k ≤ X ∧ projectiveHeight (coordinateRatio (co M T)) ≤ X
def thetaFourierTerm (T : CoordinateFamily (g + r)) (x : SymplecticIndex g → ℝ) (m : Fin r → ℤ) : ℂ :=
  lowerTail (tau2 T) x (lowerUnit T *ᵥ ThetaMatrixArithmetic.augmentedCoords m) * ex (((fun j => (m j : ℂ)) ⬝ᵥ hSignSq T *ᵥ fun j => (m j : ℂ)) / 2)
def hqFixed {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def shiftedCentralBlock (T : CoordinateFamily (g + r)) (v₀ : MixedShimura2.IsPowerProductForm g r ℚ) : CoordinateFamily r := hSignSq T + local_rules ((2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix v₀) (lowerUnit T))
def IsSymmetricTraceAnnihilator (χ : ReducedFourVertexData r ℤ) (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) : Prop :=
  χ.IsSymm ∧ ∀ w ∈ U, ∀ w' ∈ U, (χ.map Int.cast * scaledBoxBudget w w').trace = 0
def IsVectorRelationSpace (τ : CoordinateFamily g) (v : MixedShimura2.IsPowerProductForm g r ℝ) (v₀ : MixedShimura2.IsPowerProductForm g r ℚ) (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) : Prop :=
  (∀ a ∈ Siegel2.partner τ, ∀ w ∈ U, a * w ∈ U) ∧ v + realMatrix v₀ ∈ baseChangeSubmodule ℝ U ∧ ∀ φ : Fin r → MatrixFamily g ℚ, (∀ j, φ j ∈ ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ)) →
    (∃ b : SymplecticIndex g → ℚ, ∑ j, toR (φ j) *ᵥ vᵀ j = fun i => (b i : ℝ)) → ∀ w ∈ U, ∑ j, φ j *ᵥ wᵀ j = 0
def IsCentralRelationSpace (s : CoordinateFamily r) (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (s₀ : ReducedFourVertexData r ℚ) (L : Sub r) : Prop := s₀.IsSymm ∧ depth4 L ∧
  (∀ w ∈ U, ∀ w' ∈ U, scaledBoxBudget w w' ∈ L) ∧ s + local_rules (realMatrix s₀) ∈ baseChangeSubmodule ℂ L ∧ ∀ χ, IsSymmetricTraceAnnihilator χ U →
    (∃ b : ℚ, (χ.map (Int.cast : ℤ → ℂ) * s).trace = (b : ℂ)) → ∀ S ∈ L, (χ.map Int.cast * S).trace = 0

def BasePeriodBounds : Prop := ∀ g (c : ℝ), 0 < c → EventuallyOnPositiveMultiples fun M => ∃ e : ℕ, ∀ (τ : CoordinateFamily g) k η, IsReduced3 c τ → Support2 M k τ → HasIntegralHeightBound M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |hcLe2 τ i j| ≤ P) ∧ imaginaryTrace τ ≤ P ∧ ThetaMatrixArithmetic.Small2 (ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ)) P ∧ ∃ 𝔩, IsOptimalLieSubalgebra 𝔩 τ ∧ ThetaMatrixArithmetic.Small2 (ThetaAndLieBounds.intStep 𝔩) P
def QuadraticFieldExtensionBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ C : ℕ, ∀ (τ : CoordinateFamily g) k, Support2 M k τ → ∃ k₁ : ComplexSubfield, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : MixedShimura2.IsPowerProductForm g r ℝ) k', k₁ ≤ k' →
    (∀ j, firstRadius k' (valClosure (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) M (vᵀ j))) → GaloisTransportAlongLattice (-J (Fin g) ℤ) (ThetaAndLieBounds.realOrder τ) k' v
def NormalizedEvaluationBound : Prop := ∀ g, ∃ e : ℕ, ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r, ∀ c₀, thetaConstantAtLevel M (tau2 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : SymplecticIndex g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![thetaFourierTerm T (ThetaMatrixArithmetic.survives N x) m / thetaConstantAtLevel M (tau2 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * coordinateRatio (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def CoordinateGaloisCompatibility : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, 0 < r → ∀ T ∈ siegelBlockMatrices g r, ∀ (k : ComplexSubfield) σ, Special2.seq2 M ∈ k → firstRadius k (co M T) → IsTrivialOn k σ →
  ∃ u, GaloisThetaTransport2 σ T T u
def EvaluationFieldDegreeBound : Prop := ∀ g r M, 0 < M → ∃ c : ℕ, ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, IsTrivialOn k σ → ∃ u, GaloisThetaTransport2 σ T T u) → ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, thetaFourierTerm T (ThetaMatrixArithmetic.survives N x) m / thetaConstantAtLevel M (tau2 T) c₀ ∈ k'
def TraceExponentialBounds : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, ∃ c : ℕ, ∀ (T : CoordinateFamily (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, HasBoundedArithmeticData M T k X →
  0 < q → q ≤ Y → SpannedByBounded U Y → (∀ w ∈ U, hcLe2 (tau2 T) * realMatrix w ∈ baseChangeSubmodule ℝ U) → lowerUnit T + realMatrix (hqFixed q v₀) ∈ baseChangeSubmodule ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : ReducedFourVertexData r ℤ, IsSymmetricTraceAnnihilator χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * shiftedCentralBlock T (hqFixed q v₀)).trace)
  ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    projectiveHeight ![1, β] ≤ (Y + 2) ^ c * (projectiveHeight (coordinateRatio (co M T)) + 1)
def PointMorphisms : Prop := ∀ g r m, ∃ c : ℕ, ∀ τ ∈ siegelProof g, ∀ (v : MixedShimura2.IsPowerProductForm g r ℝ) (ψ : Fin m → MatrixFamily g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ intToRat (ψ l) ∈ ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ) ⊆ Submodule.span ℚ (Set.range fun l => intToRat (ψ l)) →
  IsTranslationBound (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (intToRat (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ SpannedByBounded U ((X + 2) ^ c) ∧
    IsVectorRelationSpace τ v (hqFixed q v₀) U
def hTwoLeC : Prop := ∀ g r, ∃ c : ℕ, ∀ (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (X : ℕ), SpannedByBounded U X → ∃ χ : Fin (r * r) → ReducedFourVertexData r ℤ,
  (∀ l, IsSymmetricTraceAnnihilator (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : CoordinateFamily r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    IsTranslationBound (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : ReducedFourVertexData r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ SpannedByBounded L ((Y + 2) ^ c) ∧ IsCentralRelationSpace s U (hqFixed q s₀) L
def RelationSpaceConjugacy : Prop := ∀ g r, ∀ T ∈ siegelBlockMatrices g r, ∀ v₀ U s₀ L, IsVectorRelationSpace (tau2 T) (lowerUnit T) v₀ U → IsCentralRelationSpace (shiftedCentralBlock T v₀) U s₀ L →
  HasBoundedDuplicationModel (jacobiBlockMatrix 1 v₀ s₀) (MixedShimura2.partner T) (mk true (Siegel2.partner (tau2 T)) U L)
def SplitNormalizerDescription : Prop := ∀ g r (τ : CoordinateFamily g) 𝔩 (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) L, IsOptimalLieSubalgebra 𝔩 τ → IsSplitGadget (Siegel2.partner τ) U L → ∀ A,
  A ∈ (mk true (Siegel2.partner τ) U L).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | IsParabolicInfinitesimal A} ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L,
    A = toSubmodule2 c a v S ∧ IsInfinitesimallySymplectic a ∧ (∃ b ∈ 𝔩, a - b ∈ ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 τ)) ∧ ∀ w ∈ U, a * w ∈ U
def ConjugatedNormalizerSizeBound : Prop := ∀ g r, ∃ c : ℕ, ∀ (𝔩 𝔢 : Submodule ℚ (MatrixFamily g ℚ)) (U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (s₀ : ReducedFourVertexData r ℤ) (𝔥 : Lie (g + r)), SpannedByBounded 𝔩 X → SpannedByBounded 𝔢 X → SpannedByBounded U X → SpannedByBounded L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, jacobiBlockMatrix 1 (hqFixed q v₀) (hqFixed q' s₀) * A *
    (jacobiBlockMatrix 1 (hqFixed q v₀) (hqFixed q' s₀))⁻¹ = toSubmodule2 c a v S ∧ IsInfinitesimallySymplectic a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  SpannedByBounded 𝔥.toSubmodule ((X + 2) ^ c)
def periodMatrix3 : Prop := ∀ g (c : ℝ), 0 < c → EventuallyOnPositiveMultiples fun M => ∀ r, ∃ e : ℕ, ∀ (T : CoordinateFamily (g + r)) k (X : ℕ), IsReducedMixedPoint c T → HasBoundedArithmeticData M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (U : _), IsOptimalLieSubalgebra 𝔩 (tau2 T) ∧ ThetaMatrixArithmetic.Small2 (ThetaAndLieBounds.intStep 𝔩) ((X + 2) ^ e) ∧
    ThetaMatrixArithmetic.Small2 (ThetaMatrixArithmetic.IntLatticeEnd (-hcLe2 (tau2 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    SpannedByBounded U ((X + 2) ^ e) ∧ IsVectorRelationSpace (tau2 T) (lowerUnit T) (hqFixed q v₀) U

structure Ext : Prop where
  fr : ThetaAndLieBounds.Frame
  hCombined3 : ThetaMatrixArithmetic.IntegralScalingHeightBound
  thetaArith : ThetaMatrixArithmetic.AnalyticRigidity
  zero_add_shift_eq_mixed_add_zero : LieBlockAlgebraStatement ∧ JacobiGroupLiftStatement ∧ MixedCoordinateStatement ∧ ComplexStructureEquivariance ∧ MumfordTateAlgebraStatement ∧ ConjugationTransportStatement ∧ UnipotentDecompositionStatement
  exists_uniform_linear_system_bound : IntegerSolutionBoundStatement
  b : RelativeScaledBasisBound ∧ hBOne ∧ DuplicationModelHeightLowerBound ∧ unipotentGrowth ∧ isBoundedMeasurable2 ∧ GaloisTransportExists
  is_galois_of_algebraic_alg_closed : GaloisTransportExistence ∧ GaloisTransportGroupoid ∧ TransportPreservesDimension
def BasePeriodBoundsFromExt : Prop := Ext → BasePeriodBounds
def QuadraticExtensionFromExt : Prop := Ext → QuadraticFieldExtensionBound
def EvaluationBoundFromTransfer : Prop := Ext → HasPairedFlagTransfer → thetaCoordAt → NormalizedEvaluationBound
def GaloisCompatibilityFromExt : Prop := Ext → CoordinateGaloisCompatibility
def EvaluationFieldBoundFromExt : Prop := Ext → EvaluationFieldDegreeBound
def TraceBoundsFromEvaluationData : Prop := Ext → GlobalSections2 → HeightAxioms → ThetaSymmetry → IsogenyExistenceStatement → NormalizedEvaluationBound → CoordinateGaloisCompatibility → EvaluationFieldDegreeBound → TraceExponentialBounds
def VectorBoundsFromBaseData : Prop := Ext → GlobalSections2 → HeightAxioms → hNPos4 → ThetaSymmetry → BoundedBasisChangeSpanning → MixedArithmeticStatement → HeightTransfer4 → BoundedWeightEigenbasis → BasePeriodBounds → QuadraticFieldExtensionBound → PointMorphisms → periodMatrix3
def MixedBoundsFromNormalizerData : Prop := Ext → GlobalSections2 → HeightAxioms → TranslationBoundForExponentials → TraceExponentialBounds → hTwoLeC → RelationSpaceConjugacy → SplitNormalizerDescription → ConjugatedNormalizerSizeBound → periodMatrix3 → UniformFrobeniusCondition
def NormalizerConsequenceFromExt : Prop := Ext → SplitNormalizerDescription → GaloisTransportOfNormalizer

end MixedShimura2.MixedArithmeticBounds
