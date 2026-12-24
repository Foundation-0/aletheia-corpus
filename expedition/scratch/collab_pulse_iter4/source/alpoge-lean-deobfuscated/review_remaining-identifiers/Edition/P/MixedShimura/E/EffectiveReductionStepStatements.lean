/- Reading edition
States the effective intermediate propositions of the reduction, including integer linear
system solutions, quasi-quadratic norm estimates, theta quotient and field degree bounds,
symplectic normalizations, Galois transports, and descent to smaller genus.
-/

import P.SpecialSubvarieties.T.TowerAndPolynomialGrowthCalculus
import P.MixedShimura.E.EffectiveSymplecticProductReduction
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Siegel2
def TaggedIndex (g M : ℕ) : Prop := ∃ c 𝒯, MixedShimura2.Good g M c 𝒯
def UniformSiegelReductionBound : Prop := ∀ g R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℝ, c⁻¹ ≤ GrowthBounds.E 1 R₀ ∧ 0 < c ∧
  ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ)
end MixedShimura2.PointedDifferentialAlgebra
section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def PointedDifferentialAlgebra.EffectiveIntegerLinearSolutions : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
end MixedShimura2
end
section
namespace MixedShimura2.Special2
open Matrix Complex NumberField
open ThetaMatrixArithmetic (hIdem4 logDeriv2 normSq2 augmentedCoords survives twistedTranslate thetaChar IsHolomorphicAtIdentity riemannQuarticRelation cellsFromWires rationalInvariantSubspaces Dual)
def QuasiQuadraticNormEstimates : Prop := ∃ e : ℕ, e ≤ 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), BoxRow j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
end MixedShimura2.Special2
end
section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio valClosure beta2 depth4 UniformFrobeniusCondition GaloisTransportOfNormalizer GlobalSections2 HasPairedFlagTransfer hNPos4 BoundedSeminormKernelGenerators)
open Siegel2.ThetaAndLieBounds (Support2 HasIntegralHeightBound IsOptimalLieSubalgebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def ThetaQuotientPowerBounds : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ e : ℕ, e ≤ GrowthBounds.E 1 R₀ ∧
  ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ siegelBlockMatrices g r, ∀ c₀, thetaConstantAtLevel M (tau2 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : SymplecticIndex g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![thetaFourierTerm T (ThetaMatrixArithmetic.survives N x) m / thetaConstantAtLevel M (tau2 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * coordinateRatio (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def ThetaTorsionFieldDegreeBound : Prop := ∀ g r M, 0 < M → ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, IsTrivialOn k σ → ∃ u, GaloisThetaTransport2 σ T T u) → ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, thetaFourierTerm T (ThetaMatrixArithmetic.survives N x) m / thetaConstantAtLevel M (tau2 T) c₀ ∈ k'
def TraceExponentialHeightBound : Prop := ∀ g, ∀ M, PointedDifferentialAlgebra.TaggedIndex g M → ∀ r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (T : CoordinateFamily (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, HasBoundedArithmeticData M T k X →
  0 < q → q ≤ Y → SpannedByBounded U Y → (∀ w ∈ U, hcLe2 (tau2 T) * realMatrix w ∈ baseChangeSubmodule ℝ U) → lowerUnit T + realMatrix (hqFixed q v₀) ∈ baseChangeSubmodule ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : ReducedFourVertexData r ℤ, IsSymmetricTraceAnnihilator χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * shiftedCentralBlock T (hqFixed q v₀)).trace)
  ∃ k' : ComplexSubfield, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    projectiveHeight ![1, β] ≤ (Y + 2) ^ c * (projectiveHeight (coordinateRatio (co M T)) + 1)
end MixedShimura2.MixedArithmeticBounds
end
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio depth4 smallAdmissibleCorrespondence isSpecialUpTo DimensionReductionStatement GlobalSections2 symmetricSpan)
open MixedShimura2.MixedArithmeticBounds (firstRadius rowSchedule Ext HeightAxioms ThetaSymmetry NormalizedEvaluationBound EvaluationFieldDegreeBound TraceExponentialBounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}
def BoundedSymplecticIdempotentNormalForm : Prop := ∀ g, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (X : ℕ) (ε : MatrixFamily g ℚ), Condition X ε → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε →
  ∃ k ≤ g, ∃ α ∈ symplecticGroup (Fin g) ℚ, Condition ((X + 2) ^ c) α ∧
    α * ε = diagonal (fun i : SymplecticIndex g => if k ≤ ((Sum.elim id id i : Fin g) : ℕ) then 1 else 0) * α
def BoundedLowFixingReduction : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
  ∀ (α : MatrixFamily (g + r) ℚ) D, IsLowFixingSymplectic α → Lower2 D α → ∃ γ, FixesLowVectors γ ∧ Condition ((D + 2) ^ c) (intToRat γ.1 * α)
def CorrespondenceTransportUnderAction : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 7 R₀ ∧
  ∀ (α α' : MatrixFamily (g + r) ℚ) (D : ℕ) (𝔲 : Sub r) (Y : ℝ) T T', IsLowFixingSymplectic α → IsLowFixingSymplectic α' → Lower2 D α →
  Lower2 D α' → depth4 𝔲 → smallAdmissibleCorrespondence 𝔲 Y T T' → smallAdmissibleCorrespondence 𝔲 ((D + Y + 2) ^ c) (rationalSymplecticAction α T) (rationalSymplecticAction α' T')
def SymmetricOrthogonalProjectorBounds : Prop := ∀ r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
  ∀ (L : Sub r) (Y : ℕ), depth4 L → SpannedByBounded L Y → ∃ (D : ℕ) (χ : Fin r → Fin r → ReducedFourVertexData r ℤ), 0 < D ∧
  D ≤ (Y + 2) ^ c ∧ (∀ i j, (χ i j).IsSymm ∧ χ i j = χ j i ∧ (∀ a b, |χ i j a b| ≤ (Y + 2) ^ c) ∧
    ∀ S ∈ L, ((χ i j).map (Int.cast : ℤ → ℚ) * S).trace = 0) ∧ ∀ (K : Type) [Field K] [CharZero K] (s : ReducedFourVertexData r K), s.IsSymm →
      (D : K) • s - (of fun i j => ((χ i j).map (Int.cast : ℤ → K) * s).trace) ∈ baseChangeSubmodule K L
def InvariantSubspaceProjectorDescription : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ τ ∈ siegelProof g, ∀ (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (Y : ℕ), SpannedByBounded B Y →
  (∀ w ∈ B, hcLe2 τ * realMatrix w ∈ baseChangeSubmodule ℝ B) → ∃ D P, D ≤ (Y + 2) ^ c ∧ IsCompatibleScaledProjector τ D P ∧ ∀ w, w ∈ B ↔ IsTrivialOn D P w
def ProjectorAdmissibleLieConstruction : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 11 R₀ ∧
  ∀ τ ∈ siegelProof g, ∀ D (P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ), IsCompatibleScaledProjector τ D P →
  ∃ (γ : SubFamily g) (𝔨 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)), Siegel2.IsAdmissibleExtension 𝔨 (act2 γ.1 τ) ∧ (∀ a ∈ 𝔨, ∀ w ∈ B, a * w ∈ B) ∧
    SpannedByBounded 𝔨.toSubmodule ((D + 2) ^ c) ∧ SpannedByBounded B ((D + 2) ^ c) ∧ ∀ w : MixedShimura2.IsPowerProductForm g r ℚ, intToRat γ.1 * w ∈ B ↔ IsTrivialOn D P w
def GaloisSplitDataTransport : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 12 R₀ ∧
  ∀ σ (T T' : CoordinateFamily (g + r)) u (Y : ℕ) 𝔨 B L, GaloisThetaTransport2 σ T T' u → isBoundedSplitData Y 𝔨 B L →
  MixedShimura2.IsAdmissibleExtension (mk true 𝔨 B L) T → ∃ β D level14 B', IsLowFixingSymplectic β ∧ Lower2 D β ∧ D ≤ (Y + 2) ^ c ∧ isBoundedSplitData ((Y + 2) ^ c) level14 B' L ∧
    MixedShimura2.IsAdmissibleExtension (mk true level14 B' L) (rationalSymplecticAction β T')
def PolynomialProductDecompositionBound : Prop := ∀ g r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ X : ℝ, ∀ T ∈ siegelBlockMatrices g r, isSpecialUpTo X T → ∃ (g₀ g₁ Y : ℕ) (h : g = g₀ + g₁), 0 < g₁ ∧
  (Y : ℝ) ≤ (X + 2) ^ c ∧ hasBoundedProductDecomposition Y (h ▸ T : CoordinateFamily ((g₀ + g₁) + r))
def GaloisTransportExistence2 : Prop := ∀ g, ∀ M, PointedDifferentialAlgebra.TaggedIndex g M → ∀ r (T : CoordinateFamily (g + r)) k σ, isDefinedAtLevel M T k → MixedArithmeticBounds.IsTrivialOn k σ → ∃ u, GaloisThetaTransport2 σ T T u
def SymplecticActionHeightBound : Prop := ∀ g, ∀ M, PointedDifferentialAlgebra.TaggedIndex g M → ∀ r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (T : CoordinateFamily (g + r)) k α D, isDefinedAtLevel M T k → IsLowFixingSymplectic α → Lower2 D α → ∃ k', k ≤ k' ∧
  Module.finrank ℚ k' ≤ Module.finrank ℚ k * (D + 2) ^ c ∧ isDefinedAtLevel M (rationalSymplecticAction α T) k' ∧
    projectiveHeight (co M (rationalSymplecticAction α T)) ≤ (D + 2) ^ c * (projectiveHeight (co M T) + 1)
def CornerReductionHeightBound : Prop := ∀ g₁, ∀ M, PointedDifferentialAlgebra.TaggedIndex g₁ M → ∀ g₀ r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g₀ ≤ R₀ → g₁ ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
  ∀ T₀ ∈ siegelBlockMatrices g₀ r, ∀ T₁ ∈ siegelBlockMatrices g₁ r, ∀ k (Y : ℕ) 𝔨 B L,
  isDefinedAtLevel M (diagonalPullProduct T₀ T₁) k → isBoundedSplitData Y 𝔨 B L → Siegel2.IsAdmissibleExtension 𝔨 (tau2 T₁) → lowerUnit T₁ ∈ baseChangeSubmodule ℝ B → ∃ (S : CoordinateFamily r) (k' : ComplexSubfield), S.IsSymm ∧
    hSignSq T₁ - S ∈ baseChangeSubmodule ℂ L ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ isDefinedAtLevel M (T₀ + idempotent_combination_mul g₀ S) k' ∧
    projectiveHeight (co M (T₀ + idempotent_combination_mul g₀ S)) ≤ (Y + 2) ^ c * (projectiveHeight (co M (diagonalPullProduct T₀ T₁)) + 1)
end MixedShimura2.PointedDifferentialAlgebra
end
section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSmallRationalPoint IsSpanQuotient upper_companion bracket2 StructuralData IsShortProduct IsValuationCompatible isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}
def GenusDescentStep : Prop := ∀ g, ∀ M, (∀ a ≤ g, PointedDifferentialAlgebra.TaggedIndex a M) → ∀ r, ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → g ≤ R₀ → r ≤ R₀ → M ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 14 R₀ ∧
  ∀ (X : ℝ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, 2 ≤ X →
  specializationData4 M T k y → isSpecialUpTo X T → ∃ g₀ < g, ∃ (T₀ : CoordinateFamily (g₀ + r)) (uPrime2 : Sub r) (k₀ : ComplexSubfield) (_ : NumberField k₀) (y₀ : _ → k₀), k ≤ k₀ ∧
    (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c * Module.finrank ℚ k ∧ specializationData4 M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c * (ht y + 1) ∧ depth4 uPrime2 ∧
    ∀ (σ : ℂ ≃+* ℂ) T' baseTwin 𝔲 (Y : ℝ), depth4 𝔲 → σ (Special2.seq2 M) = Special2.seq2 M → F.GaloisRelated (siegelBlockMatrices g r) (MixedShimura2.co M) σ T T' →
      F.GaloisRelated (siegelBlockMatrices g₀ r) (MixedShimura2.co M) σ T₀ baseTwin → smallAdmissibleCorrespondence (𝔲 ⊔ uPrime2) Y baseTwin T₀ → smallAdmissibleCorrespondence 𝔲 ((X + Y) ^ c) T' T
end MixedShimura2.Special2
end
