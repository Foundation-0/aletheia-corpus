/- Reading edition
Defines bounded families of auxiliary constants, a uniform genus estimate, and the
hypotheses connecting these estimates to a bound depending on a growth function.
-/

import P.SpecialPoints.L.LieLatticeBoundFrameworks
import P.SpecialPoints.G.GaloisTraceDescentConstants
import P.PureShimura.G.GaloisCompatibilityHypotheses
import P.PureShimura.D.DomainConstantAssembly
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
import P.Siegel.D.DyadicThetaDependenceHypotheses
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
import P.AdditionalResults.T.ThetaArithmeticAndTracePairingBounds
import P.Siegel.R.ReducedSiegelGeometryAndProjectionBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.UniformConstantBounds
open PureShimura2 Setup6
open PureShimura2.Top (boundedSubspaceWithPrime)
open Siegel2 (SymplecticIndex)
variable (S : Scheme2) (D : Datum2) (U₀ : RationalSubspace D.n) (g R : ℕ)

def periodWitnessBound := rowSchedule fun h : E.uniformPeriodWitnessBound S => h D
def BoundedAuxiliaryConstants : Prop := (∃ c ≤ R, periodWitnessBound S D c) ∧ (∃ c ≤ R, envelopeConst S D c) ∧ (∃ c ≤ R, envelopeAuxConst S D c) ∧ (∃ c ≤ R, globalConst c) ∧
  ∃ c ≤ R, torsionFiberConst (Fin D.n) 3 (2 * D.n ^ 2) 1 c
def reductionConstantCondition (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := rowSchedule fun h : Siegel2.TraceBoundedConjugatesInSet ∧ 0 < c => h.1 κ c h.2
structure CellAssignment : Prop where
  io : Fintype.card (SymplecticIndex g) ≤ R
  level2 : ∃ M ≤ R, 0 < M ∧ 12 ∣ M ∧ (∃ c 𝒯, Siegel2.Base g M c 𝒯) ∧ Siegel2.NormalizedThetaGaloisAtLevel g M ∧
    ∃ a ≤ R, ∃ b ≤ R, witnessRelation (fun h : Siegel2.PolynomialSpecialLevelBound ⊥ M (Siegel2.siegelProof g) => h) a b
  defectIdeal : ∃ e ≤ R, rowSchedule (fun h : Siegel2.LatticeIndexBound => h g) e
  red : ∃ c₀ c₁ c₂ C : ℝ, rowSchedule (fun h : Siegel2.AdaptedPolynomialBasis => h g) c₀ ∧ rowSchedule (fun h : Siegel2.placesFour ∧ 0 < c₀ => h.1 g c₀ h.2) c₁ ∧
    rowSchedule (fun h : Siegel2.WeightedSlTwoNormEstimate ∧ 0 < c₁ => h.1 (SymplecticIndex g) c₁ h.2) c₂ ∧ reductionConstantCondition (SymplecticIndex g × SymplecticIndex g) (min c₁ c₂ ^ 2) C ∧ C ≤ R
def UniformGenusBound : Prop := ∀ g R, ScaleAtLeast65536 R → g ≤ R → CellAssignment g (A 9 R)

def domainConstantCondition := rowSchedule fun h : Top.DomainConstantBound S ∧ boundedSubspaceWithPrime D U₀ => h.1 D U₀ h.2
def DomainConstantBound (F : ℕ → ℕ) : Prop := ∀ D U₀ R, ScaleAtLeast65536 R → Support2 S D U₀ R → BoundedAuxiliaryConstants S D R → ∃ c ≤ F R, domainConstantCondition S D U₀ c
structure SiegelAndGaloisRepresentationInputs : Prop where
  localReg : Siegel2.F.GaloisTransitivity ∧ Siegel2.coefficientNorm2 ∧ Siegel2.GramDeterminantBounds ∧ Siegel2.LocalUniformization ∧ Siegel2.SpecialLieStructure ∧ Siegel2.SubvarietyBasicProperties ∧ Siegel2.MinimalLieDomainProperties ∧ Siegel2.BlockLieProducts ∧ Siegel2.LieDomainTransportByIsomorphism ∧ Siegel2.ReducedBoundProperties ∧ Siegel2.ThetaBaseExistence ∧ Siegel2.NormalizedThetaGaloisExistence ∧ Siegel2.GaloisInverseAndCommutantTransport ∧
    Siegel2.ThetaAndLieBounds.ThetaStandardAndRational ∧ ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed ∧ ThetaMatrixArithmetic.pairedRowProduct
  xs : F.SpecialLieStructure ∧ F.MinimalLieDomainProperties ∧ GaloisTransportOfRealizations ∧ StabilizerFixesCentralizerModLevel ∧ LinearGroup.SelfCorrespondencePreservesLeafSpace ∧ LinearGroup.ValuationMatrixBounds ∧ HasPermutationExpansion.CongruenceOfGaloisCompatibility ∧ BinaryPolynomial2.LadicLieAlgebraProperties S ∧ BinaryPolynomial2.PrimeToPTorsionGeneration S
  e : EffectiveLieBound.BoundedIndexNonvanishingSubgroup ∧ GeometricPointStabilizers.SpectrumCardAlgebraic ∧ EffectiveLieBound.UnipotentCriterion ∧ (E.BoundedFrobeniusPrime → EffectiveLieBound.EffectiveBoundStatement) ∧ EffectiveLieBound.NumberFieldGaloisIndex ∧ EffectiveLieBound.LocalAlignmentMatrices ∧ GeometricPointStabilizers.LogarithmExistence ∧ EffectiveLieBound.CentralIdempotentDecomposition ∧ EffectiveLieBound.CentralizerSeparabilityBound ∧ EffectiveLieBound.CompatibleSystemsExist ∧ GeometricPointStabilizers.Ext S
def DomainConstantBoundReduction : Prop := K.boundedPrimitiveElementStatement → traceDescentBounds → UniformGenusBound → ∀ S, SiegelAndGaloisRepresentationInputs S → ∀ F, MonotoneWithAckermannLowerBound F → LocalizedEtaleBounds.BoundedValuationDuality F → DomainConstantBound S (hxPolar F)
end PureShimuraBounds2.UniformConstantBounds
