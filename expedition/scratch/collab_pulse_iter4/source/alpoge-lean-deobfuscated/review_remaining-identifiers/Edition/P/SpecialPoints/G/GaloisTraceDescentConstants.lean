/- Reading edition
Names the constants extracted from many auxiliary existence statements and packages
bounded hypotheses, then states that tower degree bounds and paired tower bounds hold
below an Ackermann level.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.PureShimura.G.GaloisKernelsAndSpectrumCounts
import P.PureShimura.A.AdditiveRelationPolynomialFamilies
import P.Siegel.R.RamificationHeightStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Setup6
open PureShimura2 EffectiveLieBound
open PureShimura2.Top (IsVariableOrZero boundedSubspaceWithPrime)
open SubdataAndModularForms (hasBoundedRepresentationData)
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def witnessRelation {X : Prop} {α β : Type} {P : α → β → Prop} (_ : X → ∃ a b, P a b) := P
def ternaryWitnessPredicate {X : Prop} {α β γ : Type} {P : α → β → γ → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : Scheme2) (D D' : Datum2) (U₀ : RationalSubspace D.n) (shiftedIndexPrime : RationalSubspace D'.n) (n f R : ℕ)

def frobeniusPrimeConst := rowSchedule fun h : E.BoundedFrobeniusPrime => h
def fieldEnlargementConst := rowSchedule fun h : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound => h
def stabilizerConst := rowSchedule fun h => GeometricPointStabilizers.SpecialPointTorsion.finite_doubleCosets_of_bound h n
def traceDescentBounds : Prop := ∀ n (ε : SquareMatrix n ℂ), rowSchedule (fun h => B.exists_poly_preserving_spectrum_lower h ε) (2 * n ^ 2)
def conductorInertiaConst := witnessRelation fun h : GeometricPointStabilizers.EffectiveConductorInertiaBound S ∧ IsVariableOrZero D => h.1 D h.2
def ProjectionAndSpanExponent := rowSchedule fun h : LinearGroup.BlockStatementFamily => h D
def auxiliaryPrimeGeneratorCondition (r₀ : ℕ) [Fact r₀.Prime] := ternaryWitnessPredicate fun h : PadicFrobeniusLift.uniformAuxiliaryPrimeGenerators S ∧ IsVariableOrZero D ∧ 2 < r₀ => h.1 D h.2.1 r₀ h.2.2
def exceptionalPrimeFieldCondition (r₀ : ℕ) [Fact r₀.Prime] := witnessRelation fun h : LatticeModel.BoundedSplitDataTransport S ∧ UniformDedekindZetaZeroFreeRegion ∧ IsVariableOrZero D ∧ Lie.IsIrreducibleRational D.L ∧ 2 < r₀ => h.1 h.2.1 D h.2.2.1 h.2.2.2.1 r₀ h.2.2.2.2
def smallSectionVectors (C : ℕ) : Prop := ∀ x ∈ D.X, ∃ γ ∈ D.level2 3, ∀ U N, D.TorsionMatrixCompatibility U (act2 γ x) → D.PrimePowerOrbitLocalSpec U N →
  ∃ v, D.IsCellProjection U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ)
def SizeAtMost2 : Prop := D.n ≤ R ∧ ∀ i j k, (D.L.c i j k).natAbs ≤ R
def absoluteConstsBounded : Prop := ScaleAtLeast65536 R ∧ (∃ c ≤ R, frobeniusPrimeConst c) ∧ ∃ c ≤ R, fieldEnlargementConst c
structure Support2 : Prop where
  selectionMatrix : boundedSubspaceWithPrime D U₀
  sz : SizeAtMost2 D R
  hFinMod : (S.C D).r 3 ≤ R ∧ flagWeightsSatisfy R ((S.C D).ζ 3)
  x_of_ground_relation_and_m : ∃ c ≤ R, ∃ n ≤ R, conductorInertiaConst S D c n
  hIgnore : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ project2 U₀ → SourceHypotheses.Condition D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, flagWeightsSatisfy R ζ ∧ auxiliaryPrimeGeneratorCondition S D r₀ c c' ζ) ∧ (hasBoundedRepresentationData D → ∃ c, ∃ c' ≤ R, exceptionalPrimeFieldCondition S D r₀ c c')
def boundedRepresentationExtras : Prop := hasBoundedRepresentationData D ∧ (∃ c ≤ R, ProjectionAndSpanExponent D c) ∧ (∃ C ≤ R, smallSectionVectors D C) ∧ ∃ c ≤ R, stabilizerConst (1 + D.n + D.n) c

def frobeniusDegreeConst := rowSchedule fun h : E.PolynomialBoundOfLogDescent => h n
def primeLevelConst (l : ℕ) [Fact l.Prime] := rowSchedule fun h : E.AdicNormalSubgroupNonvanishing => h n l
def projectionBoundConst := rowSchedule fun h : PadicLevelBounds.FieldEnlargementBound => h n
def envelopeConst := rowSchedule fun h : E.DiscriminantBoundOfDefinition S => h D
def envelopeAuxConst := rowSchedule fun h : E.unipotentGrowth S => h D
def globalConst := rowSchedule fun h : EffectiveBoundStatement => h
def torsionFiberConst (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) := rowSchedule fun h : BoundedIndexNonvanishingSubgroup => h κ l d s
def pairComparisonConst := rowSchedule fun h : BoundedSplitPrimeForPairs S ∧ IsVariableOrZero D ∧ IsVariableOrZero D' => h.1 D D' h.2.1 h.2.2
def discriminantConst := rowSchedule fun h : CentralizerSeparabilityBound => h D
def subspaceTripleConst := ternaryWitnessPredicate fun h : BoundedIdempotentDenominators S ∧ boundedSubspaceWithPrime D U₀ => h.1 D U₀ h.2
def analyticConst := rowSchedule fun h : BoundedInvariantProjector => h D
def orbitConst := rowSchedule fun h : PrimeToPTorsionGeneration => h D
def boundedRepPairConst := witnessRelation fun h : BoundedLocalDataPrimes S ∧ boundedSubspaceWithPrime D U₀ ∧ hasBoundedRepresentationData D => h.1 D U₀ h.2.1 h.2.2
def dimensionConst2 := rowSchedule fun h : WellFormed => h n
def heightConst7 := rowSchedule fun h : FixesCombinedOffsets => h D
def normalizerConst := rowSchedule fun h : heightsStatementFromUniform => h D
def valuationCompareConst := rowSchedule fun h : EffectiveLieBound.AdaptedValuationEstimates S => h D
def valuationFieldConst := rowSchedule fun h : EffectiveLieBound.FieldEnlargementBound S => h f D
def transferConst := rowSchedule fun h : uniformPrimeIndexedPeriodBound S => h D' D

def KillingProjectionExponent := rowSchedule fun h : GeometricPointStabilizers.hSizeBound8 S ∧ boundedSubspaceWithPrime D U₀ => h.1 D U₀ h.2
def pairedTowerConst := rowSchedule fun h : GeometricPointStabilizers.SubdomainIdempotentDecomposition S ∧ boundedSubspaceWithPrime D U₀ ∧ hasBoundedRepresentationData D ∧ boundedSubspaceWithPrime D' shiftedIndexPrime => h.1 f D U₀ D' shiftedIndexPrime h.2.1 h.2.2.1 h.2.2.2
def boundedConductor : Prop := ∀ D U₀ R, absoluteConstsBounded R → Support2 S D U₀ R → ∃ c ≤ A 300 R, KillingProjectionExponent S D U₀ c
def pairedTowerBoundStatement2 : Prop := ∀ D D' U₀ shiftedIndexPrime f R, absoluteConstsBounded R → Support2 S D U₀ R → boundedRepresentationExtras D R → Support2 S D' shiftedIndexPrime R → f ≤ R → ∃ c ≤ A 300 R, pairedTowerConst S D D' U₀ shiftedIndexPrime f c
def descentAssembly : Prop := F.CanonicalHeights2 → F.SpecialLieStructure → F.MinimalLieDomainProperties → F.LieDomainTransportByIsomorphism → AdaptedPolynomialBasis → QuadraticProjectionBound → LinearGroup.BlockStatementFamily → PadicFrobeniusLift.CoordinateDenominatorBound → Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound → traceDescentBounds →
  ∀ S, GeometricPointStabilizers.Ext S → GeometricPointStabilizers.LAdicLieSpanContains S → GeometricPointStabilizers.TorusDecompositionFacts → boundedConductor S ∧ pairedTowerBoundStatement2 S
end PureShimuraBounds2.Setup6
