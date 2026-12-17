/- Reading edition
Defines quantitative stabilizer and theta coordinate hypotheses, explicit Ackermann bounds
for their implications and a reconstruction criterion using finitely many period
homomorphisms.
-/

import P.SpecialPoints.Q.QuantitativeDoubleCosetConditions
import P.SpecialPoints.A.AckermannBoundMonotonicity
import P.SpecialPoints.P.PowerBoundsForNaturalPolynomials
import P.PureShimura.M.ModularJetAlgebraStatementFramework
import P.PureShimura.P.PolynomialHeightBoundsForSubspaces
import P.SpecialPoints.T.TorsionValueReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveStabilizerBounds
open PureShimura2 Setup6 EffectiveBounds3 Matrix
open PureShimura2.Top (boundedSubspaceWithPrime)
open SubdataAndModularForms (hasBoundedRepresentationData)
abbrev existsBounded (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c
variable (S : Scheme2) (D D' : Datum2) (U₀ : RationalSubspace D.n) (shiftedIndexPrime : RationalSubspace D'.n) (n s a R : ℕ)

def factorialStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.HomogeneousEliminationBound => h n
def linearStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.PerturbedGridNonvanishing => h n
def shiftedStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.DuplicationModelHeightLowerBound => h n
def dimensionShiftWitness := rowSchedule fun h : GeometricPointStabilizers.DenominatorHeightBound => h n
def parametricStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.FixedPointDegreeSumBound => h n s
def auxiliaryDimensionWitness := rowSchedule fun _ : True => LinearGroup.HeightBoundedSubspaces.nsmul_eq_zero_of_mem_kernel n
def pointStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.uniformPointStabilizerBound => h D
def reductionStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.reductionStabilizerBound => h D
def projectionStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.projectionStabilizerBound => h D
def schemeStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.schemeStabilizerBound S => h D
def schemeJointInputWitness := rowSchedule fun h : GeometricPointStabilizers.SeparatingFormsExist2 S => h D
def coordinateStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.coordinateStabilizerBound ∧ hasBoundedRepresentationData D => h.1 D h.2
def restrictedStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.uniformRestrictedStabilizerBound ∧ hasBoundedRepresentationData D => h.1 D h.2
def thetaStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.ThetaHeightUnderHeckeBound S ∧ hasBoundedRepresentationData D => h.1 D h.2
def jointConsequenceWitness := rowSchedule fun h : GeometricPointStabilizers.DoubleCoverWithSmallBoundary S ∧ hasBoundedRepresentationData D => h.1 D h.2
def combinedStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.combinedStabilizerBound S ∧ hasBoundedRepresentationData D => h.1 D h.2
def firstJointWitness := rowSchedule fun h : GeometricPointStabilizers.LinearDescentOfTrivialTorsionFiber S ∧ hasBoundedRepresentationData D => h.1 D h.2
def algebraProjectionWitness := rowSchedule fun h : PadicLevelBounds.BoundedDenominatorStatement ∧ W.isIrreducibleDatum D => h.1 D h.2
def indexedProjectionWitness := rowSchedule fun h : PadicLevelBounds.reductionExistsStatement ∧ W.isIrreducibleDatum D => h.1 D h.2 n
def simpleDomainStabilizerWitness := witnessRelation fun h : GeometricPointStabilizers.simpleDomainStabilizerBound ∧ W.isIrreducibleDatum D => h.1 D h.2
def numericalBoundsWitness := rowSchedule fun h : SubdataAndModularForms.NumericalBounds => h n
def localChartWitness := rowSchedule fun h : SubdataAndModularForms.RankStatement => h n
def auxiliaryChartWitness := rowSchedule fun h : SubdataAndModularForms.uniformAuxiliaryChartBounds => h n
def dimensionWitness := rowSchedule fun h : W.uniformDimensionWitnessBound => h n
def analyticDimensionWitness := rowSchedule fun h : Auxiliary56.analyticDimensionBound S => h n
def periodicCoordinateWitness := rowSchedule fun h : Auxiliary56.consequencesOfThetaComparison S ∧ hasBoundedRepresentationData D ∧ AlgebraicIdempotentExists.HasBoundedAnnihilatingPolynomial (S.C D) => h.1 D h.2.1 h.2.2 n
def indexedSchemeStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.indexedSchemeStabilizerBound S ∧ hasBoundedRepresentationData D => h.1 D h.2 n
def pairedDomainWitness (j : ℕ) := rowSchedule fun h : rowSchedule (fun h : GeometricPointStabilizers.uniformLevelBound ∧ hasBoundedRepresentationData D => h.1 D D' h.2) n => h j
def pairedSubspaceWitness := rowSchedule fun h : GeometricPointStabilizers.geomProduct S ∧ boundedSubspaceWithPrime D U₀ ∧ hasBoundedRepresentationData D ∧ boundedSubspaceWithPrime D' shiftedIndexPrime => h.1 D U₀ D' shiftedIndexPrime h.2.1 h.2.2.1 h.2.2.2
def homomorphismWitness (α : GeometricPointStabilizers.SymplecticGrowth D D') := rowSchedule fun h : E.FieldOfDefinitionTransfer S ∧ D.Hom D' α => h.1 D D' α h.2
def periodWitness2 := rowSchedule fun h : E.uniformPeriodWitnessBound S => h D
def auxiliaryCoordinateWitness := extractTriplePredicate fun h : SubdataAndModularForms.ModelProjectiveEmbeddingBounds S ∧ hasBoundedRepresentationData D => h.1 D h.2 n
def strongCoordinateWitness := extractTriplePredicate fun h : ModelValuationsAndHeights.ModelProjectiveEmbeddingBounds S ∧ hasBoundedRepresentationData D => h.1 D h.2 n

structure hzPrimeBound : Prop where
  hundred_le_lam : ScaleAtLeast65536 R
  sz : Setup6.SizeAtMost2 D R
  red : boundedReductionFamily D R
  scaleChain : existsBounded R (ProjectionAndSpanExponent D)
  main3 : existsBounded R (reductionStabilizerWitness D)
  uniform_point_stabilizer_bound : existsBounded R (pointStabilizerWitness D)
def levelThreeThetaData : Prop := (S.C D).r 3 ≤ R ∧ ∃ k ≤ R, HasLocalProductExpansion.LaurentPoly D 3 ((S.C D).θ 3) k
def boundedCoordinateWitness : Prop := ∃ c ≤ R, ∃ r z, auxiliaryCoordinateWitness S D n c r z
abbrev proj2 : ℕ := (killingMatrix2 D.L ℤ).det.natAbs
def uniformAuxiliaryCoordinateData : Prop := ∃ c ≤ R, ∃ r z, strongCoordinateWitness S D n c r z ∧ ∀ Q : ℕ, ∃ Ξ, W.HolomorphicGrowth D 3 Q Ξ ∧ ∀ y ∈ Ξ,
  W.SubFamily D ((proj2 D + Q + 5) ^ c) y ∧ W.HasBoundedRepresentative ((proj2 D + Q + 5) ^ c : ℕ) (z D 3 y)
def scaledThetaComparison {r : ℕ} (z : Vec2 D.n ℝ → Fin r → ℂ) : Prop := ∀ w, W.CoordinateRankEmbedding D 3 w z a →
  ∃ ρ d : ℂ, ∃ k ≤ R, ρ ≠ 0 ∧ d ≠ 0 ∧ W.IsBoundedAlgebraic R d ∧ 0 < k ∧ W.ExplicitAbc D.X R d k w (fun x => ρ • z x) ((S.C D).θ 3)
def boundedThetaComparisonData : Prop := ∃ c ≤ R, ∃ r z, strongCoordinateWitness S D n c r z ∧ scaledThetaComparison S D ((proj2 D + 5) ^ c) R (z D 3)
def thetaTransportBound (c : ℕ) : Prop := ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
  W.IsBoundedAlgebraic ((Real.log N + 2) ^ c) d ∧ ∀ α, W.AdmissibleExtension D D α N (proj2 D + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.IsHolomorphicAtIdentity j ∧
    W.ExplicitAbc D.X ((Real.log N + 2) ^ c) d w w' (fun y i => j y * (S.C D).θ 3 (W.reindexRat α y) i ^ e) ((S.C D).θ 3)

def explicitStabilizerConstants : Prop := ∀ e, factorialStabilizerWitness e (e.factorial + 3 * e + 4) ∧ linearStabilizerWitness e (2 * e + 3) ∧ shiftedStabilizerWitness e (e + 4) ∧ dimensionShiftWitness e (e + 2) ∧
  ∀ s, parametricStabilizerWitness e s (e * e * s + e + (e.factorial + 2 * e + (1 + e ^ 2 + 3 * e ^ 2)))
def AuxiliaryDimensionWitnessBound : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → existsBounded (A 20 R) (auxiliaryDimensionWitness n)
def uniformPointStabilizerBound : Prop := ∀ D R, ScaleAtLeast65536 R → Setup6.SizeAtMost2 D R → existsBounded R (stabilizerConst (1 + D.n + D.n)) → existsBounded (A 30 R) (pointStabilizerWitness D)
def reductionStabilizerBound : Prop := AuxiliaryDimensionWitnessBound → ∀ D R, ScaleAtLeast65536 R → Setup6.SizeAtMost2 D R → boundedIntegralVector D R → existsBounded (A 60 R) (reductionStabilizerWitness D)
def projectionStabilizerBound : Prop := adjointPolynomialDegreeBound → ∀ D R, hzPrimeBound D R → existsBounded R (stabilizerConst (1 + D.n + D.n)) → existsBounded (A 40 R) (projectionStabilizerWitness D)
def coordinateStabilizerBound : Prop := explicitStabilizerConstants → ∀ D R, hasBoundedRepresentationData D → hzPrimeBound D R → boundedCoordinateWitness S D D.n R → existsBounded (A 40 R) (coordinateStabilizerWitness D)
def DoubleCoverWithSmallBoundary : Prop := explicitStabilizerConstants → ∀ D R, ScaleAtLeast65536 R → D.n ≤ R → levelThreeThetaData S D R → existsBounded R (schemeJointInputWitness S D) → existsBounded R (thetaStabilizerWitness S D) → existsBounded (A 60 R) (jointConsequenceWitness S D)
def schemeStabilizerBound : Prop := ∀ D R, hzPrimeBound D R → existsBounded (A 40 R) (schemeStabilizerWitness S D)
def combinedStabilizerBound : Prop := explicitStabilizerConstants → ∀ D R, hzPrimeBound D R → levelThreeThetaData S D R → existsBounded R (coordinateStabilizerWitness D) → existsBounded R (jointConsequenceWitness S D) → existsBounded R (schemeStabilizerWitness S D) → existsBounded (A 40 R) (combinedStabilizerWitness S D)
def FirstJointWitnessFromStabilizerAndSupport : Prop := AuxiliaryDimensionWitnessBound → ∀ D R, hzPrimeBound D R → existsBounded R (combinedStabilizerWitness S D) →
  (∃ y k, (S.C D).Support2 k y ∧ (S.C D).HasIntegralHeightBound k y R ∧ Module.finrank ℚ k ≤ R) → existsBounded (A 60 R) (firstJointWitness S D)
def simpleDomainStabilizerBound : Prop := factorialSpanModulusBound → ∀ D R R', W.isIrreducibleDatum D → ScaleAtLeast65536 R → D.n ≤ R → R ≤ R' → existsBounded R' (projectionStabilizerWitness D) → existsBounded R' (algebraProjectionWitness D) →
  (∀ f ≤ A 9 R, existsBounded R' (projectionBoundConst f) ∧ existsBounded R' (indexedProjectionWitness D f)) → ∃ n ≤ R', existsBounded (A 20 R') (simpleDomainStabilizerWitness D n)
def uniformRestrictedStabilizerBound : Prop := ∀ D n R, hasBoundedRepresentationData D → ScaleAtLeast65536 R → Setup6.SizeAtMost2 D R → n ≤ R → existsBounded R (simpleDomainStabilizerWitness D n) → boundedCoordinateWitness S D (n + D.n) R → existsBounded (A 30 R) (restrictedStabilizerWitness D)
def analyticDimensionBound : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → existsBounded R (numericalBoundsWitness n) → existsBounded R (localChartWitness n) → existsBounded R (auxiliaryChartWitness n) → existsBounded (A 60 R) (analyticDimensionWitness S n)
def indexedSchemeStabilizerBound : Prop := ∀ D n R, hasBoundedRepresentationData D → ScaleAtLeast65536 R → D.n ≤ R → existsBounded R (periodicCoordinateWitness S D n) → existsBounded R (analyticDimensionWitness S n) → existsBounded R (thetaStabilizerWitness S D) → existsBounded (A 40 R) (indexedSchemeStabilizerWitness S D n)
def ThetaProjectiveCoordinateBound : Prop := ∀ F, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → ∀ D R y, isBoundedDatum D R → ThetaCoordinateBounds.fiberTranslationCentralizer D R y → ThetaCoordinateBounds.HasBoundedProjectiveCoords (hxPolar F R) ((S.C D).θ 3 y)
def thetaComparisonOfDegreeBounds : Prop := ∀ D n R R', ScaleAtLeast65536 R → Setup6.SizeAtMost2 D R → levelThreeThetaData S D R → existsBounded R (dimensionWitness D.n) → uniformAuxiliaryCoordinateData S D n R → A 20 R ≤ R' →
  (∀ y, W.SubFamily D (A 20 R) y → W.HasBoundedRepresentative R' ((S.C D).θ 3 y)) → boundedThetaComparisonData S D n (A 9 R')
def consequencesOfThetaComparison : Prop := ∀ D n R, hasBoundedRepresentationData D → ScaleAtLeast65536 R → Setup6.SizeAtMost2 D R → boundedThetaComparisonData S D (n + D.n) R →
  existsBounded (A 30 R) (periodicCoordinateWitness S D n) ∧ existsBounded (A 30 R) (thetaTransportBound S D) ∧ existsBounded (A 40 R) (thetaStabilizerWitness S D)
def PairedSubspaceWitnessFromTowerBounds : Prop := ∀ D U₀ D' shiftedIndexPrime R n hCompat7 width12, ScaleAtLeast65536 R → indexedSchemeStabilizerWitness S D n hCompat7 → firstJointWitness S D width12 → existsBounded R (pairedDomainWitness D D' n ((2 * width12 + 4) * hCompat7)) →
  existsBounded R (pairedTowerConst S D D' U₀ shiftedIndexPrime (n + 1)) → existsBounded (A 60 R) (pairedSubspaceWitness S D D' U₀ shiftedIndexPrime)
def principalCongruenceOrbit : Set (RationalSubspace D.n) := {W | ∃ γ ∈ D.level2 3, W = U₀.map (castMap2 γ).mulVecLin}
variable {D D'} in
structure hR6 (α : GeometricPointStabilizers.SymplecticGrowth D D') : Prop where
  hom : D.Hom D' α ∧ boundedSubspaceWithPrime D' shiftedIndexPrime ∧ (∀ a, α *ᵥ a ∈ shiftedIndexPrime) ∧ ∃ N ≤ R, D'.PrimePowerOrbitLocalSpec shiftedIndexPrime N
  hDist7 : hzPrimeBound D' R ∧ boundedIntegralVector D' R
  ht : existsBounded R (homomorphismWitness S D D' α) ∧ existsBounded R (combinedStabilizerWitness S D') ∧ ∀ W ∈ principalCongruenceOrbit D' shiftedIndexPrime, existsBounded R (KillingProjectionExponent S D' W)
def AdaptedPolynomialBasis : Prop := ∀ (D : Datum2) R (ι : Type) [Fintype ι] (E : ι → Datum2) (α : ∀ j, GeometricPointStabilizers.SymplecticGrowth D (E j)) (β : ∀ j, GeometricPointStabilizers.SymplecticGrowth (E j) D) (U₀ : ∀ j, RationalSubspace (E j).n),
  ScaleAtLeast65536 R → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, hR6 S (U₀ j) R (α j) ∧ ReducedFourVertexData R (β j) ∧ ∀ j', ∀ W ∈ principalCongruenceOrbit _ (U₀ j), ∀ W' ∈ principalCongruenceOrbit _ (U₀ j'),
    existsBounded R (pairedSubspaceWitness S (E j) (E j') W W')) → (∀ U y, PureShimura2.E.IsMinimalFlat D U y → Minimal (fun V => D.IsMinimalLie V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → existsBounded (A 99 R) (periodWitness2 S D)
end PureShimuraBounds2.EffectiveStabilizerBounds
