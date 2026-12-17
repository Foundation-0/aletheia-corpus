/- Reading edition
Defines quantitative hypotheses connecting bounded domain data, theta pairs, field
extensions, dimension descent, kernel levels and period endomorphism generation.
-/

import P.SpecialPoints.A.AutomorphicReductionInputs
import P.SpecialPoints.Q.QuantitativeDoubleCosetConditions
import P.SpecialPoints.E.EffectiveResidueSeparationStatements
import P.SpecialPoints.T.TorsionValueReductionStatements
import P.PureShimura.P.ProductPeriodDomains

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 PureShimura2.Datum2 Matrix Setup6
open EffectiveBounds3 (boundedReductionFamily boundedIntegralVector uniformReductionFamilyBound uniformIntegralVectorBound)
open PureShimura2.Top (HasCompatibleGaloisLift)
open PureShimura2.W (isIrreducibleDatum)
open Module (finrank)
section
variable (S : Scheme2) (D D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : Vec2 D'.n ℝ)
def torsionPairBound (P P' : IntGL D.n) (c : ℝ) := rowSchedule fun h : LinearGroup.hBetaLe5 ∧ 0 < c => h.1 D P P' c h.2
def auxiliaryGeneratorBound := rowSchedule fun h : LinearGroup.relationAxioms => h D
def compatibleLiftBound := rowSchedule fun h : Top.kernelBoundTransfer ∧ HasCompatibleGaloisLift D D' α z => h.1 D D' α z h.2
def homomorphismBound := rowSchedule fun h : E.FieldOfDefinitionTransfer S ∧ D.Hom D' α => h.1 D D' α h.2
def openSetCondition (O : Set (Vec2 D.n ℝ)) := rowSchedule fun h : Top.hasPolynomialKernelBound S D O => h
variable {D D'}
def thetaLiftBound (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) := rowSchedule fun h : Top.HeightTransfer4 ∧ HasCompatibleGaloisLift D D' α z => h.1 D D' C C' α z h.2
end

def UniformProjectionAndSpanExponentBound : Prop := ∀ D R, ScaleAtLeast65536 R → Setup6.SizeAtMost2 D R → ∃ c ≤ A 30 R, ProjectionAndSpanExponent D c
def MinimalSubspaceSpanBound : Prop := ∀ (D : Datum2) R z, ScaleAtLeast65536 R → D.n ≤ R → hasBoundedCoords ℝ R z → D.shiftDerivation (D.partner z) = ⊥ → LinearGroup.SpannedByBounded (D.partner z) (A 9 R)
def boundedProductDatum : Prop := ∀ D D' R, isBoundedDatum D R → isBoundedDatum D' R → isBoundedDatum (TranscendenceData.prodDatum D D') (A 1 R)
def FiniteCosetRepresentatives : Prop := ∀ (D : Datum2) b B Γ, congruenceGeneration D 3 b → SubdataAndModularForms.GradingRep D Γ B → ∀ γ ∈ D.level2 3, ∃ t ∈ D.level2 3, CellAssignment ((D.n * b + 1) ^ B) t ∧ γ * t⁻¹ ∈ Γ
def reductionToFiniteFamilyBounds : Prop := ∀ F, MonotoneWithAckermannLowerBound F → PureShimuraBounds2.AdaptedPolynomialBasis F → uniformReductionFamilyBound (hxPolar F)
def IntegralVectorBoundsFromDefinability : Prop := ∀ F, MonotoneWithAckermannLowerBound F → ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints F → uniformIntegralVectorBound (hxPolar F)
def dimensionDescentFromFiniteFamily : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) R, ScaleAtLeast65536 R → Setup6.SizeAtMost2 D R → boundedReductionFamily D R → boundedIntegralVector D R → dimensionDescentStep C (A 99 R)
def torsionLevelFromDescentBounds : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) b, ScaleAtLeast65536 b → D.n ≤ b → flagWeightsSatisfy b (C.ζ 3) → kernelLevelBound C b → heightOrSubspaceAlt C b → dimensionDescentStep C b → polyTorsionLevelBound C (A 9 b)
def compatibleLiftFromProductBound : Prop := ∀ D D' α z R, isBoundedDatum D R → isBoundedDatum D' R → ReducedFourVertexData R α → hasBoundedCoords ℝ R z → HasCompatibleGaloisLift D D' α z → boundedReductionFamily (TranscendenceData.prodDatum D D') R →
  ∃ c ≤ A 99 R, compatibleLiftBound D D' α z c

def countableFiberFieldExtensionBound : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (G : (κ → ℂ) × (κ' → ℂ) → Prop) p q k η, ScaleAtLeast65536 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → coeffBound2 R G → G (p, q) → {q' | G (p, q')}.Countable → diagonalEqualizer k η p →
    ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ A 3 R * finrank ℚ k ∧ diagonalEqualizer k' (A 3 R * (η + 1)) q
def thetaLiftFromScaledPairs : Prop := ∀ (D D' : Datum2) (C : D.ThetaFamilyData) (C' : D'.ThetaFamilyData) α z R, ScaleAtLeast65536 R → C.r 3 ≤ R → C'.r 3 ≤ R → flagWeightsSatisfy R (C'.ζ 3) →
  (∀ y ∈ D.X, realMatrix α *ᵥ y + z ∈ D'.X) → coeffBound2 R (scaledThetaPairs D.X (C.θ 3) fun y => C'.θ 3 (realMatrix α *ᵥ y + z)) → thetaLiftBound α z C C' (A 20 R)
def thetaBoundFromScaledSelfPairs : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) R, ScaleAtLeast65536 R → C.r 3 ≤ R → coeffBound2 R (scaledThetaPairs D.X (C.θ 3) (C.θ 3)) → EffectiveResidueSeparation.boundedThetaChartEquations C (A 20 R)
variable (F : ℕ → ℕ) (S : Scheme2)
def UniformHomomorphismBound : Prop := ∀ D D' α R, isBoundedDatum D R → isBoundedDatum D' R → ReducedFourVertexData R α → D.Hom D' α → ∃ c ≤ F R, homomorphismBound S D D' α c
def uniformThetaSelfBound : Prop := ∀ D R, isBoundedDatum D R → EffectiveResidueSeparation.boundedThetaChartEquations (S.C D) (F R)
def DomainConstantBound : Prop := ∀ D U₀ R, LatticeExpressionJoinBound.boundedSubspaceWithPrime R D U₀ → ∃ c ≤ F R, openSetCondition S D (project2 U₀) c
def homomorphismBoundFromThetaPairs : Prop := thetaLiftFromScaledPairs → ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → UniformHomomorphismBound (hxPolar F) S
def uniformBoundFromThetaSelfPairs : Prop := thetaBoundFromScaledSelfPairs → ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → uniformThetaSelfBound (hxPolar F) S
def kernelLevelFromProductAndThetaBounds : Prop := boundedProductDatum → compatibleLiftFromProductBound → thetaLiftFromScaledPairs → ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → LatticeExpressionJoinBound.boundedAffineSubspaceLift F → uniformReductionFamilyBound F → DomainConstantBound F S → uniformKernelLevelBound (hxPolar F) S
def uniformDescentFromAuxiliaryBounds : Prop := dimensionDescentFromFiniteFamily → ∀ F S, MonotoneWithAckermannLowerBound F → uniformReductionFamilyBound F → uniformIntegralVectorBound F → uniformDimensionDescent (hxPolar F) S
theorem admissible_of_index {F S} (n : ∀ D, SourceSlot (S.C D)) (a : uniformKernelLevelBound F S) (b : uniformHeightOrSubspace F S) (c : uniformDimensionDescent F S) : sourceThreeBounds F := fun D C _ R s h _ => by
  obtain rfl : C = S.C D := h.choose_spec.trans (n D).choose_spec.symm
  exact ⟨a D R s, b D R s, c D R s⟩

def IrreducibleDatumRowScheduleBound : Prop := ∀ D R, isBoundedDatum D R → isIrreducibleDatum D → ∃ c ≤ F R, rowSchedule (fun h : SubdataAndModularForms.coordinateDependenceTransfer ∧ isIrreducibleDatum D => h.1 D h.2 D.n) c
def VanishingCriterionRowScheduleBound : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → ∃ c ≤ F R, rowSchedule (fun h : SubdataAndModularForms.vanishingAtSmallPointsCriterion => h n) c
def SubfamilyStabilityFromBounds : Prop := ∀ F, MonotoneWithAckermannLowerBound F → PureShimuraBounds2.AdaptedPolynomialBasis F → LatticeExpressionJoinBound.tripleNormLimit F → ThetaCoordinateBounds.SubFamilyStable (hxPolar F)
def IrreducibleFormBoundsFromRowSchedules : Prop := FiniteCosetRepresentatives → ∀ F, MonotoneWithAckermannLowerBound F → PureShimuraBounds2.AdaptedPolynomialBasis F → ThetaCoordinateBounds.SubFamilyStable F → IrreducibleDatumRowScheduleBound F → VanishingCriterionRowScheduleBound F → ThetaCoordinateBounds.IrreducibleFormBounds (hxPolar F)
end PureShimuraBounds2.Ackermann2
