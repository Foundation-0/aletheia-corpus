/- Reading edition
Defines uniform bounds for period data, auxiliary primes, algebraic generators and number
field extensions, including conditions controlling exceptional primes and discriminants.
-/

import P.SpecialPoints.A.AckermannIterationScaleCalculus
import P.SpecialPoints.Q.QuantitativeDoubleCosetConditions
import P.SpecialPoints.U.UniformConstantBoundHypotheses
import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.E.ExplicitConstantSchedulesAndStatements
import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria
import P.SpecialPoints.D.DecompositionAndLatticeStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.X
open PureShimura2 Setup6 Matrix NumberField
open Transfer4 (RulePiece Lower2)
open SourceHypotheses (shareChannel Condition Good weightedSimplex)
variable (F : ℕ → ℕ) (S : Scheme2)
def forAllBoundedDimensions (P : ℕ → ℕ → Prop) : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → ∃ c ≤ F R, P n c
def ForAllPeriodSetups (P : Datum2 → ℕ → Prop) : Prop := ∀ D R, isBoundedDatum D R → ∃ c ≤ F R, P D c
def UniformlyBounded3 (P : Datum2 → ℕ → Prop) : Prop := ∀ D R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → ∃ c ≤ F R, P D c

def AbsoluteConstantsBoundedAtLargeScale : Prop := ∀ R, ScaleAtLeast65536 R → Setup6.absoluteConstsBounded R
def RankStatement := forAllBoundedDimensions F fun n => rowSchedule fun h : SubdataAndModularForms.RankStatement => h n
def NumericalBounds := forAllBoundedDimensions F fun n => rowSchedule fun h : SubdataAndModularForms.NumericalBounds => h n
def uniformAuxiliaryChartBounds := forAllBoundedDimensions F fun n => rowSchedule fun h : SubdataAndModularForms.uniformAuxiliaryChartBounds => h n
def uniformPointStabilizerBound := ForAllPeriodSetups F fun D => rowSchedule fun h : GeometricPointStabilizers.uniformPointStabilizerBound => h D

def GaloisEquivThetaRatios : Prop := ∀ (D : Datum2) R k, isBoundedDatum D R → (∀ i, D.IsAutomorphicForm 3 k fun y => (S.C D).θ 3 y i) →
  ∃ ζ, flagWeightsSatisfy (F R) ζ ∧ rowSchedule (fun h : H.GaloisEquivThetaRatios ∧ ∀ i, D.IsAutomorphicForm 3 k fun y => (S.C D).θ 3 y i => h.1 D (S.C D) k h.2) ζ
def uniformDoubleCosetCondition : Prop := ∀ D n R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → n ≤ R → EffectiveBounds3.boundedThetaComparisonSystem S D n (F R)
def uniformDoubleCosetSupplement : Prop := ∀ D n R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → n ≤ R → EffectiveBounds3.boundedAlternateThetaSystem S D n (F R)
def DefiningMatrixHeightBound : Prop := M.DefiningMatrixHeightBound F S fun b 𝒢 => ∀ g ∈ 𝒢, C.RankPresentation b g
def EffectiveConductorInertiaBound : Prop := ∀ D R, isBoundedDatum D R → Top.IsVariableOrZero D → ∃ c ≤ F R, ∃ n ≤ F R, conductorInertiaConst S D c n

def boundedIntegralGeneratorData {D : Datum2} (p E : ℕ) (γ : ℕ → SquareMatrix D.n ℤ) (w : ℕ → IntGL D.n) (δ : SquareMatrix D.n ℚ) : Prop :=
  (∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, Lower2 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ ∃ E', Transfer4.boundedIntegralGeneratorData p E' γ w δ
section
variable (D : Datum2) (r₀ : ℕ) [Fact r₀.Prime]
def auxiliaryPrimeGeneratorCondition (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : RulePiece p) y γ, PadicFrobeniusLift.tailComplementSum v → Condition D r₀ y → sameValueAt r₀ (γ r₀) 1 → c' < p →
  v.σ ζ = ζ → Good (S.C D) v y → (S.C D).GaloisCompatibleData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ Transfer4.coordWeight c p ∧ boundedIntegralGeneratorData p (p ^ c') γ w δ
def exceptionalPrimeFieldCondition (c c' : ℕ) : Prop := 0 < c ∧ ∀ y k η U (t : Vec2 D.n ℤ) (B : ℕ), Condition D r₀ y → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  LatticeModel.GeneralPosition2 D U t y → D.PrimePowerOrbitLocalSpec U B → (∀ i, |t i| ≤ B) →
  let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : RulePiece p) γ, PadicFrobeniusLift.tailComplementSum v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisCompatibleData v.σ y y γ → sameValueAt r₀ (γ r₀) 1 → weightedSimplex r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ Transfer4.coordWeight c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧ EffectiveBounds3.Sub c' p E U t y x γ w 𝔱
end
def uniformAuxiliaryPrimeGenerators : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], isBoundedDatum D R → Top.IsVariableOrZero D → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, ∃ ζ, flagWeightsSatisfy (F R) ζ ∧ auxiliaryPrimeGeneratorCondition S D r₀ c c' ζ
def BoundedSplitDataTransport : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], isBoundedDatum D R → Top.IsVariableOrZero D → Lie.IsIrreducibleRational D.L → 2 < r₀ → r₀ ≤ R →
  ∃ c, ∃ c' ≤ F R, exceptionalPrimeFieldCondition S D r₀ c c'
structure Support2 (D : Datum2) (U₀ : RationalSubspace D.n) (R : ℕ) : Prop where
  selectionMatrix : Top.boundedSubspaceWithPrime D U₀
  sz : Setup6.SizeAtMost2 D R
  hFinMod : (S.C D).r 3 ≤ R ∧ flagWeightsSatisfy R ((S.C D).ζ 3)
  x_of_ground_relation_and_m : ∃ c ≤ R, ∃ n ≤ R, conductorInertiaConst S D c n
  hIgnore : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ project2 U₀ → Condition D r₀ y) ∧
    (∃ c, ∃ c' ≤ R, ∃ ζ, flagWeightsSatisfy R ζ ∧ auxiliaryPrimeGeneratorCondition S D r₀ c c' ζ) ∧ (SubdataAndModularForms.hasBoundedRepresentationData D → ∃ c, ∃ c' ≤ R, exceptionalPrimeFieldCondition S D r₀ c c')
def uniformSubspaceArithmeticData : Prop := ∀ D U₀ R, LatticeExpressionJoinBound.boundedSubspaceWithPrime R D U₀ → Support2 S D U₀ (F R)

def uniformRestrictedStabilizerBound := UniformlyBounded3 F fun D => rowSchedule fun h : GeometricPointStabilizers.uniformRestrictedStabilizerBound ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2
def DoubleCoverWithSmallBoundary := UniformlyBounded3 F fun D => rowSchedule fun h : GeometricPointStabilizers.DoubleCoverWithSmallBoundary S ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2
def uniformPeriodWitnessBound := ForAllPeriodSetups F (UniformConstantBounds.periodWitnessBound S)
def uniformPeriodConsequence : Prop := ∀ D R, isBoundedDatum D R → UniformConstantBounds.BoundedAuxiliaryConstants S D (F R)
def uniformCoordinateSystemBound : Prop := ∀ D R, isBoundedDatum D R → H.HasSmallPrimeLevelStructure (F R) (S.C D)
def uniformSchemePeriodBound : Prop := ∀ D R, isBoundedDatum D R → H.Support2 S D (F R)
end PureShimuraBounds2.X
