/- Reading edition
Defines bounded environment witnesses and quantitative hypotheses for theta coordinates,
Lie lattice constructions, segment outputs, and subsequent reduction steps.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatementShapes
import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.SpecialPoints.S.SegmentOutputPredicatesForPrimeReduction
import P.PureShimura.F.FiniteSiegelCellCover
import P.SpecialSubvarieties.Z.ZeroFreeRegionFrobeniusInputs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open Matrix PureShimura2 PureShimura2.LatticeModel PureShimuraBounds2.Setup6 NumberField
open PureShimura2.Transfer4 (RulePiece)
variable (S : Scheme2) (D : Datum2) (R : ℕ)
def jointConsequenceWitness := rowSchedule fun h : GeometricPointStabilizers.DoubleCoverWithSmallBoundary S ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2
def restrictedStabilizerWitness := rowSchedule fun h : GeometricPointStabilizers.uniformRestrictedStabilizerBound ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2
def thetaWeightWitness (k : ℕ) := rowSchedule fun h : H.GaloisEquivThetaRatios ∧ ∀ i, D.IsAutomorphicForm 3 k fun y => (S.C D).θ 3 y i => h.1 D _ k h.2
def BoundedEnvironmentWitness : Prop := ∃ (g : DominatesLogIterates D (S.C D)) (ζ : ℂ), generators6 R g ∧ flagWeightsSatisfy R ζ ∧
  ∀ (p : ℕ) [Fact p.Prime] (v : RulePiece p), R < p → PadicFrobeniusLift.tailComplementSum v → v.σ ζ = ζ → ∃ e : Environment D (S.C D) p, e.v = v ∧ e.toDominatesLogIterates = g
structure Support2 : Prop where
  abs : absoluteConstsBounded R
  env : BoundedEnvironmentWitness S D R
  seq2 : flagWeightsSatisfy R ((S.C D).ζ 3)
  reduction_lemma : SubdataAndModularForms.hasBoundedRepresentationData D → (∃ c ≤ R, jointConsequenceWitness S D c) ∧ (∃ c ≤ R, restrictedStabilizerWitness D c) ∧ (∃ c ≤ R, EffectiveStabilizerBounds.thetaTransportBound S D c) ∧
    ∀ k, (∀ i, D.IsAutomorphicForm 3 k fun y => (S.C D).θ 3 y i) → ∃ ζ, flagWeightsSatisfy R ζ ∧ thetaWeightWitness S D k ζ
def BoundedReductionWitnessesFromFrobenius : Prop := AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds → ∀ S D R (r₀ : ℕ) [Fact r₀.Prime], Top.IsVariableOrZero D → Support2 S D R → 2 < r₀ → r₀ ≤ R → BoundedReductionWitnesses S D (ack 8 R) r₀

def SlotParameterBound : Prop := ∀ (s : TaggedSlotIndex) R, ScaleAtLeast65536 R → Small2 s.s.L R → ∀ a, ∃ c ≤ A 9 R, rowSchedule (fun h : TangentSymplecticCorrespondence.SupportEquationsHeightBound => h s a) c
def DomainThetaEmbeddingBounds : Prop := ∀ (s : TaggedSlotIndex) R, ScaleAtLeast65536 R → Small2 s.s.L R → ∃ c ≤ A 9 R, ∃ r ≤ A 9 R, witnessRelation (fun h : TangentSymplecticCorrespondence.CartanConjugacy => h s) c r
def DimensionParameterBound : Prop := ∀ d J R, ScaleAtLeast65536 R → d ≤ R → J ≤ R → ∃ c ≤ A 9 R, rowSchedule (fun h : TangentSymplecticCorrespondence.AlgebraicSeriesCoeffHeightBound => h d J) c
def RankParameterBound : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → ∃ c ≤ A 9 R, rowSchedule (fun h : TangentSymplecticCorrespondence.BoundedBadPrimeProduct => h n) c
def WiringBound : Prop := ∀ n l (H : Transfer4.WeightedLieData n l) (σ : FiniteGrowthAlgebra.Std H) R, ScaleAtLeast65536 R → Small2 H.L R → ∃ N ≤ A 9 R, rowSchedule (fun h : Wiring2 => h n l H σ) N
def FiniteDegreeReductionBound : Prop := ∀ S D R (a : Top.IsVariableOrZero D) (b : Lie.IsIrreducibleRational D.L), Support2 S D R → ∃ c ≤ A 30 R, rowSchedule (fun h : ResidueBox S => h D a b) c

end PureShimuraBounds2.QuantitativeReduction
