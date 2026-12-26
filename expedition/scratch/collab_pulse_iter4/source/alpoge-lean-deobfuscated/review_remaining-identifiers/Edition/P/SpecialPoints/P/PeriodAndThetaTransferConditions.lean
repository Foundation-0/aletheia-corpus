/- Reading edition
Defines bounds for commuting integral matrices, fields of theta values, coefficient norms
and congruence lifts used to transfer estimates through period representations.
-/

import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.SpecialPoints.N.NormalizedThetaReductionStatements
import P.SpecialPoints.C.CoreStatementInterfaces

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 Matrix
open Siegel2 (CoordinateFamily MatrixFamily siegelProof thetaConstantAtLevel CongruentMod hcLe2)
open GrowthBounds (E Good)
open PureShimuraBounds2.B (SiegelReductionBound IsEquivariantLift)
open PureShimura2.SubdataAndModularForms (ApproximableFamily symplecticTrace)
open Module (finrank)
def InputCodeIndex {g : ℕ} (τ : CoordinateFamily g) (N : ℕ) : Prop := τ ∈ siegelProof g ∧ ∃ U : Set (MatrixFamily g ℤ), (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧
  hcLe2 τ * A.map Int.cast = A.map Int.cast * hcLe2 τ ∧ symplecticTrace A ≤ N) ∧ hcLe2 τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U)
def uniformSiegelLevelEstimates : Prop := ∀ g M, 0 < M → GrowthBounds.level2 g ∣ M → Good g M (E 90 M) ∧ GrowthBounds.heightOrSubspaceAlt g M (E 90 M)
def thetaFieldBoundFromCommutingSpan : Prop := ∀ g M b, Good g M b → GrowthBounds.heightOrSubspaceAlt g M b → ∃ c ≤ A 30 b, ∀ (τ : CoordinateFamily g) N, InputCodeIndex τ N →
  ∃ k, Siegel2.ThetaAndLieBounds.Support2 M k τ ∧ finrank ℚ k ≤ (N + 2) ^ c ∧ Siegel2.ThetaAndLieBounds.HasIntegralHeightBound M k τ ((N + 2) ^ c)
def algebraicBoundFromFieldAndHeight : Prop := ∀ R (k : IntermediateField ℚ ℂ) z, ScaleAtLeast65536 R → FiniteDimensional ℚ k → finrank ℚ k ≤ R → z ∈ k → W.IsBoundedAlgebraic R z → flagWeightsSatisfy (A 3 R) z
def coefficientNormByThetaPower : Prop := ∀ g M 𝒯, Siegel2.GradingRep g M 𝒯 → ∀ (D : Datum2) r τ B q p b 𝒥, W.isIrreducibleDatum D → ApproximableFamily (g := g) D 1 r τ B q → SubdataAndModularForms.thetaChar D 1 τ p b 𝒥 →
  ∀ Γ Y k f, SubdataAndModularForms.GradingRep D Γ Y → SubdataAndModularForms.coefficientSpace D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖SubdataAndModularForms.totalVariationDistance D τ M b 𝒥 y‖ ^ k
def uniformCongruenceLiftBound : Prop := B.forAllGenerators fun D g _ c R => SiegelReductionBound g R → ∀ τ, B.HasCompatibleGaloisLift c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : Siegel2.SubFamily g,
  CongruentMod (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = Siegel2.act2 δ.1 (τ x) → ∃ γ ∈ D.level2 M, IsEquivariantLift τ γ δ
def GaloisLiftInputCodeIndexBound : Prop := B.forAllGenerators fun D _ _ c R => ∀ τ, B.HasCompatibleGaloisLift c τ → ∀ y, ThetaCoordinateBounds.fiberTranslationCentralizer D R y → InputCodeIndex (τ y) (A 30 R)
def PeriodRepresentationOfChartBounds (F : ℕ → ℕ) : Prop := ∀ D R, isBoundedDatum D R → W.isIrreducibleDatum D → (∃ g m, Nonempty (HermitianTransfer.PeriodRepresentation D.L D.y₀ g m)) → ThetaCoordinateBounds.RestrictsWithDiagonal D (F R)
def periodBoundFromChartEstimates : Prop := ∀ F, MonotoneWithAckermannLowerBound F → LatticeExpressionJoinBound.boundedFullFrameExists F → LatticeExpressionJoinBound.PeriodRepresentationOfChartBounds F → PeriodRepresentationOfChartBounds (hxPolar F)
def torsionTransferFromPeriodEstimates : Prop := B.BoundedDiagonalTorsion → B.BoundedPeriodRepresentationWithKillingTrace → B.ApproximableFamilyFromKillingTrace → B.LatticeIndexBound → B.ThetaCharacterExists → B.GradingLevelBounds → uniformSiegelLevelEstimates → thetaFieldBoundFromCommutingSpan → algebraicBoundFromFieldAndHeight → coefficientNormByThetaPower → uniformCongruenceLiftBound → GaloisLiftInputCodeIndexBound →
  ∀ F, MonotoneWithAckermannLowerBound F → ThetaCoordinateBounds.ColumnsFromBoundedPeriods (hxPolar F)
end PureShimuraBounds2.Ackermann2
