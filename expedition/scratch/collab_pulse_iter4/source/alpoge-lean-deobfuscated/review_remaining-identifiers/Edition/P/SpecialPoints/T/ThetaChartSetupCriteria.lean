/- Reading edition
Defines bounded polynomial descriptions of scaled theta pairs, chart and determinant
estimates, and the implications needed to assemble admissible setups.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.T.TorsionValueReductionStatements
import P.SpecialPoints.F.FieldResultBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaChartSetup
open Matrix MvPolynomial PureShimura2 PureShimura2.Datum2 HeightSizeComparisons Filter

def DeterminedByBoundedVanishing {s r : ℕ} (ζ : V s) (b : ℕ) (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, isDefinable ζ b Q → (eval p Q = 0 ↔ eval p' Q = 0)) → p' ∈ S
def thetaWronskianPower {D : Datum2} (c : FunctionalTranscendence.ThetaCoordinateChange D) {r : ℕ} (θ : Vec2 D.n ℝ → V r) (k : ℕ) (y : Vec2 D.n ℝ) (J : Fin (c.N + 1) → Fin r) : ℂ :=
  LinearGroup.chartJetDet c (fun i x => θ x (J i)) y ^ k
def IsAdaptedProjection (D : Datum2) (e Ψ : SquareMatrix D.n ℂ) : Prop := e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.complexAdjoint D.y₀ = 0 ∧
  Ψ * ((killingMatrix2 D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.bracket2 D.y₀)) = 1
structure Support2 {D : Datum2} (C : D.ThetaFamilyData) (K : scaleFactor5.LocalAlgebraicChart D) (M : ℕ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop where
  sz : ScaleAtLeast65536 b ∧ Small2 D.L b ∧ logT M b ∧ C.r 3 ≤ b ∧ C.r M ≤ b ∧ hgLe2 D K b
  wr : ∃ k ≤ b, HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k ∧ ∃ (t : ℂ) (Q : _ → MvPolynomial _ ℂ), 1 ≤ b * ‖t‖ ∧ ∀ J,
    (Q J).IsHomogeneous (k * (K.N + 1) + 1) ∧ isDefinable ζ b (Q J) ∧ ∀ y ∈ D.X, thetaWronskianPower K.toThetaCoordinateChange (C.θ 3) k y J = t * eval (C.θ 3 y) (Q J)
  ar : ValuationMatrixBounds.ThetaNormTwoSided b C ∧ ValuationMatrixBounds.ReductionFromThetaNorm b C
  co : ∀ γ ∈ D.level2 3, ∃ t, CellAssignment b t ∧ t⁻¹ * γ ∈ D.level2 M
  inducedMap : DeterminedByBoundedVanishing ζ b {p | ∃ u u', scaledThetaPairs D.X (C.θ 3) (C.θ M) (u, u') ∧ p = Fin.append u u'}

def ProjectedTransportBound : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, supportFiltration D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ 65536 * supportFiltration D y (D.pm y *ᵥ e)
def ExistsCommutingIdempotentInverse : Prop := ∀ D, ∃ e Ψ, IsAdaptedProjection D e Ψ
def ChartsFromBoundedThetaData : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) K M s (ζ : V s) b b', Support2 C K M ζ b → A 3 b ≤ b' → HasBoundedFrameCover D M (C.θ M) ζ b'
def CommonAlgebraicParameter : Prop := ∀ R, ScaleAtLeast65536 R → ∃ (ζ : ℂ) (N : ℕ), flagWeightsSatisfy (A 1 R) ζ ∧ 0 < N ∧ N ≤ A 2 R ∧
  (∀ r (P : MvPolynomial (Fin r) ℂ), productCoeff R P → isDefinable ![ζ] (A 2 R) ((N : ℂ) • P)) ∧ ∀ r (S : Set (V r)), coeffBound2 R (· ∈ S) → DeterminedByBoundedVanishing ![ζ] (A 3 R) S
def WronskianScaleLowerBound : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (c : FunctionalTranscendence.ThetaCoordinateChange D) R b k (t : ℂ) (Q : _ → MvPolynomial _ ℂ), ScaleAtLeast65536 R → R ≤ b → C.r 3 ≤ b → k ≤ b →
  ‖D.y₀‖ ≤ R → hasBoundedCoords ℂ R c.B → ‖C.θ 3 D.y₀‖ = 1 → ValuationMatrixBounds.ThetaJacobianLowerBound R b C → ValuationMatrixBounds.ThetaNormLowerBound b C →
  (∀ J, productCoeff b (Q J) ∧ thetaWronskianPower c (C.θ 3) k D.y₀ J = t * eval (C.θ 3 D.y₀) (Q J)) → 1 ≤ A 6 b * ‖t‖
def ExistsThetaSetupData : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M, 0 < M → 3 ∣ M → ∃ K s ζ b, Support2 C K M (s := s) ζ b

variable (F : ℕ → ℕ) (S : Scheme2)
def ForallCanonical (P : ∀ D : Datum2, D.ThetaFamilyData → ℕ → ℕ → Prop) : Prop := ∀ D M R, isBoundedDatum D R → logT M R → P D (S.C D) M R
def TorsionEmbeddingInputs : Prop := ∀ D R, isBoundedDatum D R → ThetaCoordinateBounds.BoundedFormData F D R ∧ ThetaCoordinateBounds.Has2 F D (ThetaCoordinateBounds.IndependentExpansion D) R
def CanonicalThetaValueBounds : Prop := ForallCanonical S fun D C M R => ThetaCoordinateBounds.Val F D R (C.θ M)
def WronskianPowerRepresentation : Prop := ForallCanonical S fun D C M R => ∀ (c : FunctionalTranscendence.ThetaCoordinateChange D), ∀ k ≤ R, scaleFactor5.ExpansionTermIndex M k (C.θ M) →
  ThetaCoordinateBounds.HasScaledHomogeneousExpansion D (flagWeightsSatisfy (F R)) (k * (c.N + 1) + 1) (C.θ M) (thetaWronskianPower c (C.θ M) k)
def BoundedThetaSetupExists : Prop := ForallCanonical S fun _ C M R => ∃ K ζ, flagWeightsSatisfy (F R) ζ ∧ ∃ b ≤ F R, Support2 C K M ![ζ] b
def TorsionValuesFromExplicitBounds : Prop := MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → CanonicalThetaValueBounds (hxPolar F) S
def WronskiansFromTorsionValues : Prop := MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → ThetaCoordinateBounds.BoundedWronskianPowerExpansion F → TorsionEmbeddingInputs F → CanonicalThetaValueBounds F S → WronskianPowerRepresentation (hxPolar (hxPolar F)) S
def GeometryFromTransportAndInverse : Prop := ProjectedTransportBound → ExistsCommutingIdempotentInverse → MonotoneWithAckermannLowerBound F → ValuationMatrixBounds.AnalyticDiscDistortionBound F → ValuationMatrixBounds.PeriodCoordinateTopology F → EffectiveDomainAndChartBounds (hxPolar F)
def ThetaSetupFromQuantitativeBounds : Prop := CommonAlgebraicParameter → WronskianScaleLowerBound → MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → WronskianPowerRepresentation F S → EffectiveDomainAndChartBounds F → AdaptedPolynomialBasis F → ValuationMatrixBounds.FrameDeterminantBounds F S → ValuationMatrixBounds.growthProp F S → ValuationMatrixBounds.existsUnitJacobianMinor F S → ValuationMatrixBounds.unitCombination F S → BoundedThetaSetupExists (hxPolar F) S
def AdmissibleSetupFromThetaData : Prop := HeightSizeComparisons.uniformFromCore → algebraicAdmissibleGrowth → ChartsFromBoundedThetaData → StrongGrowth F → (∀ D, SourceSlot (S.C D)) → EffectiveDomainAndChartBounds F → BoundedThetaSetupExists F S → AdaptedPolynomialBasis F → ArithmeticFormBounds (hxPolar F)
def FinitenessFromComparisonInputs : Prop := HeightSizeComparisons.uniformFromCore → existsAdmissibleGrowth → ChartsFromBoundedThetaData → EventualDomainAndChartBounds → ExistsThetaSetupData → PureShimuraBounds2.F.FundamentalDomainCoverExists → PureShimura2.QuadraticProjectionBound → eventualGaussianFiltration

end PureShimuraBounds2.ThetaChartSetup
