/- Reading edition
States the interfaces of this branch: realizing special subvarieties as affine images of
subdata, theta product representations, level-bounded subdatum choices, and an implication
giving bounded descriptions of special images.
-/

import P.SpecialSubvarieties.D.DiscriminantAndHeightComparisons
import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.SpecialPoints.T.ThetaChartSetupCriteria
import P.SpecialPoints.P.PeriodAndThetaTransferConditions
import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.SpecialPoints.S.SupplementaryBoundStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.H
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound hxPolar coeffBound2 isBoundedDatum ReducedFourVertexData ExplicitInequalities2)
open Siegel2 (NonzeroScalarProportional thetaConstantAtLevel siegelProof)
open Siegel2.F (coordForm)
def SubdatumRealization : Prop := ∀ (D : Datum2) U y, D.IsAdmissibleExtension U y → ∃ (H : Datum2) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), φ.rank = H.n ∧
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) ∧ LinearMap.range φ.mulVecLin = D.shiftDerivation U ∧ y - realMatrix φ *ᵥ H.y₀ ∈ project2 (U ⊓ D.lieCenter U) ∧
  (fun x => realMatrix φ *ᵥ x + (y - realMatrix φ *ᵥ H.y₀)) '' H.X = D.subspaceSlice U y
def ThetaProductRepresentation : Prop := LinearGroup.ForAllPeriodSetups fun g D _ π => ∀ M 𝒯 R, Siegel2.GradingRep g M 𝒯 → 3 ∣ M → ScaleAtLeast65536 R → g ≤ R → M ≤ R → D.n ≤ R →
  ∃ (Λ : _) (k m : ℕ) (H : _ → ℂ) (t : _ → Siegel2.CoordinateFamily g), SubdataAndModularForms.GradingRep D Λ (A 3 R) ∧ k + m ≤ A 3 R ∧ (∀ τ ∈ siegelProof g, t (π τ) = τ) ∧
    (∀ y ∈ D.X, H y ≠ 0) ∧ LinearGroup.ThetaBaseData D M Λ k fun y (I : Fin m → Siegel2.LayeredIndex g M) => H y * ∏ l, thetaConstantAtLevel M (t y) (I l)
def HolomorphicCoordinateHeightComparison : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 R Y Z, Siegel2.F.ImportedModel X θ 𝒯 → ScaleAtLeast65536 R → Fintype.card κ ≤ R → Siegel2.F.Closed2 X (coordForm θ) Y →
  Maximal (fun W => Siegel2.F.Subvariety2 X (coordForm θ) W ∧ W ⊆ Y) Z → (coeffBound2 R fun z => ∃ p ∈ Y, NonzeroScalarProportional (θ p) z) → coeffBound2 (A 9 R) fun z => ∃ p ∈ Z, NonzeroScalarProportional (θ p) z
def boundedRepresentatives : Prop := ∀ g M, ZilberPink3.logT 8 g M → ∀ r R, ZilberPink3.layeredSizeAtMost g r M R → ∀ (𝔥 : Siegel2.Lie (g + r)) T, MixedShimura2.IsAdmissibleExtension 𝔥 T → MixedShimura2.SizeAtMost2 𝔥 R →
  coeffBound2 (A 30 R) fun z => ∃ T' ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔥 T), NonzeroScalarProportional (MixedShimura2.co M T') z
variable (F : ℕ → ℕ) (S : Scheme2)
def OrbitCountingBound2 : Prop := ∀ D R, isBoundedDatum D R → ∀ U y, D.IsAdmissibleExtension U y → (∃ n ≤ R, D.PrimePowerOrbitLocalSpec U n) →
  coeffBound2 (F R) fun z => ∃ x ∈ PureShimura2.orbitSet (D.level2 3) (D.subspaceSlice U y), NonzeroScalarProportional ((S.C D).θ 3 x) z
def OrbitCountingStatement : Prop := SubdatumRealization → ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → PureShimuraBounds2.AdaptedPolynomialBasis F → PureShimuraBounds2.LatticeExpressionJoinBound.BoundedSubdatumBasis F → PureShimuraBounds2.ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints F → OrbitCountingBound2 (hxPolar F) S
def nearbyBoundedFixedPoint : Prop := LinearGroup.ForAllPeriodSetups fun g D ρ π => ∀ M R, ZilberPink3.logT 8 g M → GrowthBounds.E 95 M ≤ R → g ≤ R → isBoundedDatum D R → (∀ i, ReducedFourVertexData R (ρ (Pi.single i 1))) →
  ∃ G, coeffBound2 (F R) G ∧ ∀ τ ∈ siegelProof g, ∀ y ∈ D.X, ∀ a b, NonzeroScalarProportional (thetaConstantAtLevel M τ) a → NonzeroScalarProportional ((S.C D).θ M y) b → (G (a, b) ↔ y ∈ PureShimura2.orbitSet (D.level2 M) {π τ})
def nearbyFixedPointAssembly : Prop := ThetaProductRepresentation → PureShimuraBounds2.ThetaCoordinateBounds.CompactProjectiveRealization → PureShimuraBounds2.ThetaCoordinateBounds.BoundedProjectiveClosure → PureShimuraBounds2.Ackermann2.MinimalSubspaceSpanBound → PureShimuraBounds2.Ackermann2.uniformSiegelLevelEstimates → PureShimuraBounds2.Ackermann2.thetaFieldBoundFromCommutingSpan → PureShimuraBounds2.Ackermann2.algebraicBoundFromFieldAndHeight →
  ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → PureShimuraBounds2.ThetaChartSetup.TorsionEmbeddingInputs F → PureShimuraBounds2.ThetaChartSetup.CanonicalThetaValueBounds F S → nearbyBoundedFixedPoint (hxPolar F) S
def LevelBoundedSubdatumChoice : Prop := ForAllBoundedTuples fun g r B => ∀ R (l : B.L r) x, IsBoundedContext B R → g + r ≤ R → IsAdmissibleExtension l x → SizeAtMost2 l R → ∃ U, IsAdmissibleExtension (l.1, U) x ∧ pairedLocus (l.1, U) x = pairedLocus l x ∧
  (∃ n ≤ F R, B.E.PrimePowerOrbitLocalSpec U n) ∧ ∀ γ, MixedShimura2.FixesLowVectors γ → ∀ η ∈ B.E.level2 3, ∀ z ∈ B.X r, z.1 ∈ Siegel2.act2 γ.1 '' MixedShimura2.lieLocus l.1 x.1 →
    B.flipFirstBlock z ∈ act2 η '' B.E.subspaceSlice U (B.flipFirstBlock x) → ∃ k, TorsionMatrixCompatibility k z ∧ hFinMod k z ≤ hFinMod l x ∧
      pairedLocus k z = {w ∈ B.X r | w.1 ∈ Siegel2.act2 γ.1 '' MixedShimura2.lieLocus l.1 x.1 ∧ B.flipFirstBlock w ∈ act2 η '' B.E.subspaceSlice U (B.flipFirstBlock x)}
def LevelChoiceFromAdaptedBasis : Prop := ∀ F, MonotoneWithAckermannLowerBound F → PureShimuraBounds2.AdaptedPolynomialBasis F → LevelBoundedSubdatumChoice (hxPolar F)
def SpecialImageBoundAssembly : Prop := HolomorphicCoordinateHeightComparison → boundedRepresentatives → RationalPeriodMapAtLevel → MixedCoordinateModels.ClosedPullbackFromCombinedDomain 8 → MixedCoordinateModels.CoordinateComparisonAndActionGraphs 8 → ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → OrbitCountingBound2 F S → nearbyBoundedFixedPoint F S → LevelBoundedSubdatumChoice F → WeaklySpecialComplexity (hxPolar F) S
end ShimuraComponentBounds.H
