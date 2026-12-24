/- Reading edition
Defines Jacobian-controlled loci and finiteness statements for them, together with
hypotheses linking graph-special sets to weakly special sets, and an implication
assembling these inputs into a geometric Zilber–Pink statement.
-/

import P.Shimura.I.IntegralChangeOfBasisStatements
import P.Shimura.W.WeaklySpecialAndHeckeOrbitStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix PureShimura2 MixedDatum
open Siegel2.F (coordForm)
def IsOptimalOrbit {g r : ℕ} {B : MixedDatum g} (M : ℕ) (𝔲 : MixedShimura2.Sub r) (a : B.P r) (S : Set (B.P r)) : Prop :=
  ∃ (E₂ : Datum2) (e₂ : _) (𝔥 : _) (G : RationalSubspace E₂.n), LinearGroup.IsProductDatum (E := E₂) e₂ ∧ S.Nonempty ∧ (∀ T T', MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal T T') →
    ∀ Z ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T, ∀ Z' ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T', MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal Z Z')) ∧ S = levelOrbit M {z | ExplicitAbc B B e₂ 𝔥 G a z}
def jacobianControlledLociFinite (S : Scheme2) : Prop := ForAllSchemeCoordinates S fun _ r M 𝔲 B _ _ θ => ∀ a ∈ B.X r,
  Siegel2.F.hasSpecialClosure (B.X r) (coordForm θ) (IsOptimalOrbit M 𝔲 a) ∧ Siegel2.F.OptFinite2 (B.X r) (coordForm θ) (IsOptimalOrbit M 𝔲 a)
def jacobianControlFromInputs : Prop := frameTransportUnderBasisChange → SpecialSubvarietyAxioms → AnalyticCountableUnionCriterion → ProductCompatibility4 → ProductModelCriterion → ProductModelAndOrbitCriterion → CoordinateComparisonAndActionGraphs → SliceSubvarietyAndDimension → FamilyCriterionAndCountableCover → ∀ S, SchemeSpecializationData S → SpecialSetConclusion S → jacobianControlledLociFinite S
def graphSpecialCorrespondence : Prop := forAllCoordinateEmbeddings fun _ D μ₀ _ _ _ 𝔲 e => ∀ M Γ, e.IsLevelCompatible M Γ → ∀ a ∈ hermitianDomain2 D μ₀, ∀ W ⊆ hermitianDomain2 D μ₀, MixedShimura2.hull2 (Eqv D Γ) W = W →
  (isGraphSpecial D μ₀ Γ a W ↔ IsOptimalOrbit M 𝔲 (e.σ a) (levelOrbit M (e.σ '' W)))
def weaklySpecialIrreducible : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ S, IsArithmeticSubgroup D μ₀ Γ → isWeaklySpecial D μ₀ Γ S → Siegel2.F.Subvariety2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) S
def graphSpecialIsWeaklySpecial : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ, ∀ a ∈ hermitianDomain2 D μ₀, (∀ S, isGraphSpecial D μ₀ Γ a S → isWeaklySpecial D μ₀ Γ S) ∧
  ∀ p ∈ heckeTranslates D μ₀ a, isGraphSpecial D μ₀ Γ a (MixedShimura2.hull2 (Eqv D Γ) {p})
def inputsImplyGraphZilberPink : Prop := coordinateEmbeddingExists → embeddingDomainCorrespondence → domainAutomorphismProperties → formClosureAndSeparation → compatibleLevelsExist → CoordinateClosedImpliesGrowthClosed → FormClosedImpliesCoordinateClosed → graphSpecialCorrespondence → weaklySpecialIrreducible → graphSpecialIsWeaklySpecial → ProductModelAndOrbitCriterion → SliceSubvarietyAndDimension → (∃ S, jacobianControlledLociFinite S) → graphZilberPink
def UnipotentGeneratedTorusAction : Prop := (ZilberPink2 → maximalAtypicalFinite) ∧ (graphSpecialIsWeaklySpecial → graphZilberPink → heckeDenseIsWeaklySpecial)
end MixedShimura3
