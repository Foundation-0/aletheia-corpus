/- Reading edition
Uses generic point and order hypotheses to separate components contained in a blowup
center from the remaining components and prove that their union is open.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.I.InductiveBuilderPrincipalization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace IdentityPullback

abbrev embeddingPrincipalization (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    ControlledBlowupSequence D.ambientStructureMap (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.ambient2 D.ambientStructureMap (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.kernel_eq [] D.evalCompat

theorem embedded_sequence_eq_principalization (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    (D.toEmbeddedData A).blowupSequence = (embeddingPrincipalization k Y hDimY D A).toBlowupSequence2 :=
  D.toEmbeddedData_sequence A

structure ComponentSeparationHypotheses (V : ClosedSetIdealAssignment.{u}) (A : PrincipalizationAlgorithm.{u}) : Prop where
  strict_subscheme_noetherian_space : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
        TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedData A).strictSubscheme i)
  strict_inclusion_closed_embedding : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
        Topology.IsClosedEmbedding ⇑((D.toEmbeddedData A).strictInclusion i).base
  fieldSchemeProperty : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme i),
      ∀ ξ : ↥((D.toEmbeddedData A).strictSubscheme i), IsGenericPoint ξ C →
      ∀ E ∈ (embeddingPrincipalization k Y hDimY D A).boundary i,
        ((D.toEmbeddedData A).strictInclusion i).base ξ ∉
          (E.support : Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 i))
  fieldSchemeCompat : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme i),
      ∀ ξ : ↥((D.toEmbeddedData A).strictSubscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.toEmbeddedData A).strictInclusion i).base '' C),
        IdealsAgreeNear ((embeddingPrincipalization k Y hDimY D A).ideal i)
            (V ((D.toEmbeddedData A).stageScheme i)
              ⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C, hC⟩)
            (((D.toEmbeddedData A).strictInclusion i).base ξ) ∧
          orderAt ((embeddingPrincipalization k Y hDimY D A).ideal i)
            (((D.toEmbeddedData A).strictInclusion i).base ξ) = 1

theorem disjoint_of_in_center_of_not_in_center
    {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (S : EmbeddedSequenceData k Y hDimY) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i)]
    (I : (S.stageScheme i).IdealSheafData) (Mem : Set ↥(S.stageScheme i))
    (hClosed4 : Topology.IsClosedEmbedding ⇑(S.strictInclusion i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.strictSubscheme i),
      ∀ ξ : ↥(S.strictSubscheme i), IsGenericPoint ξ C → ((S.strictInclusion i).base ξ) ∉ Mem)
    (hAgree : ∀ C ∈ irreducibleComponents ↥(S.strictSubscheme i),
      ∀ ξ : ↥(S.strictSubscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.strictInclusion i).base '' C),
        IdealsAgreeNear I (V (S.stageScheme i) ⟨⇑(S.strictInclusion i).base '' C, hC⟩) ((S.strictInclusion i).base ξ) ∧
          orderAt I ((S.strictInclusion i).base ξ) = 1)
    (hStageHyp2 : ∃ q : S.stageScheme i ⟶ Spec (CommRingCat.of k),
      CenterCondition (S.stageScheme i) q I 1 Mem (S.centerAt2 i))
    {C₁ C₂ : Set ↥(S.strictSubscheme i)}
    (h₁ : C₁ ∈ S.componentsInCenter i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.strictSubscheme i))
    (h₂' : C₂ ∉ S.componentsInCenter i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := hStageHyp2
  have hiso := exclude_pair_of_ideal_condition (V := V) hV hq
  have hCOneComponent := ((S.mem_componentsInCenter i C₁).1 h₁).1
  have hCOneSpec := ((S.mem_componentsInCenter i C₁).1 h₁).2
  have hClosedFirst : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ hCOneComponent
  have hClosedSecond : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, hGenericFirst⟩ := QuasiSober.sober hCOneComponent.1 hClosedFirst
  obtain ⟨ξ₂, hGenericSecond⟩ := QuasiSober.sober h₂.1 hClosedSecond
  have hImageClosed : IsClosed (⇑(S.strictInclusion i).base '' C₁) := hClosed4.isClosedMap _ hClosedFirst
  have hImageTwoClosed : IsClosed (⇑(S.strictInclusion i).base '' C₂) := hClosed4.isClosedMap _ hClosedSecond
  have hImageIrredFirst : IsIrreducible (⇑(S.strictInclusion i).base '' C₁) :=
    hCOneComponent.1.image _ hClosed4.continuous.continuousOn
  have hImageIrredSecond : IsIrreducible (⇑(S.strictInclusion i).base '' C₂) :=
    h₂.1.image _ hClosed4.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.strictInclusion i).base ξ₁) (⇑(S.strictInclusion i).base '' C₁) :=
    generic_point_image_closed_embedding hClosed4 hGenericFirst
  have hg2 : IsGenericPoint ((S.strictInclusion i).base ξ₂) (⇑(S.strictInclusion i).base '' C₂) :=
    generic_point_image_closed_embedding hClosed4 hGenericSecond
  obtain ⟨hGenericOne, hAgreeRight⟩ := hAgree C₁ hCOneComponent ξ₁ hGenericFirst hImageClosed
  obtain ⟨hAgreeLeft, hAgreeRight2⟩ := hAgree C₂ h₂ ξ₂ hGenericSecond hImageTwoClosed
  have hXiTwoNotMemSupport :
      ((S.strictInclusion i).base ξ₂) ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
    intro hContra
    apply h₂'
    rw [S.mem_componentsInCenter i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.stageScheme i) (S.centerAt2 i))).mp hContra⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.strictInclusion i).base '' C₁, ⇑(S.strictInclusion i).base '' C₂,
      (S.strictInclusion i).base ξ₁, (S.strictInclusion i).base ξ₂, (S.strictInclusion i).base x,
      hImageClosed, hImageTwoClosed, hImageIrredFirst, hImageIrredSecond, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl hCOneSpec hXiTwoNotMemSupport (hmem C₁ hCOneComponent ξ₁ hGenericFirst) (hmem C₂ h₂ ξ₂ hGenericSecond) hGenericOne hAgreeRight
    ((one_le_order_at_iff_mem_support I ((S.strictInclusion i).base ξ₂)).1 (le_of_eq hAgreeRight2.symm))

theorem is_open_components_in_center_union
    {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (S : EmbeddedSequenceData k Y hDimY) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i)]
    (I : (S.stageScheme i).IdealSheafData) (Mem : Set ↥(S.stageScheme i))
    (hClosed4 : Topology.IsClosedEmbedding ⇑(S.strictInclusion i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.strictSubscheme i),
      ∀ ξ : ↥(S.strictSubscheme i), IsGenericPoint ξ C → ((S.strictInclusion i).base ξ) ∉ Mem)
    (hAgree : ∀ C ∈ irreducibleComponents ↥(S.strictSubscheme i),
      ∀ ξ : ↥(S.strictSubscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.strictInclusion i).base '' C),
        IdealsAgreeNear I (V (S.stageScheme i) ⟨⇑(S.strictInclusion i).base '' C, hC⟩) ((S.strictInclusion i).base ξ) ∧
          orderAt I ((S.strictInclusion i).base ξ) = 1)
    (hStageHyp2 : ∃ q : S.stageScheme i ⟶ Spec (CommRingCat.of k),
      CenterCondition (S.stageScheme i) q I 1 Mem (S.centerAt2 i)) :
    IsOpen (S.componentsInCenterUnion i) := by
  rw [EmbeddedSequenceData.componentsInCenterUnion_eq]
  exact is_open_sUnion_of_disjoint_components _
    (fun C₁ hC₁ C₂ hC₂ hDistinct10 =>
      disjoint_of_in_center_of_not_in_center hV S i I Mem hClosed4 hmem hAgree hStageHyp2 hC₁ hC₂ hDistinct10)

theorem principalization_components_disjoint
    {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    (hind : ComponentSeparationHypotheses V (principalizationAlgorithm hres hRadical8))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ)
    (hi : i < (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).length3)
    {C₁ C₂ : Set ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme i)}
    (h₁ : C₁ ∈ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).componentsInCenter i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).strictSubscheme i))
    (h₂' : C₂ ∉ (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)).componentsInCenter i) :
    Disjoint C₁ C₂ := by
  have := hind.strict_subscheme_noetherian_space k Y hDimY D i (le_of_lt hi)
  have hspec := (InductiveBuilder.iterateSucc_data_certified (resolutionComponents hres) hB
      (schemeDimNat D.ambient2)).cert
      (initialProblem k D.ambient2 D.ambientStructureMap (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (initialProblem_isStandard k D.ambient2 D.ambientStructureMap
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.kernel_eq [] D.evalCompat)
      (le_of_eq (initialProblem_dim k D.ambient2 D.ambientStructureMap
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine disjoint_of_in_center_of_not_in_center hV
    (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)) i
    ((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).ideal i)
    (⋃ E ∈ (embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).boundary i,
      (E.support : Set ↥((embeddingPrincipalization k Y hDimY D (principalizationAlgorithm hres hRadical8)).obj2 i)))
    (hind.strict_inclusion_closed_embedding k Y hDimY D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.fieldSchemeProperty k Y hDimY D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.fieldSchemeCompat k Y hDimY D i (le_of_lt hi)

theorem embedded_component_separation
    {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    (hind : ComponentSeparationHypotheses V (principalizationAlgorithm hres hRadical8))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) :
    EmbeddedSequenceData.HasOpenComponentUnions (D.toEmbeddedData (principalizationAlgorithm hres hRadical8)) := by
  intro i hi
  have := hind.strict_subscheme_noetherian_space k Y hDimY D i (le_of_lt hi)
  rw [EmbeddedSequenceData.componentsInCenterUnion_eq]
  exact is_open_sUnion_of_disjoint_components _
    (fun C₁ hC₁ C₂ hC₂ hDistinct10 =>
      principalization_components_disjoint hV hres hB hRadical8 hind k Y hDimY D i hi hC₁ hC₂ hDistinct10)

theorem principalization_component_separation
    {V : ClosedSetIdealAssignment.{u}} (hV : ClosedSetIdealLaws V)
    (hres : BlowupRestrictionProperty.{u}) (hB : (resolutionComponents hres).IsValid)
    (hRadical8 : SmoothCenterRadical.{u})
    (hind : ComponentSeparationHypotheses V (principalizationAlgorithm hres hRadical8)) :
    InducesOpenComponentUnions (principalizationAlgorithm hres hRadical8) := by
  intro k _ _ Y hDimY _ _ _ _ D
  exact embedded_component_separation hV hres hB hRadical8 hind k Y hDimY D

end IdentityPullback

end SchemeGeometry

end
