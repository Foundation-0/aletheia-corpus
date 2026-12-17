/- Reading edition
Shows that principalization ideal supports lie in the strict transform or boundary and
that reduced closed immersions with equal images are isomorphic over the ambient scheme.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IrreducibleComponentsDisjointness
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.G.GenericPointsOfEmbeddedStrictTransforms
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem range_subscheme_inclusion_eq_support {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem mem_closed_of_mem_vanishing_support {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem vanishing_subscheme_iso_of_ker_le {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [range_subscheme_inclusion_eq_support, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have hBaseCompEq : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [hBaseCompEq y]; exact hy)⟩
  have hRangeUniv : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [hRangeUniv]; exact isClosed_univ)
  have hKerBot : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hRangeUniv, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hKerBot
  exact ⟨asIso ψ, hψ⟩

theorem reduced_closed_iso_of_range_eq {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have hSupportEq : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := vanishing_subscheme_iso_of_ker_le f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := vanishing_subscheme_iso_of_ker_le g (Scheme.Hom.ker f).support hB
    (by rw [← hSupportEq, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem embedding_ambient_levels_noetherian (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] :
    ∀ i ≤ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3,
      AlgebraicGeometry.IsNoetherian ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i) := by
  intro i hi
  have h := EmbeddedSequenceData.isNoetherian_level
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData i hi
  rw [AffineSpaceEmbedding.toEmbeddedData_stage] at h
  exact h

private theorem mem_support_of_le2 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (mem_order_locus_one_iff I x).mp
    (order_locus_antitone_ideal h 1 ((mem_order_locus_one_iff J x).mpr hx))

private theorem mem_support_mul_iff {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem mem_support_comap_iff {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [support_comap_eq_preimage] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [support_comap_eq_preimage]
      exact hx
    exact h

private theorem irreducible_subset_finite_closed_union {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro hsClosed hsub
      have hCover : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have hClosedHead : IsClosed (g a) := hsClosed a (List.mem_cons.mpr (Or.inl rfl))
      have hUClosed : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => hsClosed t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ hClosedHead hUClosed hCover with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, htSpec⟩ := ih (fun t ht => hsClosed t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), htSpec⟩

private theorem quasi_compact_strict_transform_map {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (strictTransformInclusion π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (strictTransformInclusion π Z J) := by
    rw [strict_transform_inclusion_eq]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((strictTransformInclusion π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem mem_strict_support_away_from_center {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (strictTransformInclusion π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (strictTransformIdeal π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [range_subscheme_inclusion_eq_support]
    exact (mem_support_comap_iff π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (mem_support_comap_iff π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ strictTransformOpen π Z J := by
    rw [strict_transform_open_eq]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(strictTransformOpen π Z J).ι.base := by
    have hRangeEq2 : Set.range ⇑(strictTransformOpen π Z J).ι.base
        = ((strictTransformOpen π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (strictTransformOpen π Z J).range_ι
    rw [hRangeEq2]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(strictTransformInclusion π Z J).base y' = x := by
    rw [strict_transform_inclusion_eq]
    show ⇑(J.comap π).subschemeι.base (⇑(strictTransformOpen π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((strictTransformIdeal π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [strict_transform_ideal_eq_ker, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def principalizationIdealAt {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) (j : ℕ) :
    (S.stageScheme j).IdealSheafData :=
  S.principalization2.ideal j

private theorem exceptional_mul_next_ideal_eq_comap {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) (j : ℕ)
    (hj : j < S.length3) :
    exceptionalIdeal (S.stepMap3 j) (S.centerAt2 j) * principalizationIdealAt S (j + 1)
      = (principalizationIdealAt S j).comap (S.stepMap3 j) :=
  S.principalization2.idealStep j hj

private theorem principalization_ideal_le_center {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) (j : ℕ)
    (hj : j < S.length3) : principalizationIdealAt S j ≤ S.centerAt2 j :=
  (ideal_contained_in_iff _ _).mp (S.principalization2.hIdealCenter j hj)

private theorem boundary_succ_eq_strict_append_exceptional {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) (j : ℕ)
    (hj : j < S.length3) :
    S.boundary2 (j + 1)
      = List.map (strictTransformIdeal (S.stepMap3 j) (S.centerAt2 j)) (S.boundary2 j)
        ++ [exceptionalIdeal (S.stepMap3 j) (S.centerAt2 j)] :=
  S.principalization2.boundaryStep j hj

private theorem mem_strict_range_iff_mem_support {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) (j : ℕ)
    (x : ↥(S.stageScheme j)) :
    x ∈ Set.range ⇑(S.strictInclusion j).base ↔ x ∈ (S.strictIdeal j).support := by
  have h : Set.range ⇑(S.strictInclusion j).base
      = (((S.strictIdeal j).support : TopologicalSpace.Closeds ↥(S.stageScheme j))
          : Set ↥(S.stageScheme j)) := by
    rw [S.strictInclusion_eq j]
    exact range_subscheme_inclusion_eq_support _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.strictInclusion j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.strictIdeal j).support : TopologicalSpace.Closeds ↥(S.stageScheme j))
        : Set ↥(S.stageScheme j)) := hx
    rw [← h] at h2
    exact h2

private theorem support_in_strict_or_boundary {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY)
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (hbase : ∀ x : ↥(S.stageScheme 0), x ∈ (principalizationIdealAt S 0).support →
      x ∈ Set.range ⇑(S.strictInclusion 0).base) :
    ∀ j ≤ S.length3, ∀ x : ↥(S.stageScheme j), x ∈ (principalizationIdealAt S j).support →
      x ∈ Set.range ⇑(S.strictInclusion j).base ∨ ∃ E ∈ S.boundary2 j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have hjLt : j < S.length3 := hj
      have hNoetherianSucc : AlgebraicGeometry.IsNoetherian (S.stageScheme (j + 1)) := hN (j + 1) hj
      have hSpaceNoetherian : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (j + 1)) := inferInstance
      have hxp : x ∈ (exceptionalIdeal (S.stepMap3 j) (S.centerAt2 j)
          * principalizationIdealAt S (j + 1)).support :=
        (mem_support_mul_iff (exceptionalIdeal (S.stepMap3 j) (S.centerAt2 j))
          (principalizationIdealAt S (j + 1)) x).mpr (Or.inr hx)
      rw [exceptional_mul_next_ideal_eq_comap S j hjLt] at hxp
      have hx1 : ⇑(S.stepMap3 j).base x ∈ (principalizationIdealAt S j).support :=
        (mem_support_comap_iff (S.stepMap3 j) (principalizationIdealAt S j) x).mp hxp
      by_cases hxMem19 : x ∈ (exceptionalIdeal (S.stepMap3 j) (S.centerAt2 j)).support
      · have hMem17 : exceptionalIdeal (S.stepMap3 j) (S.centerAt2 j) ∈ S.boundary2 (j + 1) := by
          rw [boundary_succ_eq_strict_append_exceptional S j hjLt]
          simp
        exact Or.inr ⟨_, hMem17, hxMem19⟩
      · have hnc : ⇑(S.stepMap3 j).base x ∉ (S.centerAt2 j).support := by
          intro hc
          apply hxMem19
          have hxComap : x ∈ ((S.centerAt2 j).comap (S.stepMap3 j)).support :=
            (mem_support_comap_iff (S.stepMap3 j) (S.centerAt2 j) x).mpr hc
          rw [exceptional_ideal_eq_comap]
          exact hxComap
        rcases ih (le_of_lt hjLt) (⇑(S.stepMap3 j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.stepMap3 j).base x ∈ (S.strictIdeal j).support :=
            (mem_strict_range_iff_mem_support S j _).mp hA
          have h2 := mem_strict_support_away_from_center (S.stepMap3 j) (S.centerAt2 j)
            (S.strictIdeal j)
            (quasi_compact_strict_transform_map (S.stepMap3 j) (S.centerAt2 j)
              (S.strictIdeal j)) x h1 hnc
          refine (mem_strict_range_iff_mem_support S (j + 1) x).mpr ?_
          rw [S.strict_ideal_succ_eq_transform j]
          exact h2
        · have hMem17 : strictTransformIdeal (S.stepMap3 j) (S.centerAt2 j) E
              ∈ S.boundary2 (j + 1) := by
            rw [boundary_succ_eq_strict_append_exceptional S j hjLt]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have hTransversal := mem_strict_support_away_from_center (S.stepMap3 j) (S.centerAt2 j) E
            (quasi_compact_strict_transform_map (S.stepMap3 j) (S.centerAt2 j) E) x hxE hnc
          exact Or.inr ⟨_, hMem17, hTransversal⟩

private theorem component_condition_of_support_bound {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY)
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (hsupp : ∀ j ≤ S.length3, ∀ x : ↥(S.stageScheme j), x ∈ (principalizationIdealAt S j).support →
      x ∈ Set.range ⇑(S.strictInclusion j).base ∨ ∃ E ∈ S.boundary2 j, x ∈ E.support)
    (hMarkedAdmissible : ∀ j ≤ S.length3, ∀ C ∈ irreducibleComponents ↥(S.strictSubscheme j), ∀ E ∈ S.boundary2 j,
      ¬ (⇑(S.strictInclusion j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.stageScheme j)) : Set ↥(S.stageScheme j)))) :
    S.DroppedClopenInCenter := by
  intro i hi
  have hLevelNoeth : AlgebraicGeometry.IsNoetherian (S.stageScheme i) := hN i hi.le
  have hNoethSpace : TopologicalSpace.NoetherianSpace ↥(S.stageScheme i) := inferInstance
  have hStrictNoeth : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) :=
    S.noetherianSpace_strictSubscheme i hNoethSpace
  have hCenterSmooth : AlgebraicGeometry.Smooth
      ((S.centerAt2 i).subschemeι ≫ S.levelStructureMap i) := S.principalization2.center_smooth i hi
  have hCenterReduced : AlgebraicGeometry.IsReduced (S.centerAt2 i).subscheme :=
    reduced_of_smooth_map ((S.centerAt2 i).subschemeι ≫ S.levelStructureMap i) hCenterSmooth
  have hNoetherianSpace2 : TopologicalSpace.NoetherianSpace ↥(S.centerAt2 i).subscheme := inferInstance
  have hRangeStrict : Set.range ⇑(S.strictInclusion i).base
      = (((S.strictIdeal i).support : TopologicalSpace.Closeds ↥(S.stageScheme i))
          : Set ↥(S.stageScheme i)) := by
    rw [S.strictInclusion_eq i]
    exact range_subscheme_inclusion_eq_support _
  have hRangeCenter : Set.range ⇑((S.centerAt2 i).subschemeι).base
      = (((S.centerAt2 i).support : TopologicalSpace.Closeds ↥(S.stageScheme i))
          : Set ↥(S.stageScheme i)) :=
    range_subscheme_inclusion_eq_support _
  have hdom : ∀ x : ↥(S.centerAt2 i).subscheme,
      IsDomain (((S.centerAt2 i).subscheme).presheaf.stalk x) := fun x =>
    domain_stalk_of_smooth_map ((S.centerAt2 i).subschemeι ≫ S.levelStructureMap i) hCenterSmooth x
  have hImageSubset : ⇑(S.strictInclusion i).base '' S.componentsInCenterUnion i
      ⊆ Set.range ⇑((S.centerAt2 i).subschemeι).base := by
    rw [hRangeCenter]
    exact S.image_components_subset_center i
  have hUnionClosed : IsClosed (Set.range ⇑(S.strictInclusion i).base ∪
      ⋃ E ∈ S.boundary2 i,
        ((E.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i))) := by
    refine IsClosed.union ?_ ?_
    · rw [hRangeStrict]
      exact ((S.strictIdeal i).support).2
    · exact Set.Finite.isClosed_biUnion (S.boundary2 i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.componentsInCenter i,
      ⇑((S.centerAt2 i).subschemeι).base ⁻¹' (⇑(S.strictInclusion i).base '' C)
        ∈ irreducibleComponents ↥(S.centerAt2 i).subscheme := by
    intro C hC
    obtain ⟨hCComp, hCSubset⟩ := (S.mem_componentsInCenter i C).mp hC
    have hImageIrred : IsIrreducible (⇑(S.strictInclusion i).base '' C) :=
      hCComp.1.image _ ((S.strictInclusion i).continuous).continuousOn
    have hImageSubsetRange : ⇑(S.strictInclusion i).base '' C
        ⊆ Set.range ⇑((S.centerAt2 i).subschemeι).base := by
      rw [hRangeCenter]
      exact hCSubset
    refine ⟨irreducible_preimage_of_embedding
      ((S.centerAt2 i).subschemeι.isEmbedding) hImageIrred hImageSubsetRange, ?_⟩
    intro s hs hKs
    have hImagePreimage : ⇑((S.centerAt2 i).subschemeι).base ''
        (⇑((S.centerAt2 i).subschemeι).base ⁻¹' (⇑(S.strictInclusion i).base '' C))
        = ⇑(S.strictInclusion i).base '' C := Set.image_preimage_eq_of_subset hImageSubsetRange
    have hClosureIrred : IsIrreducible (closure (⇑((S.centerAt2 i).subschemeι).base '' s)) :=
      (hs.image _ (((S.centerAt2 i).subschemeι).continuous).continuousOn).closure
    have hImageSubsetClosure : ⇑(S.strictInclusion i).base '' C
        ⊆ closure (⇑((S.centerAt2 i).subschemeι).base '' s) := by
      rw [← hImagePreimage]
      exact (Set.image_mono hKs).trans subset_closure
    have hSubschemeImage : ⇑((S.centerAt2 i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.strictInclusion i).base ∪
          ⋃ E ∈ S.boundary2 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.centerAt2 i).subschemeι).base w ∈ (S.centerAt2 i).support := by
        have h0 : ⇑((S.centerAt2 i).subschemeι).base w
            ∈ (((S.centerAt2 i).support : TopologicalSpace.Closeds ↥(S.stageScheme i))
                : Set ↥(S.stageScheme i)) := by
          rw [← hRangeCenter]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.centerAt2 i).subschemeι).base w ∈ (principalizationIdealAt S i).support :=
        mem_support_of_le2 (principalization_ideal_le_center S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have hClosureEq : closure (⇑((S.centerAt2 i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.strictInclusion i).base ∪
          ⋃ E ∈ S.boundary2 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i)) :=
      (IsClosed.closure_subset_iff hUnionClosed).mpr hSubschemeImage
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hClosureIrred.2 _ _
        (by rw [hRangeStrict]; exact ((S.strictIdeal i).support).2)
        (Set.Finite.isClosed_biUnion (S.boundary2 i).finite_toSet (fun E _ => (E.support).2))
        hClosureEq with hCase17 | hCase17
    · have hG := hCComp.2
        (irreducible_preimage_of_embedding ((S.strictInclusion i).isEmbedding) hClosureIrred hCase17)
        (fun z hz => hImageSubsetClosure (Set.mem_image_of_mem _ hz))
      have hClosureEq2 : closure (⇑((S.centerAt2 i).subschemeι).base '' s)
          ⊆ ⇑(S.strictInclusion i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset hCase17]
        exact Set.image_mono hG
      intro z hz
      exact hClosureEq2 (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := irreducible_subset_finite_closed_union hClosureIrred
        (fun E : (S.stageScheme i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i)))
        (S.boundary2 i) (fun E _ => (E.support).2) hCase17
      exact ((hMarkedAdmissible i hi.le C hCComp E hE) (hImageSubsetClosure.trans hFE)).elim
  have hSubschemePreimage : ⇑((S.centerAt2 i).subschemeι).base ⁻¹'
      (⇑(S.strictInclusion i).base '' S.componentsInCenterUnion i)
      = ⋃₀ ((fun C : Set ↥(S.strictSubscheme i) =>
          ⇑((S.centerAt2 i).subschemeι).base ⁻¹' (⇑(S.strictInclusion i).base '' C))
            '' S.componentsInCenter i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.componentsInCenterUnion_eq i] at hw
      obtain ⟨C, hC, hwClosure⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, hwClosure, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, hwClosure, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.componentsInCenterUnion_eq i]
      exact ⟨C, hC, hwClosure⟩
  have hOpen4 : IsOpen (⇑((S.centerAt2 i).subschemeι).base ⁻¹'
      (⇑(S.strictInclusion i).base '' S.componentsInCenterUnion i)) := by
    rw [hSubschemePreimage]
    refine is_open_sUnion_of_disjoint_components _ ?_
    · intro hPre hImageMem W hW hReduce5
      obtain ⟨C, hC, rfl⟩ := hImageMem
      rw [Set.disjoint_left]
      intro z hzMem hz2
      have hComponentSpec5 := components_eq_of_common_point _ hdom (hcomp C hC) hW hzMem hz2
      refine hReduce5 ?_
      rw [← hComponentSpec5]
      exact ⟨C, hC, rfl⟩
  have hClosedEmbedding2 : Topology.IsClosedEmbedding ⇑(S.strictInclusion i).base := by
    refine ⟨(S.strictInclusion i).isEmbedding, ?_⟩
    rw [hRangeStrict]
    exact ((S.strictIdeal i).support).2
  have hPreimageClosed : IsClosed (⇑((S.centerAt2 i).subschemeι).base ⁻¹'
      (⇑(S.strictInclusion i).base '' S.componentsInCenterUnion i)) :=
    (hClosedEmbedding2.isClosedMap _ (S.isClosed_componentsInCenterUnion i)).preimage
      ((S.centerAt2 i).subschemeι).continuous
  obtain ⟨U, hOpenSetSpec⟩ : ∃ U : ((S.centerAt2 i).subscheme).Opens,
      (U : Set ↥(S.centerAt2 i).subscheme)
        = ⇑((S.centerAt2 i).subschemeι).base ⁻¹'
          (⇑(S.strictInclusion i).base '' S.componentsInCenterUnion i) :=
    ⟨⟨_, hOpen4⟩, rfl⟩
  have hUClosed : IsClosed ((U : Set ↥(S.centerAt2 i).subscheme)) := by
    rw [hOpenSetSpec]
    exact hPreimageClosed
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.isClosedImmersion_of_closed U hUClosed
  have : AlgebraicGeometry.IsReduced (S.droppedIdeal i).subscheme := by
    rw [S.droppedIdeal_eq i]
    exact Scheme.IdealSheafData.vanishing_ideal_subscheme_reduced _ _
  have hRangeEq4 : Set.range ⇑(S.droppedInclusion i).base = S.componentsInCenterUnion i := by
    have h1 : Set.range ⇑(S.droppedInclusion i).base
        = (((S.droppedIdeal i).support : TopologicalSpace.Closeds ↥(S.strictSubscheme i))
            : Set ↥(S.strictSubscheme i)) := range_subscheme_inclusion_eq_support _
    rw [h1, S.droppedIdeal_eq i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.droppedClosed_eq_union i]
  have hrf : Set.range ⇑(S.droppedInclusion i ≫ S.strictInclusion i).base
      = ⇑(S.strictInclusion i).base '' S.componentsInCenterUnion i := by
    rw [Scheme.Hom.range_comp_base, hRangeEq4]
  have hRangeU : Set.range ⇑U.ι.base = (U : Set ↥(S.centerAt2 i).subscheme) := U.range_ι
  have hRangeComp : Set.range ⇑(U.ι ≫ (S.centerAt2 i).subschemeι).base
      = ⇑(S.strictInclusion i).base '' S.componentsInCenterUnion i := by
    rw [Scheme.Hom.range_comp_base, hRangeU, hOpenSetSpec]
    exact Set.image_preimage_eq_of_subset hImageSubset
  obtain ⟨e, he⟩ := reduced_closed_iso_of_range_eq (S.droppedInclusion i ≫ S.strictInclusion i)
    (U.ι ≫ (S.centerAt2 i).subschemeι) (hrf.trans hRangeComp.symm)
  exact ⟨U, hUClosed, e, he⟩

private theorem embedding_component_condition (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] :
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedClopenInCenter := by
  have hN := embedding_ambient_levels_noetherian A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY
  have hRangeClosed :
      IsClosed (Set.range ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion 0).base) := by
    rw [(AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion_eq 0, range_subscheme_inclusion_eq_support]
    exact (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictIdeal 0).support).2
  have heq : principalizationIdealAt (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion 0).base, hRangeClosed⟩ :
          TopologicalSpace.Closeds ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme 0)) :=
    IdentityPullback.initial_ideal_eq_vanishing_ideal
      (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A hRangeClosed
  have hbase : ∀ x : ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme 0),
      x ∈ (principalizationIdealAt (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) 0).support →
        x ∈ Set.range ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion 0).base := by
    intro x hx
    rw [heq] at hx
    exact mem_closed_of_mem_vanishing_support _ x hx
  refine component_condition_of_support_bound _ hN (support_in_strict_or_boundary _ hN hbase) ?_
  intro j hj C hC E hE
  exact IdentityPullback.component_not_subset_boundary
    (affineEmbeddingDatum hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) A j hj C hC E hE

theorem principalization_embedding_condition (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgDroppedSmooth A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _ i hi
  obtain ⟨T, hTSpec, e, he⟩ := embedding_component_condition A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i hi
  have hCenterSmooth2 : AlgebraicGeometry.Smooth
      (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).centerAt2 i).subschemeι
        ≫ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).levelStructureMap i) :=
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).principalization2.center_smooth i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.isClosedImmersion_of_closed T hTSpec
  have key := congrArg
    (fun m => m ≫ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).levelStructureMap i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem principalization_embedding_consequence (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    AlgDroppedClopenInCenter A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _
  exact embedding_component_condition A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY

end SchemeGeometry

end
