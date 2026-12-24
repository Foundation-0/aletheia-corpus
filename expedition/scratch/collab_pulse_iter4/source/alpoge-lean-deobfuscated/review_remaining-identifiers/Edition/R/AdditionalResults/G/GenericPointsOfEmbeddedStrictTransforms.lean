/- Reading edition
Tracks generic points through embedded blowup sequences to prove boundary avoidance, local
agreement with component vanishing ideals, and order one at those points.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.V.VanishingIdealsAndLocalNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.S.SeparationOfComponentsInBlowupCenters
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.S.StrictTransformGenericPointsAvoidCenters
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem comp_base_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace EmbeddedSequenceData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

def AvoidsCenters (S : EmbeddedSequenceData k Y hDimY) : ∀ (i : ℕ), ↥(S.stageScheme i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.stepMap3 i).base x ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) ∧
        AvoidsCenters S i ((S.stepMap3 i).base x)

@[simp] theorem avoids_centers_zero (S : EmbeddedSequenceData k Y hDimY) (x : ↥(S.stageScheme 0)) : S.AvoidsCenters 0 x := trivial

@[simp] theorem avoids_centers_succ_iff (S : EmbeddedSequenceData k Y hDimY) (i : ℕ) (x : ↥(S.stageScheme (i + 1))) :
    S.AvoidsCenters (i + 1) x ↔
      ((S.stepMap3 i).base x ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) ∧
        S.AvoidsCenters i ((S.stepMap3 i).base x)) :=
  Iff.rfl

private theorem generic_avoids_centers_induction [AlgebraicGeometry.IsReduced Y]
    (S : EmbeddedSequenceData k Y hDimY)
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) :
    ∀ (i : ℕ), i ≤ S.length3 → ∀ C : Set ↥(S.strictSubscheme i),
      C ∈ irreducibleComponents ↥(S.strictSubscheme i) →
      ∀ ξ : ↥(S.strictSubscheme i), IsGenericPoint ξ C →
      S.AvoidsCenters i ((S.strictInclusion i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.avoids_centers_zero _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.length3 := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', hClosureEq3, hfr⟩ := S.strict_step_generic_point_image hN i hi' C hC ξ hξ
    have key : (S.strictInclusion i).base ((S.strictStep i).base ξ)
        = (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base ξ) := by
      have h : (S.strictStep i ≫ S.strictInclusion i).base ξ
          = (S.strictInclusion (i + 1) ≫ S.stepMap3 i).base ξ := by
        rw [S.strictStep_comm i]
      simpa using h
    refine (S.avoids_centers_succ_iff i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.generic_point_avoids_center i C' hC' hfr _ hClosureEq3
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ hClosureEq3

theorem strict_generic_avoids_centers [AlgebraicGeometry.IsReduced Y] (S : EmbeddedSequenceData k Y hDimY)
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (i : ℕ) (hi : i ≤ S.length3)
    (C : Set ↥(S.strictSubscheme i)) (hC : C ∈ irreducibleComponents ↥(S.strictSubscheme i))
    (ξ : ↥(S.strictSubscheme i)) (hξ : IsGenericPoint ξ C) :
    S.AvoidsCenters i ((S.strictInclusion i).base ξ) :=
  generic_avoids_centers_induction S hN i hi C hC ξ hξ

theorem open_immersion_step_off_center (S : EmbeddedSequenceData k Y hDimY) (i : ℕ) (hi : i < S.length3)
    (U : (S.stageScheme (i + 1)).Opens)
    (hU : (U : Set ↥(S.stageScheme (i + 1))) ⊆
      ⇑(S.stepMap3 i).base ⁻¹' ((S.centerComplement i : (S.stageScheme i).Opens) : Set ↥(S.stageScheme i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.stepMap3 i) := by
  have : CategoryTheory.IsIso (S.stepMap3 i ∣_ S.centerComplement i) :=
    S.is_iso_step_on_center_complement i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.stepMap3 i ∣_ S.centerComplement i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.stepMap3 i).base).obj (S.centerComplement i) := by
    intro x hx
    exact hU hx
  have key : (S.stageScheme (i + 1)).homOfLE hle ≫
      ((S.stepMap3 i ∣_ S.centerComplement i) ≫ (S.centerComplement i).ι) = U.ι ≫ S.stepMap3 i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem step_mem_image_of_generic_map (S : EmbeddedSequenceData k Y hDimY) (i : ℕ)
    (C : Set ↥(S.strictSubscheme (i + 1))) (η : ↥(S.strictSubscheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.strictSubscheme i)) (hClosureEq3 : IsGenericPoint ((S.strictStep i).base η) C')
    (x : ↥(S.stageScheme (i + 1))) (hx : x ∈ ⇑(S.strictInclusion (i + 1)).base '' C) :
    (S.stepMap3 i).base x ∈ ⇑(S.strictInclusion i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.strictStep i).base := (S.strictStep i).base.hom.continuous
  have hClosureEta : closure ({η} : Set ↥(S.strictSubscheme (i + 1))) = C := hη
  have hClosureStep : closure ({(S.strictStep i).base η} : Set ↥(S.strictSubscheme i)) = C' := hClosureEq3
  have hclosed : IsClosed (⇑(S.strictStep i).base ⁻¹' C') := by
    rw [← hClosureStep]
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.strictStep i).base ⁻¹' C' := by
    rw [← hClosureEta]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← hClosureStep]
    exact subset_closure rfl
  refine ⟨(S.strictStep i).base c, hsub hc, ?_⟩
  have key : ((S.strictStep i) ≫ (S.strictInclusion i)).base c
      = ((S.strictInclusion (i + 1)) ≫ (S.stepMap3 i)).base c := by
    rw [S.strictStep_comm i]
  simpa using key

private theorem closure_lift_of_open_embedding {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (hOpenEmb : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [comp_base_apply V.ι π (⟨x, hx⟩ : ↥V), comp_base_apply V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := hOpenEmb.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem mem_image_of_step_mem_off_center [AlgebraicGeometry.IsReduced Y]
    (S : EmbeddedSequenceData k Y hDimY) (i : ℕ) (hi : i < S.length3)
    (C : Set ↥(S.strictSubscheme (i + 1))) (η : ↥(S.strictSubscheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.strictSubscheme i)) (hClosureEq3 : IsGenericPoint ((S.strictStep i).base η) C')
    (x : ↥(S.stageScheme (i + 1)))
    (hx : (S.stepMap3 i).base x ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)))
    (hmem : (S.stepMap3 i).base x ∈ ⇑(S.strictInclusion i).base '' C') :
    x ∈ ⇑(S.strictInclusion (i + 1)).base '' C := by
  have hGenericIncl : IsGenericPoint ((S.strictInclusion (i + 1)).base η) (⇑(S.strictInclusion (i + 1)).base '' C) :=
    SchemeGeometry.generic_point_image_closed_embedding (S.strict_inclusion_closed_embedding (i + 1)) hη
  have hImageGenericPoint : IsGenericPoint ((S.strictInclusion i).base ((S.strictStep i).base η))
      (⇑(S.strictInclusion i).base '' C') :=
    SchemeGeometry.generic_point_image_closed_embedding (S.strict_inclusion_closed_embedding i) hClosureEq3
  have hClosureIncl : closure ({(S.strictInclusion (i + 1)).base η} : Set ↥(S.stageScheme (i + 1)))
      = ⇑(S.strictInclusion (i + 1)).base '' C := hGenericIncl
  have hClosureInclStep : closure ({(S.strictInclusion i).base ((S.strictStep i).base η)} : Set ↥(S.stageScheme i))
      = ⇑(S.strictInclusion i).base '' C' := hImageGenericPoint
  have key : (S.strictInclusion i).base ((S.strictStep i).base η)
      = (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base η) := by
    have h : (S.strictStep i ≫ S.strictInclusion i).base η
        = (S.strictInclusion (i + 1) ≫ S.stepMap3 i).base η := by
      rw [S.strictStep_comm i]
    simpa using h
  have hxClosure : (S.stepMap3 i).base x ∈
      closure ({(S.stepMap3 i).base ((S.strictInclusion (i + 1)).base η)} : Set ↥(S.stageScheme i)) := by
    rw [← key, hClosureInclStep]
    exact hmem
  have hy₀ : (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base η) ∉
      ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
    intro hMem
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr hMem)
      ((S.centerAt2 i).support).2 hxClosure)
  obtain ⟨V, hVEq⟩ : ∃ V : (S.stageScheme (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.stepMap3 i).base).obj (S.centerComplement i) := ⟨_, rfl⟩
  have hVSubset : (V : Set ↥(S.stageScheme (i + 1))) ⊆
      ⇑(S.stepMap3 i).base ⁻¹'
        ((S.centerComplement i : (S.stageScheme i).Opens) : Set ↥(S.stageScheme i)) := by
    rw [hVEq]
    intro y hy
    exact hy
  have hOpenImm : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.stepMap3 i) :=
    S.open_immersion_step_off_center i hi V hVSubset
  have hxV : x ∈ V := by
    rw [hVEq]
    exact hx
  have hyV : (S.strictInclusion (i + 1)).base η ∈ V := by
    rw [hVEq]
    exact hy₀
  have hLocalAux := closure_lift_of_open_embedding (S.stepMap3 i) V
    (V.ι ≫ S.stepMap3 i).isOpenEmbedding hxV hyV hxClosure
  rw [← hClosureIncl]
  exact hLocalAux

theorem step_mem_image_iff_off_center [AlgebraicGeometry.IsReduced Y]
    (S : EmbeddedSequenceData k Y hDimY)
    (hNoetherian9 : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (i : ℕ) (hi : i < S.length3)
    (C : Set ↥(S.strictSubscheme (i + 1))) (η : ↥(S.strictSubscheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.strictSubscheme i)) (hClosureEq3 : IsGenericPoint ((S.strictStep i).base η) C')
    (x : ↥(S.stageScheme (i + 1)))
    (hx : (S.stepMap3 i).base x ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) :
    ((S.stepMap3 i).base x ∈ ⇑(S.strictInclusion i).base '' C') ↔ (x ∈ ⇑(S.strictInclusion (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact mem_image_of_step_mem_off_center S i hi C η hη C' hClosureEq3 x hx hmem
  · intro hxC
    exact step_mem_image_of_generic_map S i C η hη C' hClosureEq3 x hxC

end EmbeddedSequenceData

namespace IdentityPullback

theorem map_mem_support_of_mem_comap {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [SchemeGeometry.support_comap_eq_preimage] at hx
  exact hx

def closedSetVanishingIdeal : ClosedSetIdealAssignment.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem preimage_eq_of_inter_open_eq {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem vanishing_ideal_eq_on_affine_open {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (preimage_eq_of_inter_open_eq h (fun a => (V.2.fromSpec).base a) hg)

theorem vanishing_ideals_agree_near {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    IdealsAgreeNear (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (ideals_agree_near_iff _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine vanishing_ideal_eq_on_affine_open Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem comap_eq_comap_mul_of_left_top {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have hTop : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [hTop, ← Ideal.one_eq_top, one_mul]

theorem restrict_factor_eq_comap {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine comap_eq_comap_mul_of_left_top _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  [AlgebraicGeometry.QuasiCompact hDimY]

omit [AlgebraicGeometry.QuasiCompact hDimY] in
theorem embedded_models_noetherian (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    ∀ i ≤ (D.toEmbeddedData A).length3,
      AlgebraicGeometry.IsNoetherian ((D.toEmbeddedData A).stageScheme i) :=
  fun i hi => (D.toEmbeddedData A).isNoetherian_level i hi

private theorem boundary_meets_center_induction (D : EmbeddingDatum k Y hDimY)
    (A : PrincipalizationAlgorithm.{u}) :
    ∀ (i : ℕ), i ≤ (D.toEmbeddedData A).length3 →
      ∀ E : ((embeddingPrincipalization k Y hDimY D A).obj2 i).IdealSheafData,
        E ∈ (embeddingPrincipalization k Y hDimY D A).boundary i →
        ∀ x : ↥((D.toEmbeddedData A).stageScheme i),
          x ∈ (E.support : Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 i)) →
          ¬ (D.toEmbeddedData A).AvoidsCenters i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx hClosed4
      rw [(embeddingPrincipalization k Y hDimY D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx hClosed4
      have hilt : i < (embeddingPrincipalization k Y hDimY D A).length := hi
      rw [(embeddingPrincipalization k Y hDimY D A).boundary_succ i hilt, List.mem_append] at hE
      have hSupportIff := ((D.toEmbeddedData A).avoids_centers_succ_iff i x).mp hClosed4
      rcases hE with hE | hE
      · obtain ⟨E', hEMem, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((embeddingPrincipalization k Y hDimY D A).stepMap2 i)).support :
            Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (SchemeGeometry.comap_le_strict_transform_ideal
              ((embeddingPrincipalization k Y hDimY D A).stepMap2 i)
              ((embeddingPrincipalization k Y hDimY D A).center i) E') hx
        have hMembership2 : ((embeddingPrincipalization k Y hDimY D A).stepMap2 i).base x ∈
            (E'.support : Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 i)) :=
          map_mem_support_of_mem_comap ((embeddingPrincipalization k Y hDimY D A).stepMap2 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hEMem _ hMembership2 hSupportIff.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(embeddingPrincipalization k Y hDimY D A).exceptional_eq_comap i] at hx
        have hMembership2 : ((embeddingPrincipalization k Y hDimY D A).stepMap2 i).base x ∈
            (((embeddingPrincipalization k Y hDimY D A).center i).support :
              Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 i)) :=
          map_mem_support_of_mem_comap ((embeddingPrincipalization k Y hDimY D A).stepMap2 i)
            ((embeddingPrincipalization k Y hDimY D A).center i) x hx
        exact hSupportIff.1 hMembership2

theorem boundary_point_not_avoiding_centers (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u})
    (i : ℕ) (hi : i ≤ (D.toEmbeddedData A).length3)
    (E : ((embeddingPrincipalization k Y hDimY D A).obj2 i).IdealSheafData)
    (hE : E ∈ (embeddingPrincipalization k Y hDimY D A).boundary i)
    (x : ↥((D.toEmbeddedData A).stageScheme i))
    (hx : x ∈ (E.support : Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 i))) :
    ¬ (D.toEmbeddedData A).AvoidsCenters i x :=
  boundary_meets_center_induction D A i hi E hE x hx

private theorem ker_congr {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem comap_ker_iso_hom {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := ker_congr h2.symm
  rw [h3]
  exact SchemeGeometry.comap_ker_comp_open_immersion (j ≫ e.inv) e.hom

private theorem radical_ker_of_reduced_source {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have hRadical8 : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) hRadical8
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem radical_eq_of_eq_reduced_ker {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact radical_ker_of_reduced_source f

theorem initial_ideal_eq_vanishing_ideal [AlgebraicGeometry.IsReduced Y]
    (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u})
    (hClosed4 : IsClosed (Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base)) :
    (embeddingPrincipalization k Y hDimY D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base, hClosed4⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme 0)) := by
  have hB : (D.toEmbeddedData A).strictIdeal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embeddingPrincipalization k Y hDimY D A).isoZero.inv) :=
    EmbeddedSequenceData.strictIdeal_zero (D.toEmbeddedData A)
  have hA : (embeddingPrincipalization k Y hDimY D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embeddingPrincipalization k Y hDimY D A).isoZero.inv) := by
    rw [ControlledBlowupSequence.boundary5, SchemeGeometry.BlowupSequence2.stage_map_zero]
    exact comap_ker_iso_hom D.emb (embeddingPrincipalization k Y hDimY D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base, hClosed4⟩ :
      TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme 0))
      = ((D.toEmbeddedData A).strictIdeal 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.toEmbeddedData A).strictIdeal 0))
  have hRadical8 : ((D.toEmbeddedData A).strictIdeal 0).radical = (D.toEmbeddedData A).strictIdeal 0 :=
    radical_eq_of_eq_reduced_ker ((D.toEmbeddedData A).strictIdeal 0)
      (D.emb ≫ (embeddingPrincipalization k Y hDimY D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base, hClosed4⟩ :
        TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme 0))
      = (D.toEmbeddedData A).strictIdeal 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact hRadical8
  exact hA.trans (hB.symm.trans key.symm)

def GenericComponentIdealOrderOne (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme i),
  ∀ ξ : ↥((D.toEmbeddedData A).strictSubscheme i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.toEmbeddedData A).strictInclusion i).base '' C),
    IdealsAgreeNear ((embeddingPrincipalization k Y hDimY D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i)))
        (((D.toEmbeddedData A).strictInclusion i).base ξ) ∧
      orderAt ((embeddingPrincipalization k Y hDimY D A).ideal i)
        (((D.toEmbeddedData A).strictInclusion i).base ξ) = 1

private theorem generalization_eq_of_field_stalk {X : Scheme.{u}} (x : ↥X)
    (hField : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := hField.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem closure_component_of_no_generalization {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem iso_preserves_no_generalization {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← comp_base_apply e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← comp_base_apply e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem initial_ambient_stalk_not_field {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u})
    (ξ : ↥((D.toEmbeddedData A).strictSubscheme 0)) :
    ¬ IsField ↑(((D.toEmbeddedData A).stageScheme 0).presheaf.stalk
      (((D.toEmbeddedData A).strictInclusion 0).base ξ)) := by
  intro hField
  have hB : (D.toEmbeddedData A).strictIdeal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embeddingPrincipalization k Y hDimY D A).isoZero.inv) :=
    EmbeddedSequenceData.strictIdeal_zero (D.toEmbeddedData A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (embeddingPrincipalization k Y hDimY D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embeddingPrincipalization k Y hDimY D A).isoZero.inv) :=
    comap_ker_iso_hom D.emb (embeddingPrincipalization k Y hDimY D A).isoZero
  have hXiSupport : ((D.toEmbeddedData A).strictInclusion 0).base ξ ∈
      ((((D.toEmbeddedData A).strictIdeal 0).support) : Set ↥((D.toEmbeddedData A).stageScheme 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.toEmbeddedData A).strictIdeal 0)]
    exact ⟨ξ, rfl⟩
  have hz : (embeddingPrincipalization k Y hDimY D A).isoZero.hom.base
        (((D.toEmbeddedData A).strictInclusion 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.ambient2) := by
    refine map_mem_support_of_mem_comap (embeddingPrincipalization k Y hDimY D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact hXiSupport
  have hSpecializesImage : ∀ y, y ⤳ ((D.toEmbeddedData A).strictInclusion 0).base ξ
      → y = ((D.toEmbeddedData A).strictInclusion 0).base ξ :=
    fun y hy => generalization_eq_of_field_stalk _ hField y hy
  have hcomp := closure_component_of_no_generalization
    ((embeddingPrincipalization k Y hDimY D A).isoZero.hom.base (((D.toEmbeddedData A).strictInclusion 0).base ξ))
    (iso_preserves_no_generalization (embeddingPrincipalization k Y hDimY D A).isoZero
      (((D.toEmbeddedData A).strictInclusion 0).base ξ) hSpecializesImage)
  exact D.kernel_eq _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem generic_component_order_one_zero {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    GenericComponentIdealOrderOne D A 0 := by
  classical
  intro C hC ξ hξ hClosed29
  have : AlgebraicGeometry.IsLocallyNoetherian ((embeddingPrincipalization k Y hDimY D A).obj2 0) :=
    ((D.toEmbeddedData A).isNoetherian_level 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedData A).strictSubscheme 0) :=
    (D.toEmbeddedData A).strict_subscheme_noetherian_space (embedded_models_noetherian D A) 0
      (Nat.zero_le _)
  have hClosedImm := (D.toEmbeddedData A).strict_inclusion_closed_embedding 0
  have hRangeClosed : IsClosed (Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base) := hClosedImm.isClosed_range
  have hClosedAux := initial_ideal_eq_vanishing_ideal D A hRangeClosed
  set otherComps : Set ↥((D.toEmbeddedData A).stageScheme 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme 0) \ {C}),
      ⇑((D.toEmbeddedData A).strictInclusion 0).base '' C'' with hSetEq
  have hfin : (irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have hErrClosed : IsClosed otherComps := by
    rw [hSetEq]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      hClosedImm.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.toEmbeddedData A).strictInclusion 0).base ξ ∈ otherCompsᶜ := by
    intro hmem
    rw [hSetEq] at hmem
    obtain ⟨C'', hCMem, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, hzMem, hz⟩ := hxim
    have hzEq : z = ξ := hClosedImm.injective hz
    subst hzEq
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hzMem)
        (isClosed_of_mem_irreducibleComponents C'' hCMem.1)
    exact hCMem.2 (subset_antisymm (hC.2 hCMem.1.1 hsub) hsub)
  have hInterEq : (Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base) ∩ otherCompsᶜ
      = (⇑((D.toEmbeddedData A).strictInclusion 0).base '' C) ∩ otherCompsᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [hSetEq]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.toEmbeddedData A).strictInclusion 0).base ξ)
      (⇑((D.toEmbeddedData A).strictInclusion 0).base '' C) :=
    SchemeGeometry.generic_point_image_closed_embedding hClosedImm hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.toEmbeddedData A).strictInclusion 0).base))
      (⇑((D.toEmbeddedData A).strictInclusion 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ hClosedImm.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨hbIrreducible, hbMax⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.toEmbeddedData A).strictInclusion 0).base ⁻¹' b) :=
        SchemeGeometry.irreducible_preimage_of_embedding hClosedImm.isEmbedding hbIrreducible hbMax
      have hCPreimage : C ⊆ ⇑((D.toEmbeddedData A).strictInclusion 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre hCPreimage
      obtain ⟨z, rfl⟩ := hbMax hy
      exact ⟨z, hle hy, rfl⟩
  have hField := initial_ambient_stalk_not_field D A ξ
  refine ⟨?_, ?_⟩
  · rw [hClosedAux]
    exact vanishing_ideals_agree_near _ _ ⟨otherCompsᶜ, hErrClosed.isOpen_compl⟩ _ hxU hInterEq
  · rw [hClosedAux]
    exact SchemeGeometry.generic_order_one_of_not_field _ _ _ hmax hgen hField

private theorem generic_component_order_one_succ {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.toEmbeddedData A).length3) (ih : GenericComponentIdealOrderOne D A i) :
    GenericComponentIdealOrderOne D A (i + 1) := by
  classical
  intro C hC η hEtaGen hClosed29
  have hN := embedded_models_noetherian D A
  have hi' : i < (D.toEmbeddedData A).length3 := Nat.lt_of_succ_le hi
  have hilt : i < (embeddingPrincipalization k Y hDimY D A).length := hi'
  obtain ⟨C', hCPrimeMem, hClosureEq3, hfr⟩ :=
    (D.toEmbeddedData A).strict_step_generic_point_image hN i hi' C hC η hEtaGen
  have hImageClosed : IsClosed (⇑((D.toEmbeddedData A).strictInclusion i).base '' C') :=
    ((D.toEmbeddedData A).strict_inclusion_closed_embedding i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' hCPrimeMem)
  obtain ⟨hAgreeNear, hValEq⟩ := ih C' hCPrimeMem _ hClosureEq3 hImageClosed
  obtain ⟨V, hxV, hEqNear⟩ := (ideals_agree_near_iff _ _ _).mp hAgreeNear
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.toEmbeddedData A).stageScheme i).Opens, V' = V := ⟨V, rfl⟩
  have hEtaImage : ((D.toEmbeddedData A).strictInclusion i).base (((D.toEmbeddedData A).strictStep i).base η)
      = ((D.toEmbeddedData A).stepMap3 i).base (((D.toEmbeddedData A).strictInclusion (i + 1)).base η) := by
    have h : ((D.toEmbeddedData A).strictStep i ≫ (D.toEmbeddedData A).strictInclusion i).base η
        = ((D.toEmbeddedData A).strictInclusion (i + 1) ≫ (D.toEmbeddedData A).stepMap3 i).base η := by
      rw [(D.toEmbeddedData A).strictStep_comm i]
    simpa using h
  have hnot :=
    (D.toEmbeddedData A).generic_point_avoids_center i C' hCPrimeMem hfr _ hClosureEq3
  have hEtaImage2 : ((D.toEmbeddedData A).strictInclusion i).base (((D.toEmbeddedData A).strictStep i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have hComapEq : ((embeddingPrincipalization k Y hDimY D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C', hImageClosed⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i))).comap V'.ι := by
    rw [hV']; exact hEqNear
  obtain ⟨U, hUSpec⟩ : ∃ U : ((D.toEmbeddedData A).stageScheme (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.toEmbeddedData A).stepMap3 i).base).obj
        (V' ⊓ (D.toEmbeddedData A).centerComplement i) := ⟨_, rfl⟩
  have hUSubset : (U : Set ↥((D.toEmbeddedData A).stageScheme (i + 1))) ⊆
      ⇑((D.toEmbeddedData A).stepMap3 i).base ⁻¹'
        (((D.toEmbeddedData A).centerComplement i : ((D.toEmbeddedData A).stageScheme i).Opens) :
          Set ↥((D.toEmbeddedData A).stageScheme i)) := by
    rw [hUSpec]
    intro y hy
    exact hy.2
  have hNotMem : ∀ y : ↥U, ((D.toEmbeddedData A).stepMap3 i).base (U.ι.base y) ∉
      (((D.toEmbeddedData A).centerAt2 i).support :
        Set ↥((D.toEmbeddedData A).stageScheme i)) := by
    intro y
    exact hUSubset y.2
  have hxU : ((D.toEmbeddedData A).strictInclusion (i + 1)).base η ∈ U := by
    rw [hUSpec]
    have h1 : ((D.toEmbeddedData A).stepMap3 i).base
        (((D.toEmbeddedData A).strictInclusion (i + 1)).base η) ∈ V' := by
      rw [← hEtaImage]; exact hEtaImage2
    have h2 : ((D.toEmbeddedData A).stepMap3 i).base
        (((D.toEmbeddedData A).strictInclusion (i + 1)).base η)
        ∈ (D.toEmbeddedData A).centerComplement i := by
      rw [← hEtaImage]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) :=
    EmbeddedSequenceData.open_immersion_step_off_center (D.toEmbeddedData A) i hi' U hUSubset
  have hComapTop : ((embeddingPrincipalization k Y hDimY D A).exceptionalIdeal2 i).comap U.ι = ⊤ := by
    refine SchemeGeometry.comap_eq_top_of_disjoint_support _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(embeddingPrincipalization k Y hDimY D A).exceptional_eq_comap i] at hmem
    exact absurd (map_mem_support_of_mem_comap
      ((embeddingPrincipalization k Y hDimY D A).stepMap2 i) _ y hmem) (hUSubset hy)
  have hSuccComap : ((embeddingPrincipalization k Y hDimY D A).ideal (i + 1)).comap U.ι
      = ((embeddingPrincipalization k Y hDimY D A).ideal i).comap
          (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) :=
    restrict_factor_eq_comap _ U _ _ _
      ((embeddingPrincipalization k Y hDimY D A).idealStep i hilt) hComapTop
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.toEmbeddedData A).stepMap3 i).base).obj V' := by
    rw [hUSpec]
    intro y hy
    exact hy.1
  have hStepComap : ((embeddingPrincipalization k Y hDimY D A).ideal i).comap
        (U.ι ≫ (D.toEmbeddedData A).stepMap3 i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C', hImageClosed⟩ :
            TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i))).comap
          (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_of_eq_on_open
      ((D.toEmbeddedData A).stepMap3 i) V' U hle _ _ hComapEq
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C', hImageClosed⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme i))).comap
        (U.ι ≫ (D.toEmbeddedData A).stepMap3 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (SchemeGeometry.closedPreimage U.ι
            (⟨⇑((D.toEmbeddedData A).strictInclusion (i + 1)).base '' C, hClosed29⟩ :
              TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme (i + 1)))) := by
    refine SchemeGeometry.vanishing_ideal_comap_of_preimage_eq
      (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) _ _ ?_
    ext y
    have hcb := comp_base_apply U.ι ((D.toEmbeddedData A).stepMap3 i) y
    have hiff := EmbeddedSequenceData.step_mem_image_iff_off_center
      (D.toEmbeddedData A) hN i hi' C η hEtaGen C' hClosureEq3 (U.ι.base y) (hNotMem y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.toEmbeddedData A).strictInclusion (i + 1)).base '' C := hy
      have hy2 : ((D.toEmbeddedData A).stepMap3 i).base (U.ι.base y)
          ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := hiff.mpr hy1
      have hyImage : (U.ι ≫ (D.toEmbeddedData A).stepMap3 i).base y
          ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := by
        rw [hcb]; exact hy2
      exact hyImage
    · intro hy
      have hy1 : (U.ι ≫ (D.toEmbeddedData A).stepMap3 i).base y
          ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := hy
      have hy2 : ((D.toEmbeddedData A).stepMap3 i).base (U.ι.base y)
          ∈ ⇑((D.toEmbeddedData A).strictInclusion i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(ideals_agree_near_iff _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact hSuccComap.trans (hStepComap.trans (hLHS.trans
      (SchemeGeometry.vanishing_ideal_comap_open_immersion U.ι
        (⟨⇑((D.toEmbeddedData A).strictInclusion (i + 1)).base '' C, hClosed29⟩ :
          TopologicalSpace.Closeds ↥((D.toEmbeddedData A).stageScheme (i + 1)))).symm))
  · have e1 := SchemeGeometry.order_at_comap_open_immersion U.ι
      ((embeddingPrincipalization k Y hDimY D A).ideal (i + 1))
      (⟨((D.toEmbeddedData A).strictInclusion (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := SchemeGeometry.order_at_comap_open_immersion
      (U.ι ≫ (D.toEmbeddedData A).stepMap3 i) ((embeddingPrincipalization k Y hDimY D A).ideal i)
      (⟨((D.toEmbeddedData A).strictInclusion (i + 1)).base η, hxU⟩ : ↥U)
    have hEtaMap : (U.ι ≫ (D.toEmbeddedData A).stepMap3 i).base
        (⟨((D.toEmbeddedData A).strictInclusion (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.toEmbeddedData A).strictInclusion i).base (((D.toEmbeddedData A).strictStep i).base η) := by
      rw [comp_base_apply U.ι ((D.toEmbeddedData A).stepMap3 i)
        (⟨((D.toEmbeddedData A).strictInclusion (i + 1)).base η, hxU⟩ : ↥U)]
      exact hEtaImage.symm
    calc SchemeGeometry.orderAt ((embeddingPrincipalization k Y hDimY D A).ideal (i + 1))
          (((D.toEmbeddedData A).strictInclusion (i + 1)).base η)
        = SchemeGeometry.orderAt (((embeddingPrincipalization k Y hDimY D A).ideal (i + 1)).comap U.ι)
            (⟨((D.toEmbeddedData A).strictInclusion (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = SchemeGeometry.orderAt (((embeddingPrincipalization k Y hDimY D A).ideal i).comap
            (U.ι ≫ (D.toEmbeddedData A).stepMap3 i))
            (⟨((D.toEmbeddedData A).strictInclusion (i + 1)).base η, hxU⟩ : ↥U) := by rw [hSuccComap]
      _ = SchemeGeometry.orderAt ((embeddingPrincipalization k Y hDimY D A).ideal i)
            ((U.ι ≫ (D.toEmbeddedData A).stepMap3 i).base
              (⟨((D.toEmbeddedData A).strictInclusion (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = SchemeGeometry.orderAt ((embeddingPrincipalization k Y hDimY D A).ideal i)
            (((D.toEmbeddedData A).strictInclusion i).base
              (((D.toEmbeddedData A).strictStep i).base η)) := by rw [hEtaMap]
      _ = 1 := hValEq

private theorem generic_component_order_one_induction {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) :
    ∀ i : ℕ, i ≤ (D.toEmbeddedData A).length3 → GenericComponentIdealOrderOne D A i := by
  intro i
  induction i with
  | zero => intro _; exact generic_component_order_one_zero D A
  | succ i ih => intro hi; exact generic_component_order_one_succ D A i hi (ih (Nat.le_of_succ_le hi))

theorem generic_component_ideal_order_one [AlgebraicGeometry.IsReduced Y] (D : EmbeddingDatum k Y hDimY)
    (A : PrincipalizationAlgorithm.{u}) (i : ℕ) (hi : i ≤ (D.toEmbeddedData A).length3) :
    GenericComponentIdealOrderOne D A i :=
  generic_component_order_one_induction D A i hi

theorem strict_subscheme_noetherian_space2 (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
        TopologicalSpace.NoetherianSpace ↥((D.toEmbeddedData A).strictSubscheme i) := by
  intro k _ _ Y _ _ hDimY _ _ D i hi
  exact (D.toEmbeddedData A).strict_subscheme_noetherian_space (embedded_models_noetherian D A) i hi

theorem strict_inclusion_closed_embedding2 (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
        Topology.IsClosedEmbedding ⇑((D.toEmbeddedData A).strictInclusion i).base := by
  intro k _ _ Y _ _ hDimY _ _ D i _
  exact (D.toEmbeddedData A).strict_inclusion_closed_embedding i

theorem strict_generic_avoids_boundary (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme i),
      ∀ ξ : ↥((D.toEmbeddedData A).strictSubscheme i), IsGenericPoint ξ C →
      ∀ E ∈ (embeddingPrincipalization k Y hDimY D A).boundary i,
        ((D.toEmbeddedData A).strictInclusion i).base ξ ∉
          (E.support : Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 i)) := by
  intro k _ _ Y _ _ hDimY _ _ D i hi C hC ξ hξ E hE hx
  exact boundary_point_not_avoiding_centers D A i hi E hE _ hx
    (EmbeddedSequenceData.strict_generic_avoids_centers (D.toEmbeddedData A)
      (embedded_models_noetherian D A) i hi C hC ξ hξ)

theorem generic_vanishing_ideal_and_order_one (A : PrincipalizationAlgorithm.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
      [AlgebraicGeometry.QuasiCompact hDimY] (D : EmbeddingDatum k Y hDimY) (i : ℕ),
      i ≤ (D.toEmbeddedData A).length3 →
      ∀ C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme i),
      ∀ ξ : ↥((D.toEmbeddedData A).strictSubscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.toEmbeddedData A).strictInclusion i).base '' C),
        IdealsAgreeNear ((embeddingPrincipalization k Y hDimY D A).ideal i)
            (closedSetVanishingIdeal ((D.toEmbeddedData A).stageScheme i)
              ⟨⇑((D.toEmbeddedData A).strictInclusion i).base '' C, hC⟩)
            (((D.toEmbeddedData A).strictInclusion i).base ξ) ∧
          orderAt ((embeddingPrincipalization k Y hDimY D A).ideal i)
            (((D.toEmbeddedData A).strictInclusion i).base ξ) = 1 := by
  intro k _ _ Y _ _ hDimY _ _ D i hi C hC ξ hξ hClosed29
  exact generic_component_ideal_order_one D A i hi C hC ξ hξ hClosed29

theorem embedded_generic_point_properties (A : PrincipalizationAlgorithm.{u}) :
    ComponentSeparationHypotheses closedSetVanishingIdeal A :=
  { strict_subscheme_noetherian_space := strict_subscheme_noetherian_space2 A
    strict_inclusion_closed_embedding := strict_inclusion_closed_embedding2 A
    fieldSchemeProperty := strict_generic_avoids_boundary A
    fieldSchemeCompat := generic_vanishing_ideal_and_order_one A }

theorem component_not_subset_boundary [AlgebraicGeometry.IsReduced Y]
    (D : EmbeddingDatum k Y hDimY) (A : PrincipalizationAlgorithm.{u}) (i : ℕ) (hi : i ≤ (D.toEmbeddedData A).length3)
    (C : Set ↥((D.toEmbeddedData A).strictSubscheme i))
    (hC : C ∈ irreducibleComponents ↥((D.toEmbeddedData A).strictSubscheme i))
    (E : ((embeddingPrincipalization k Y hDimY D A).obj2 i).IdealSheafData)
    (hE : E ∈ (embeddingPrincipalization k Y hDimY D A).boundary i) :
    ¬ (⇑((D.toEmbeddedData A).strictInclusion i).base '' C ⊆
        (E.support : Set ↥((embeddingPrincipalization k Y hDimY D A).obj2 i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact strict_generic_avoids_boundary A k Y hDimY D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end IdentityPullback

end SchemeGeometry

end
