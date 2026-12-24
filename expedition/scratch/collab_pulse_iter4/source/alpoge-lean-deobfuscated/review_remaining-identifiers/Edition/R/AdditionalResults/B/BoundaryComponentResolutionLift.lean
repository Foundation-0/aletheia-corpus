/- Reading edition
Builds a resolution by first blowing up a boundary component ideal and then lifting a
restricted boundary resolution, recording its length, maps, centers and the smooth divisor
behaviour of boundary stages.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothPullbackOfNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.B.BoundaryStepDivisorCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.I.IdentityBlowupBoundaryDecomposition
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps
import R.AdditionalResults.P.PushforwardBoundaryStageKernels
import R.AdditionalResults.O.OrderLocusContainmentAlongBlowups
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.T.TotalTransformAlongBlowups
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem natCast_add_one_not_le (n : ℕ) : ¬ ((n : ℕ∞) + 1 ≤ (n : ℕ∞)) := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top n)]
  exact lt_irrefl _

private def iteratedStrictTransform {X : Scheme.{u}} (d : BlowupSequenceData X)
    (initIdeal : (d.obj 0).IdealSheafData) (t : ℕ) : (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) initIdeal
    (fun n ih => strictTransformIdeal (d.map n) (d.center n) ih) t

private theorem iteratedStrictTransform_succ {X : Scheme.{u}} (d : BlowupSequenceData X)
    (initIdeal : (d.obj 0).IdealSheafData) (t : ℕ) :
    iteratedStrictTransform d initIdeal (t + 1) =
      strictTransformIdeal (d.map t) (d.center t) (iteratedStrictTransform d initIdeal t) := rfl

private theorem boundary_length_ge_of_le {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSequence p I m E) (n : ℕ) :
    n ≤ S.length → E.length ≤ (S.boundary n).length := by
  induction n with
  | zero =>
    intro _
    simp [S.boundary_zero]
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 : (S.boundary (n + 1)).length = (S.boundary n).length + 1 := by
      rw [S.boundaryStep n (by omega)]
      simp
    omega

private theorem boundary_zero_get_eq_comap {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSequence p I m E) (j : ℕ) (hj : j < E.length)
    (h : j < (S.boundary 0).length) :
    (S.boundary 0).get ⟨j, h⟩ = (E.get ⟨j, hj⟩).comap S.isoZero.hom := by
  have hb := S.boundary_zero
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h, List.getElem_map]

private theorem boundary_succ_get_eq_strictTransform {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : MarkedBlowupSequence p I m E) (j n : ℕ) (hn : n < S.length)
    (hjn : j < (S.boundary n).length) (h : j < (S.boundary (n + 1)).length) :
    (S.boundary (n + 1)).get ⟨j, h⟩ =
      strictTransformIdeal (S.stepMap2 n) (S.center n) ((S.boundary n).get ⟨j, hjn⟩) := by
  have hb := S.boundaryStep n hn
  have hlen : j < (List.map (strictTransformIdeal (S.stepMap2 n) (S.center n))
      (S.boundary n)).length := by
    rw [List.length_map]
    exact hjn
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_of_eq hb h]
  simp [List.getElem_append_left hlen]

private theorem componentIdeal_pow_mul_transform_eq (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult * BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj = T.ideal := by
  obtain ⟨J, hJSpec⟩ := boundary_component_pow_dvd_ideal T hV j hj
  have hex : exceptionalIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
      = BoundaryStepCompatibility.boundaryComponentIdeal T j hj := by
    rw [exceptional_ideal_eq_comap, Scheme.IdealSheafData.comap_id]
  have hA : (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) = T.ideal := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  have h1 : ∃ B, exceptionalIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) ^ T.mult * B
      = (T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme) := by
    refine ⟨J, ?_⟩
    rw [hex, hA]
    exact hJSpec
  have h2 := pow_mul_residual_of_exists ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (exceptionalIdeal (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)) T.mult h1
  rw [hex, hA] at h2
  unfold BoundaryStepCompatibility.identityBlowupTransformIdeal
  rw [hex, hA]
  exact h2

theorem pushforwardIdeal_support_eq_image {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (Z : S.IdealSheafData) :
    (↑(pushforwardIdeal ι Z).support : Set ↥X) = ⇑ι '' (↑Z.support : Set ↥S) :=
  support_pushforward_closed_immersion ι Z

namespace TotalTransform

theorem totalTransform_support_eq_preimage {X : Scheme.{u}} (d : BlowupSequenceData X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) :
    (↑(totalTransform d B t).support : Set ↥(d.obj t)) =
      ⇑(d.proj t ≫ d.isoZero.inv) ⁻¹' (↑B.support : Set ↥(d.obj 0)) := by
  induction t with
  | zero =>
    have h0 : d.proj 0 ≫ d.isoZero.inv = 𝟙 (d.obj 0) := by
      rw [BlowupSequenceData.proj_zero3]
      exact d.isoZero.hom_inv_id
    rw [totalTransform_zero, h0]
    ext x
    simp only [Set.mem_preimage, Scheme.Hom.id_base, TopCat.id_app]
  | succ t ih =>
    have hcomp : d.proj (t + 1) ≫ d.isoZero.inv
        = d.map t ≫ (d.proj t ≫ d.isoZero.inv) := by
      rw [BlowupSequenceData.proj_succ, Category.assoc]
    ext x
    rw [totalTransform_succ]
    have hmem : x ∈ (↑((totalTransform d B t).comap (d.map t)).support :
          Set ↥(d.obj (t + 1))) ↔
        d.map t x ∈ (↑(totalTransform d B t).support : Set ↥(d.obj t)) :=
      Scheme.IdealSheafData.mem_support_comap_iff
    rw [hmem, ih, hcomp]
    simp only [Set.mem_preimage, Scheme.Hom.comp_apply]

end TotalTransform

namespace BoundaryStepCompatibility

theorem transform_disjoint_componentIdeal (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) :
    Disjoint ((identityBlowupTransformIdeal T j hj).support : Set ↥T.scheme)
      ((boundaryComponentIdeal T j hj).support : Set ↥T.scheme) := by
  have := hV.charZero
  have := hV.smooth
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hBoundaryOrder := componentIdeal_pow_mul_transform_eq T hV j hj
  have ha : 1 ≤ orderAt (boundaryComponentIdeal T j hj) x :=
    (one_le_order_at_iff_mem_support _ _).2 hx2
  have hOrderPos : 1 ≤ orderAt (identityBlowupTransformIdeal T j hj) x :=
    (one_le_order_at_iff_mem_support _ _).2 hx1
  have h3 : orderAt T.ideal x
      = (T.mult : ℕ∞) * orderAt (boundaryComponentIdeal T j hj) x
        + orderAt (identityBlowupTransformIdeal T j hj) x := by
    rw [← hBoundaryOrder, order_at_mul T.base T.structureMap2, order_at_pow T.base T.structureMap2]
  have hm : (T.mult : ℕ∞) ≤ (T.mult : ℕ∞) * orderAt (boundaryComponentIdeal T j hj) x := by
    calc (T.mult : ℕ∞) = (T.mult : ℕ∞) * 1 := (mul_one _).symm
      _ ≤ (T.mult : ℕ∞) * orderAt (boundaryComponentIdeal T j hj) x := by gcongr
  have hMultLe : (T.mult : ℕ∞) + 1 ≤ orderAt T.ideal x := by
    rw [h3]
    exact add_le_add hm hOrderPos
  exact natCast_add_one_not_le T.mult (le_trans hMultLe (hSplit23 x))

private theorem lift_boundary_resolution_iso_zero_hom (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (pushforward_blowup_sequence_iso_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr)

private theorem liftBoundaryResolution_isoZero_inv (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.inv = 𝟙 T.scheme :=
  congrArg Iso.inv (pushforward_blowup_sequence_iso_zero (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr)

private theorem liftBoundaryResolution_proj_zero_comp (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.structureMap2 = T.structureMap2 := by
  have h1 : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj 0 = 𝟙 T.scheme :=
    (BlowupSequenceData.proj_zero3 _).trans (lift_boundary_resolution_iso_zero_hom hres hno T j hj I₀ E₀ s hpr)
  rw [h1]
  exact Category.id_comp T.structureMap2

private theorem liftBoundaryResolution_proj_comp_inv (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (n : ℕ) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj n ≫
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).isoZero.inv
      = (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj n := by
  rw [liftBoundaryResolution_isoZero_inv hres hno T j hj I₀ E₀ s hpr]
  exact Category.comp_id ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj n)

private theorem liftedResolution_length (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).length = s.length + 1 := by
  have h1 : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).length
      = s.length + 1 := by
    rw [BlowupSequenceData.prependIdentityBlowup_length,
      lift_boundary_resolution_length hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr]
  exact h1

private theorem liftedResolution_map_eq (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (n : ℕ) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stepMap2 n =
      (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).map n :=
  MarkedBlowupSequenceData.toPrincipalization_stepMap
    ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).toMarked
      T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible) n

private theorem liftedResolution_center_eq (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (n : ℕ) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).center n =
      (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).center n :=
  MarkedBlowupSequenceData.toPrincipalization_center
    ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).toMarked
      T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible) n

private theorem liftedResolution_map_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stepMap2 0 = 𝟙 T.scheme := by
  rw [liftedResolution_map_eq hres hno T j hj hb s hpr hMarkedAdmissible 0, BlowupSequenceData.prependIdentityBlowup_map_zero]
  exact lift_boundary_resolution_iso_zero_hom hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr

private theorem liftedResolution_map_succ (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (n : ℕ) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stepMap2 (n + 1) =
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).map n :=
  (liftedResolution_map_eq hres hno T j hj hb s hpr hMarkedAdmissible (n + 1)).trans
    (BlowupSequenceData.prependIdentityBlowup_map_succ (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr) n)

private theorem liftedResolution_center_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).center 0 = boundaryComponentIdeal T j hj :=
  (liftedResolution_center_eq hres hno T j hj hb s hpr hMarkedAdmissible 0).trans
    (BlowupSequenceData.prependIdentityBlowup_center_zero (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr))

private theorem liftedResolution_center_succ (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (n : ℕ) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).center (n + 1) =
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).center n :=
  (liftedResolution_center_eq hres hno T j hj hb s hpr hMarkedAdmissible (n + 1)).trans
    (BlowupSequenceData.prependIdentityBlowup_center_succ (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr) n)

private theorem liftedResolution_isoZero_hom (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).isoZero.hom = 𝟙 T.scheme :=
  congrArg Iso.hom (BlowupSequenceData.prependIdentityBlowup_isoZero (boundaryComponentIdeal T j hj) hb
    (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr))

private theorem liftedResolution_stageMap_succ (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) (n : ℕ) :
    (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stageStructureMap (n + 1) =
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj n ≫
        T.structureMap2 := by
  have h1 := MarkedBlowupSequenceData.toPrincipalization_stageStructureMap
    ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).toMarked
      T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible) (n + 1)
  have h2 := BlowupSequenceData.prepend_identity_proj_succ (boundaryComponentIdeal T j hj) hb
    (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr) n
  exact h1.trans (congrArg (fun f => f ≫ T.structureMap2) h2)

private theorem boundaryStageMap_zero_ker (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr 0)
      = T.boundary.get ⟨j, hj⟩ := by
  have h2 := non_top_boundary_stage_zero_ker hres hno T j hj hb s hpr hMarkedAdmissible
  rw [liftedResolution_isoZero_hom hres hno T j hj hb s hpr hMarkedAdmissible,
    liftedResolution_map_zero hres hno T j hj hb s hpr hMarkedAdmissible] at h2
  have h3 : ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)).comap (𝟙 T.scheme)
      = T.boundary.get ⟨j, hj⟩ := by
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  exact h2.trans h3

private theorem liftedResolution_boundary_smooth_divisor (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary)
    (i : ℕ) (hi : i ≤ s.length + 1)
    (h : j < ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary i).length) :
    IsSmoothEffectiveCartierDivisor ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stageStructureMap i)
      (((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary i).get ⟨j, h⟩) := by
  have hStandard : (T.stageProblem (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) i).Valid3 :=
    ResolutionProblem.Valid3.stageProblem_valid divisor_support_avoids_components hV
      (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) i
      (by rw [liftedResolution_length hres hno T j hj hb s hpr hMarkedAdmissible]; omega)
  have h2 : j < (T.stageProblem (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) i).boundary.length := by
    rw [ResolutionProblem.stageProblem_boundary]
    exact h
  have h3 := boundary_entry_smooth_cartier
    (T.stageProblem (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) i) hStandard j h2
  rw [ResolutionProblem.stageProblem_structureMap] at h3
  exact h3

private theorem liftedResolution_boundary_succ_eq
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    ∀ n, n ≤ s.length →
      ∀ h : j < ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary (n + 1)).length,
        ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary (n + 1)).get ⟨j, h⟩ =
          iteratedStrictTransform
            (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
            (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)
              ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))) n := by
  intro n
  induction n with
  | zero =>
    intro _ h
    have hjLt : j < ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary 0).length :=
      lt_of_lt_of_le hj
        (boundary_length_ge_of_le (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) 0 (Nat.zero_le _))
    rw [boundary_succ_get_eq_strictTransform (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) j 0
        (by rw [liftedResolution_length hres hno T j hj hb s hpr hMarkedAdmissible]; omega) hjLt h,
      boundary_zero_get_eq_comap (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) j hj hjLt,
      liftedResolution_isoZero_hom hres hno T j hj hb s hpr hMarkedAdmissible,
      liftedResolution_map_zero hres hno T j hj hb s hpr hMarkedAdmissible,
      liftedResolution_center_zero hres hno T j hj hb s hpr hMarkedAdmissible]
    rfl
  | succ n ih =>
    intro hn h
    have hn1 : j < ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (boundary_length_ge_of_le (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) (n + 1)
        (by rw [liftedResolution_length hres hno T j hj hb s hpr hMarkedAdmissible]; omega))
    rw [boundary_succ_get_eq_strictTransform (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) j (n + 1)
        (by rw [liftedResolution_length hres hno T j hj hb s hpr hMarkedAdmissible]; omega) hn1 h,
      ih (by omega) hn1,
      liftedResolution_map_succ hres hno T j hj hb s hpr hMarkedAdmissible n,
      liftedResolution_center_succ hres hno T j hj hb s hpr hMarkedAdmissible n]
    rfl

private theorem marked_ideal_support_maps_into_base (T : ResolutionProblem.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundaryProblemOfNonTop T j hj).Resolution3) :
    ∀ n, n ≤ s.length → ∀ y : ↥((MarkedBlowupSequenceData.ofMarkedSequence s).obj n),
      y ∈ (↑((MarkedBlowupSequenceData.ofMarkedSequence s).ideal n).support :
          Set ↥((MarkedBlowupSequenceData.ofMarkedSequence s).obj n)) →
      (MarkedBlowupSequenceData.ofMarkedSequence s).proj n y ∈
        (↑(boundaryProblemOfNonTop T j hj).ideal.support : Set ↥(boundaryProblemOfNonTop T j hj).scheme) := by
  intro n
  induction n with
  | zero =>
    intro _ y hy
    have h1 : (MarkedBlowupSequenceData.ofMarkedSequence s).ideal 0
        = (boundaryProblemOfNonTop T j hj).ideal.comap (MarkedBlowupSequenceData.ofMarkedSequence s).isoZero.hom :=
      (MarkedBlowupSequenceData.ofMarkedSequence s).boundary5
    rw [h1] at hy
    have h2 : (MarkedBlowupSequenceData.ofMarkedSequence s).isoZero.hom y ∈
        (↑(boundaryProblemOfNonTop T j hj).ideal.support : Set ↥(boundaryProblemOfNonTop T j hj).scheme) :=
      Scheme.IdealSheafData.mem_support_comap_iff.mp hy
    have h3 : (MarkedBlowupSequenceData.ofMarkedSequence s).proj 0
        = (MarkedBlowupSequenceData.ofMarkedSequence s).isoZero.hom :=
      (MarkedBlowupSequenceData.ofMarkedSequence s).proj_zero
    rw [h3]
    exact h2
  | succ n ih =>
    intro hn y hy
    have hn' : n < (MarkedBlowupSequenceData.ofMarkedSequence s).length := by
      rw [MarkedBlowupSequenceData.ofMarkedSequence_length]
      omega
    have h2 := (MarkedBlowupSequenceData.ofMarkedSequence s).idealStep n hn'
    have h1 : (1 : ℕ∞) ≤ orderAt ((MarkedBlowupSequenceData.ofMarkedSequence s).ideal (n + 1)) y :=
      (one_le_order_at_iff_mem_support _ _).2 hy
    have h5 : orderAt (exceptionalIdeal ((MarkedBlowupSequenceData.ofMarkedSequence s).map n)
            ((MarkedBlowupSequenceData.ofMarkedSequence s).center n) ^ (boundaryProblemOfNonTop T j hj).mult) y
          + orderAt ((MarkedBlowupSequenceData.ofMarkedSequence s).ideal (n + 1)) y
        ≤ orderAt (exceptionalIdeal ((MarkedBlowupSequenceData.ofMarkedSequence s).map n)
            ((MarkedBlowupSequenceData.ofMarkedSequence s).center n) ^ (boundaryProblemOfNonTop T j hj).mult
            * (MarkedBlowupSequenceData.ofMarkedSequence s).ideal (n + 1)) y := by
      apply add_order_at_le_order_at_mul
    rw [h2] at h5
    have hOrderOne : (1 : ℕ∞) ≤ orderAt (((MarkedBlowupSequenceData.ofMarkedSequence s).ideal n).comap
        ((MarkedBlowupSequenceData.ofMarkedSequence s).map n)) y :=
      le_trans (le_trans h1 le_add_self) h5
    have h7 : y ∈ (↑(((MarkedBlowupSequenceData.ofMarkedSequence s).ideal n).comap
        ((MarkedBlowupSequenceData.ofMarkedSequence s).map n)).support :
          Set ↥((MarkedBlowupSequenceData.ofMarkedSequence s).obj (n + 1))) :=
      (one_le_order_at_iff_mem_support _ _).1 hOrderOne
    have hMapMem : (MarkedBlowupSequenceData.ofMarkedSequence s).map n y ∈
        (↑((MarkedBlowupSequenceData.ofMarkedSequence s).ideal n).support :
          Set ↥((MarkedBlowupSequenceData.ofMarkedSequence s).obj n)) :=
      Scheme.IdealSheafData.mem_support_comap_iff.mp h7
    have hIh := ih (by omega) _ hMapMem
    have hProjSucc : (MarkedBlowupSequenceData.ofMarkedSequence s).proj (n + 1)
        = (MarkedBlowupSequenceData.ofMarkedSequence s).map n ≫ (MarkedBlowupSequenceData.ofMarkedSequence s).proj n :=
      (MarkedBlowupSequenceData.ofMarkedSequence s).proj_succ n
    rw [hProjSucc]
    exact hIh

private theorem boundaryStage_support_totalTransform
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (hNormalCrossings3 : (boundaryProblemOfNonTop T j hj).Valid3)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hcomp : ∀ t ≤ s.length,
      boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t ≫
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t =
        (MarkedBlowupSequenceData.ofMarkedSequence s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)
    (n : ℕ) (hn : n < s.length) :
    Disjoint
      (↑((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hpr).center n).support :
        Set ↥((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).obj n))
      (↑(TotalTransform.totalTransform
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
          (boundaryComponentIdeal T j hj) n).support :
        Set ↥((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
          (identityBlowupBoundary T j hj) s hpr).obj n)) := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [lift_boundary_center_support hres hno T j hj (identityBlowupTransformIdeal T j hj)
    (identityBlowupBoundary T j hj) s hpr n] at hy1
  obtain ⟨z, hz, rfl⟩ := hy1
  have hn' : n < (MarkedBlowupSequenceData.ofMarkedSequence s).length := by
    rw [MarkedBlowupSequenceData.ofMarkedSequence_length]
    exact hn
  have hEstimate31 := (MarkedBlowupSequenceData.ofMarkedSequence s).stepValid n hn' hz
  rw [mem_order_locus_iff] at hEstimate31
  have hz2 : (1 : ℕ∞) ≤ orderAt ((MarkedBlowupSequenceData.ofMarkedSequence s).ideal n) z :=
    le_trans (by exact_mod_cast hNormalCrossings3.one_le_mult) hEstimate31
  have hzs : z ∈ (↑((MarkedBlowupSequenceData.ofMarkedSequence s).ideal n).support :
      Set ↥((MarkedBlowupSequenceData.ofMarkedSequence s).obj n)) :=
    (one_le_order_at_iff_mem_support _ _).1 hz2
  have hw1 := marked_ideal_support_maps_into_base T j hj s n (le_of_lt hn) z hzs
  have hProjMem : (T.boundary.get ⟨j, hj⟩).subschemeι ((MarkedBlowupSequenceData.ofMarkedSequence s).proj n z)
      ∈ (↑(identityBlowupTransformIdeal T j hj).support : Set ↥T.scheme) :=
    Scheme.IdealSheafData.mem_support_comap_iff.mp hw1
  have hsupp := TotalTransform.totalTransform_support_eq_preimage
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
      (boundaryComponentIdeal T j hj) n
  rw [liftBoundaryResolution_proj_comp_inv hres hno T j hj (identityBlowupTransformIdeal T j hj)
    (identityBlowupBoundary T j hj) s hpr n] at hsupp
  rw [hsupp] at hy2
  have hz' : z ∈ ⇑(boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj)
        (identityBlowupBoundary T j hj) s hpr n ≫
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj n) ⁻¹'
      (↑(boundaryComponentIdeal T j hj).support : Set ↥T.scheme) := hy2
  rw [hcomp n (le_of_lt hn)] at hz'
  exact (Set.disjoint_left.1
    (transform_disjoint_componentIdeal T hV hSplit23 j hj)) hProjMem hz'

theorem boundaryStage_ker_smooth_divisor (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (hReduction22 : OrderPreservedOffExceptional.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (hNormalCrossings3 : (boundaryProblemOfNonTop T j hj).Valid3)
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary)
    (hcomp : ∀ t ≤ s.length,
      boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t ≫
          (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t =
        (MarkedBlowupSequenceData.ofMarkedSequence s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) :
    ∀ t ≤ s.length,
      IsSmoothEffectiveCartierDivisor ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stageStructureMap (t + 1))
        (AlgebraicGeometry.Scheme.Hom.ker
          (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr t)) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have hL : s.length ≤ (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj)
      (identityBlowupBoundary T j hj) s hpr).length :=
    le_of_eq (lift_boundary_resolution_length hres hno T j hj (identityBlowupTransformIdeal T j hj)
      (identityBlowupBoundary T j hj) s hpr).symm
  have hNoetherian : ∀ t, t ≤ s.length → IsLocallyNoetherian
      ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).obj t) := by
    intro t htLe4
    have : AlgebraicGeometry.IsNoetherian
        ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).obj t) :=
      pushforward_stage_is_noetherian (T.boundary.get ⟨j, hj⟩).subschemeι
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr t
        (le_of_le_of_eq htLe4 (MarkedBlowupSequenceData.ofMarkedSequence_length s).symm)
    infer_instance
  have hSmooth : ∀ t, t ≤ s.length → AlgebraicGeometry.Smooth
      ((liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr).proj t ≫
        T.structureMap2) := by
    intro t htLe4
    have h1 := MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hV
      (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) (t + 1)
      (by rw [liftedResolution_length hres hno T j hj hb s hpr hMarkedAdmissible]; omega)
    rw [liftedResolution_stageMap_succ hres hno T j hj hb s hpr hMarkedAdmissible t] at h1
    exact h1
  intro t ht
  rw [liftedResolution_stageMap_succ hres hno T j hj hb s hpr hMarkedAdmissible t]
  refine TotalTransform.product_smooth_divisor_of_disjoint T.structureMap2
    (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
    s.length hL hNoetherian hSmooth
    (fun n => AlgebraicGeometry.Scheme.Hom.ker
      (boundaryStageMap hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr n))
    (iteratedStrictTransform
      (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)
      (strictTransformIdeal (𝟙 T.scheme) (boundaryComponentIdeal T j hj)
        ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))))
    (boundaryComponentIdeal T j hj) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t ht
  · rw [boundaryStageMap_zero_ker hres hno T j hj hb s hpr hMarkedAdmissible]
    exact (IdentityBlowupBoundaryGeometry.strict_transform_mul_component_eq T hV j hj).symm
  · exact IdentityBlowupBoundaryGeometry.strict_transform_disjoint_component T hV j hj
  · intro n hn
    exact pushforward_stage_embedding_ker_succ (T.boundary.get ⟨j, hj⟩).subschemeι
      (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr n
      (by rw [MarkedBlowupSequenceData.ofMarkedSequence_length]; exact hn)
  · intro n _
    exact iteratedStrictTransform_succ _ _ n
  · rw [liftBoundaryResolution_proj_zero_comp hres hno T j hj (identityBlowupTransformIdeal T j hj)
      (identityBlowupBoundary T j hj) s hpr]
    exact IdentityBlowupBoundaryGeometry.boundary_component_smooth_cartier T hV j hj
  · intro n hn
    have hlt : j < ((liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundary (n + 1)).length :=
      lt_of_lt_of_le hj (boundary_length_ge_of_le (liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible) (n + 1)
        (by rw [liftedResolution_length hres hno T j hj hb s hpr hMarkedAdmissible]; omega))
    have h1 := liftedResolution_boundary_smooth_divisor hres hno T hV j hj hb s hpr hMarkedAdmissible (n + 1)
      (by omega) hlt
    rw [liftedResolution_boundary_succ_eq hres hno T j hj hb s hpr hMarkedAdmissible n hn hlt,
      liftedResolution_stageMap_succ hres hno T j hj hb s hpr hMarkedAdmissible n] at h1
    exact h1
  · intro n hn
    exact boundaryStage_support_totalTransform hres hno T hV hSplit23 j hj
      hNormalCrossings3 s hpr hcomp n hn

end BoundaryStepCompatibility

end SchemeGeometry

end
