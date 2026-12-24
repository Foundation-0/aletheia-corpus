/- Reading edition
Packages assumed geometric results on boundary intersections and blowups into structures,
then derives the corresponding hypothesis bundles and tower compatibility of the refined
resolution algorithm from them.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.E.ExceptionalComponentsAndExactCenterOrder
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.D.DerivativeIdealsUnderFieldExtension
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.R.RefinedAlgorithmTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.C.CoordinateIdealsAndBoundarySmoothness
import R.AdditionalResults.B.BoundaryIntersectionComponents
import R.AdditionalResults.B.BoundaryComponentsUnderFlatFieldPullback
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialResidualSplitOfIdealSheaf
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.B.BoundaryFactorizationPullback
import R.AdditionalResults.B.BoundaryMonomialFactorizationUniqueness
import R.AdditionalResults.U.UniformOrderBoundForIdealSheaves
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.R.ResolutionDimensionAndBoundaryEquivalence
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure BoundaryIntersectionResults : Prop where
  resolutionData :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        (boundaryIntersectionComponents T.boundary J).Nonempty → J.card < schemeDimNat T.scheme
  smooth_component_union_center :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J,
          ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((componentUnionIdeal T.boundary J 𝒞 hOpen36).subschemeι ≫ T.structureMap2)
  component_union_has_normal_crossings :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J,
          ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            CenterHasNormalCrossings T.structureMap2 (componentUnionIdeal T.boundary J 𝒞 hOpen36) T.boundary
  geometrySpec :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
          CenterHasNormalCrossings T.structureMap2 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
              ∀ D ∈ T.boundary, ∀ (x' : ↥X'),
                ∃ (U' : X'.Opens) (ε : ℕ),
                  x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                    (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                      (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme) ⊆
                        (D.support : Set ↥T.scheme)) ∧
                    (D.comap π).comap U'.ι =
                      (strictTransformIdeal π Z D).comap U'.ι *
                        (exceptionalIdeal π Z).comap U'.ι ^ ε
  component_subset_boundary_iff_mem :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ boundaryIntersectionComponents T.boundary J,
          ∀ (i : Fin T.boundary.length),
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
  resolutionSpec :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ boundaryIntersectionComponents T.boundary J₀,
          ∀ (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            isBlowup π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ boundaryIntersectionComponents
                    (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
                    (Finset.image
                      (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary) J),
                  ∀ (genericPoint5 : ↥X'), IsGenericPoint genericPoint5 C' →
                    genericPoint5 ∉ (exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support ∧
                      ∃ C ∈ boundaryIntersectionComponents T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((exceptionalIdeal π
                                (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support :
                                  Set ↥X')) ∧
                            ∀ (ξ : ↥T.scheme), IsGenericPoint ξ C → π genericPoint5 = ξ
  boundary_intersection_smooth :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)),
        AlgebraicGeometry.Smooth ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2)
  blowupChartAt :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData),
        isBlowup π Z →
          ∀ x' ∉ (exceptionalIdeal π Z).support,
            ∀ (A : T.scheme.IdealSheafData), orderAt (A.comap π) x' = orderAt A (π x')
  boundary_order_eq_one :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ D ∈ T.boundary, ∀ x ∈ D.support, orderAt D x = 1

theorem boundaryIntersectionHypotheses_of_results (hR : BoundaryIntersectionResults.{u}) :
    BoundaryIntersectionHypotheses.{u} where
  resolutionData := hR.resolutionData
  componentUnionIdeal_comap_flat := by
    intro T hT Y k' hk q g hg hT' J 𝒞 h𝒞 hOpen36
    exact SchemeGeometry.componentUnionIdeal_comap_flat T hT Y k' q g hT' J 𝒞 h𝒞 hOpen36
  smooth_component_union_center := hR.smooth_component_union_center
  component_union_has_normal_crossings := hR.component_union_has_normal_crossings
  componentFamilyCompat := by
    intro T hT J 𝒞 h𝒞 hOpen36
    exact SchemeGeometry.support_componentUnionIdeal T hT J 𝒞 h𝒞 hOpen36
  geometrySpec := hR.geometrySpec
  component_fieldPullback_maps_to := by
    intro T hT Y k' hk q g hg hT' J C' hC'
    exact SchemeGeometry.component_fieldPullback_maps_to T hT Y k' q g hT' J C' hC'
  exists_component_fieldPullback_over := by
    intro T hT Y k' hk q g hg hT' J C hC y hy
    exact SchemeGeometry.exists_component_fieldPullback_over T hT Y k' q g hT' J C hC y hy
  componentPullback := by
    intro T hT Y q h hSmooth31 hq hV J C' hC'
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackOverField Y T.base q h).Valid3 := by
      rw [ResolutionProblem.pullback_over_same_field_eq]
      exact hV
    have e : fieldPullbackBoundaryIndex T Y T.base q h = pullbackBoundaryIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [field_pullback_boundary_index_val, pullback_boundary_index_val]
    have hC'' : C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y T.base q h).boundary
        (Finset.image (fieldPullbackBoundaryIndex T Y T.base q h) J) := by
      rw [e]
      exact hC'
    exact SchemeGeometry.component_fieldPullback_maps_to T hT Y T.base q h hV' J C' hC''
  componentLiftAt := by
    intro T hT Y q h hSmooth31 hq hV J C hC y hy
    have : AlgebraicGeometry.Flat h := inferInstance
    have hV' : (T.pullbackOverField Y T.base q h).Valid3 := by
      rw [ResolutionProblem.pullback_over_same_field_eq]
      exact hV
    have e : fieldPullbackBoundaryIndex T Y T.base q h = pullbackBoundaryIndex T Y q h := by
      funext j
      apply Fin.ext
      rw [field_pullback_boundary_index_val, pullback_boundary_index_val]
    obtain ⟨C', hCPrimeMem, hCPrimeProp, hgen⟩ :=
      SchemeGeometry.exists_component_fieldPullback_over T hT Y T.base q h hV' J C hC y hy
    refine ⟨C', ?_, hCPrimeProp, hgen⟩
    rw [← e]
    exact hCPrimeMem
  componentStep := by
    intro T hT J C hC C' hC' hCLe
    exact SchemeGeometry.disjoint_boundary_components T J (hR.boundary_intersection_smooth T hT J) C C' hC hC' hCLe
  finite_boundary_components := by
    intro T hT J
    exact SchemeGeometry.finite_boundary_components T hT J
  component_subset_boundary_iff_mem := hR.component_subset_boundary_iff_mem
  resolutionSpec := hR.resolutionSpec
  stageProperty2 := by
    intro T hT s i hi
    have h := ResolutionProblem.stageProblem_dim_le SchemeGeometry.stage_dimension_bound hT s i hi
    rwa [ResolutionProblem.stageProblem_dim] at h
  boundary_intersection_smooth := hR.boundary_intersection_smooth
  stageStandard := by
    intro T hT s i hi
    exact ResolutionProblem.Valid3.stageProblem_valid SchemeGeometry.divisor_support_avoids_components hT s i hi
  idealProperty := by
    intro T hT I hI
    exact SchemeGeometry.exists_uniform_order_bound T hT I hI
  blowupChartAt := hR.blowupChartAt
  boundary_order_eq_one := hR.boundary_order_eq_one
  componentFamilyProperty := by
    intro T hT J 𝒞 h𝒞
    exact SchemeGeometry.isOpen_preimage_component_union T hT J (hR.boundary_intersection_smooth T hT J) 𝒞 h𝒞
  boundaryChange := by
    intro T hT E' hE
    apply ResolutionProblem.standard_under_boundary_equiv <;> assumption

structure BlowupHypothesisResults : Prop where
  resolution2 :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
          CenterHasNormalCrossings T.structureMap2 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
              ∀ (J : T.scheme.IdealSheafData) (c : ℕ),
                (∀ x ∈ Z.support, orderAt J x = (c : ℕ∞)) →
                  ∀ (J' : X'.IdealSheafData),
                    exceptionalIdeal π Z ^ c * J' = J.comap π →
                      ∀ x' ∈ (exceptionalIdeal π Z).support, orderAt J' x' ≤ (c : ℕ∞)
  boundary4 :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
          CenterHasNormalCrossings T.structureMap2 Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  IsIrreducibleComponentOf C' ((strictTransformIdeal π Z D).support : Set ↥X') →
                    ∃ (genericPoint5 : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({genericPoint5} : Set ↥X') ∧
                        genericPoint5 ∉ (exceptionalIdeal π Z).support ∧
                          IsIrreducibleComponentOf C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π genericPoint5} : Set ↥T.scheme)
  monomial : BoundaryIntersectionResults.{u}

theorem resolutionBlowupHypotheses_of_results (hR : BlowupHypothesisResults.{u}) : ResolutionBlowupHypotheses.{u} where
  auxiliary_divisor_iso_transport := SchemeGeometry.auxiliary_divisor_iso_transport
  blowupComponent := by
    intro T hT Z hZSmooth hZAdmissible X' π hπ J c hValEq J' hStepError C' hC'
    have := hT.charZero
    have := hT.smooth
    have := hT.is_noetherian
    have := SchemeGeometry.locally_noetherian_of_blowup π Z hπ
    refine SchemeGeometry.exceptional_component_not_in_support T.structureMap2 Z T.boundary hZAdmissible π hπ
      J c hValEq J' hStepError C' hC'.1 hC'.2.1 ?_
    intro S hirr hsub hsup
    exact hC'.2.2 S hirr hsup hsub
  baseChangeIdealAt := by
    intro T hT L hL hLDim f I y
    have := hT.charZero
    have := hT.smooth
    exact SchemeGeometry.order_at_field_base_change T.structureMap2 (CommRingCat.ofHom f) I y
  resolution2 := hR.resolution2
  baseChangeFactorization := by
    intro T hT L hL hLDim f hV M N hs
    exact SchemeGeometry.comap_of_flat
      (CategoryTheory.Limits.pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) hs
  pullbackFactorization := by
    intro T hT Y q h hSmooth31 hq hV M N hs
    exact SchemeGeometry.comap_of_smooth h hs
  factorizationExists := by
    intro T hT
    have := hT.charZero
    have := hT.smooth
    have := hT.locallyOfFiniteType
    have := hT.valid6
    have := hT.is_noetherian
    exact SchemeGeometry.exists_boundaryFactorization T.structureMap2 T.boundary hT.hChart8 T.ideal
      hT.ideal_ne_zero
  factorizationUnique := by
    intro T hT M N M' N' hs hs'
    have := hT.charZero
    have := hT.smooth
    have := hT.locallyOfFiniteType
    have := hT.valid6
    have := hT.is_noetherian
    exact SchemeGeometry.boundary_factorization_unique T.structureMap2 T.boundary hT.hChart8
      hT.ideal_ne_zero hs hs'
  boundary4 := hR.boundary4
  monomialData := boundaryIntersectionHypotheses_of_results hR.monomial

theorem refineAlgorithm_tower_compatible_of_results (hR : BlowupHypothesisResults.{u})
    (hres : BlowupRestrictionProperty.{u}) (n : ℕ) (A B : ResolutionAlgorithm.{u})
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) :
    TowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).refineAlgorithm A) A :=
  RefineTowerCompatibility.refine_algorithm_tower_compatible (resolutionBlowupHypotheses_of_results hR) hres n A B hspec

end SchemeGeometry

end
