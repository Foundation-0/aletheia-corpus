/- Reading edition
Defines resolution problem pullbacks over varying fields, tracks boundary indices through
pullbacks and blowups, and states dimension and flat base change hypotheses for boundary
intersections.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace ResolutionProblem

def pullbackOverField (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) : ResolutionProblem.{u} where
  base := k'
  instField := inferInstance
  scheme := Y
  structureMap2 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map fun D => D.comap h

theorem pullback_over_field_base (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q h).base = k' := rfl

@[simp] theorem pullback_over_field_scheme (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q h).scheme = Y := rfl

theorem pullback_over_field_structure_map (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q h).structureMap2 = q := rfl

@[simp] theorem pullback_over_field_ideal (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q h).ideal = T.ideal.comap h := rfl

@[simp] theorem pullback_over_field_mult (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q h).mult = T.mult := rfl

@[simp] theorem pullback_over_field_boundary (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q h).boundary = T.boundary.map fun D => D.comap h := rfl

theorem pullback_over_same_field_eq (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    T.pullbackOverField Y T.base q h = T.pullbackAlong Y q h :=
  rfl

theorem pullback_over_field_boundary_length (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.pullbackOverField Y k' q h).boundary.length = T.boundary.length :=
  List.length_map _

theorem pullback_along_boundary_length (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.pullbackAlong Y q h).boundary.length = T.boundary.length :=
  (congrArg List.length (ResolutionProblem.pullback_along_boundary T Y q h)).trans (List.length_map _)

end ResolutionProblem

def fieldPullbackBoundaryIndex (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackOverField Y k' q h).boundary.length :=
  Fin.cast (ResolutionProblem.pullback_over_field_boundary_length T Y k' q h).symm

theorem field_pullback_boundary_index_val (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((fieldPullbackBoundaryIndex T Y k' q h j : Fin (T.pullbackOverField Y k' q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def pullbackBoundaryIndex (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.pullbackAlong Y q h).boundary.length :=
  Fin.cast (ResolutionProblem.pullback_along_boundary_length T Y q h).symm

theorem pullback_boundary_index_val (T : ResolutionProblem.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((pullbackBoundaryIndex T Y q h j : Fin (T.pullbackAlong Y q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def IsIrreducibleComponentOf {Y : Scheme.{u}} (C S : Set ↥Y) : Prop :=
  IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C

theorem mem_boundary_components_iff {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ boundaryIntersectionComponents L J ↔ IsIrreducibleComponentOf C ↑(boundaryIntersectionIdeal L J).support :=
  Iff.rfl

abbrev transformedBoundary {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : List X'.IdealSheafData :=
  L.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]

theorem transformed_boundary_length2 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    (transformedBoundary π Z L).length = L.length + 1 := by
  simp [transformedBoundary]

def strictTransformIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    Fin (transformedBoundary π Z L).length :=
  Fin.cast (transformed_boundary_length2 π Z L).symm j.castSucc

theorem strict_transform_index_val {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    ((strictTransformIndex π Z L j : Fin (transformedBoundary π Z L).length) : ℕ) = (j : ℕ) := rfl

def exceptionalBoundaryIndex {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Fin (transformedBoundary π Z L).length :=
  Fin.cast (transformed_boundary_length2 π Z L).symm (Fin.last L.length)

theorem exceptional_boundary_index_val {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    ((exceptionalBoundaryIndex π Z L : Fin (transformedBoundary π Z L).length) : ℕ) = L.length := rfl

def originalBoundaryIndices {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) : Finset (Fin L.length) :=
  Finset.univ.filter fun j => strictTransformIndex π Z L j ∈ J'

theorem mem_original_boundary_indices {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (transformedBoundary π Z L).length)) (j : Fin L.length) :
    j ∈ originalBoundaryIndices π Z L J' ↔ strictTransformIndex π Z L j ∈ J' := by
  simp [originalBoundaryIndices]

def componentUnionOpen {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (boundaryIntersectionIdeal L J).subscheme.Opens :=
  ⟨⇑(boundaryIntersectionIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞, hOpen36⟩

def componentUnionIdeal {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    Y.IdealSheafData :=
  Scheme.Hom.ker ((componentUnionOpen L J 𝒞 hOpen36).ι ≫ (boundaryIntersectionIdeal L J).subschemeι)

theorem component_union_ideal_eq_ker {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    componentUnionIdeal L J 𝒞 hOpen36 =
      Scheme.Hom.ker ((componentUnionOpen L J 𝒞 hOpen36).ι ≫ (boundaryIntersectionIdeal L J).subschemeι) := rfl

structure BoundaryIntersectionHypotheses : Prop where
  resolutionData : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ J : Finset (Fin T.boundary.length),
      (boundaryIntersectionComponents T.boundary J).Nonempty → J.card < schemeDimNat T.scheme
  componentUnionIdeal_comap_flat : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullbackOverField Y k' q g).Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
        𝒞 ⊆ boundaryIntersectionComponents T.boundary J →
        ∀ hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
          ∃ hOpen37 : IsOpen (⇑(boundaryIntersectionIdeal (T.pullbackOverField Y k' q g).boundary
                  (J.image (fieldPullbackBoundaryIndex T Y k' q g))).subschemeι ⁻¹'
                ⋃₀ {C' : Set ↥Y | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
                    (J.image (fieldPullbackBoundaryIndex T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
            (componentUnionIdeal T.boundary J 𝒞 hOpen36).comap g =
              componentUnionIdeal (T.pullbackOverField Y k' q g).boundary
                (J.image (fieldPullbackBoundaryIndex T Y k' q g))
                {C' : Set ↥Y | C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
                    (J.image (fieldPullbackBoundaryIndex T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} hOpen37
  smooth_component_union_center : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ boundaryIntersectionComponents T.boundary J →
      ∀ hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AlgebraicGeometry.Smooth ((componentUnionIdeal T.boundary J 𝒞 hOpen36).subschemeι ≫ T.structureMap2)
  component_union_has_normal_crossings : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ boundaryIntersectionComponents T.boundary J →
      ∀ hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        CenterHasNormalCrossings T.structureMap2 (componentUnionIdeal T.boundary J 𝒞 hOpen36) T.boundary
  componentFamilyCompat : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ boundaryIntersectionComponents T.boundary J →
      ∀ hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        (↑(componentUnionIdeal T.boundary J 𝒞 hOpen36).support : Set ↥T.scheme) = ⋃₀ 𝒞
  geometrySpec : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
      CenterHasNormalCrossings T.structureMap2 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (strictTransformIdeal π Z D).comap U'.ι * ((exceptionalIdeal π Z).comap U'.ι) ^ ε
  component_fieldPullback_maps_to : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullbackOverField Y k' q g).Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
            (J.image (fieldPullbackBoundaryIndex T Y k' q g)) →
        ∃ C ∈ boundaryIntersectionComponents T.boundary J,
          Set.MapsTo (⇑g) C' C ∧
            ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ
  exists_component_fieldPullback_over : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.pullbackOverField Y k' q g).Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ boundaryIntersectionComponents T.boundary J →
        ∀ y : ↥Y, g y ∈ C →
          ∃ C' ∈ boundaryIntersectionComponents (T.pullbackOverField Y k' q g).boundary
              (J.image (fieldPullbackBoundaryIndex T Y k' q g)),
            y ∈ C' ∧
              ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → g genericPoint5 = ξ
  componentPullback : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.structureMap2 = q →
      (T.pullbackAlong Y q h).Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ boundaryIntersectionComponents (T.pullbackAlong Y q h).boundary
            (J.image (pullbackBoundaryIndex T Y q h)) →
        ∃ C ∈ boundaryIntersectionComponents T.boundary J,
          Set.MapsTo (⇑h) C' C ∧
            ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → h genericPoint5 = ξ
  componentLiftAt : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.structureMap2 = q →
      (T.pullbackAlong Y q h).Valid3 →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ boundaryIntersectionComponents T.boundary J →
        ∀ y : ↥Y, h y ∈ C →
          ∃ C' ∈ boundaryIntersectionComponents (T.pullbackAlong Y q h).boundary
              (J.image (pullbackBoundaryIndex T Y q h)),
            y ∈ C' ∧
              ∀ (genericPoint5 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint genericPoint5 C' → IsGenericPoint ξ C → h genericPoint5 = ξ
  componentStep : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ J : Finset (Fin T.boundary.length),
      ∀ C ∈ boundaryIntersectionComponents T.boundary J, ∀ C' ∈ boundaryIntersectionComponents T.boundary J, C ≠ C' → Disjoint C C'
  finite_boundary_components : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ J : Finset (Fin T.boundary.length), (boundaryIntersectionComponents T.boundary J).Finite
  component_subset_boundary_iff_mem : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ boundaryIntersectionComponents T.boundary J →
      ∀ i : Fin T.boundary.length,
        (C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J)
  resolutionSpec : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J₀ : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ boundaryIntersectionComponents T.boundary J₀ →
      ∀ hOpen36 : IsOpen (⇑(boundaryIntersectionIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
        isBlowup π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) →
        ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥X'),
          C' ∈ boundaryIntersectionComponents
              (transformedBoundary π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)
              (J.image (strictTransformIndex π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36) T.boundary)) →
          ∀ genericPoint5 : ↥X', IsGenericPoint genericPoint5 C' →
            genericPoint5 ∉ (exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support ∧
              ∃ C ∈ boundaryIntersectionComponents T.boundary J, C ∉ 𝒞 ∧
                C' = closure ((⇑π ⁻¹' C) \
                    (↑(exceptionalIdeal π (componentUnionIdeal T.boundary J₀ 𝒞 hOpen36)).support :
                      Set ↥X')) ∧
                  ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π genericPoint5 = ξ
  stageProperty2 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (s : T.Resolution3) (i : ℕ), i ≤ s.toBlowupSequence2.length →
      schemeDimNat (s.toBlowupSequence2.obj2 i) ≤ T.dim
  boundary_intersection_smooth : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((boundaryIntersectionIdeal T.boundary J).subschemeι ≫ T.structureMap2)
  stageStandard : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (s : T.Resolution3) (i : ℕ), i ≤ s.toBlowupSequence2.length → (T.stageProblem s i).Valid3
  idealProperty : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ I : T.scheme.IdealSheafData, SupportContainsNoComponent I →
      ∃ B : ℕ, ∀ x : ↥T.scheme, orderAt I x ≤ (B : ℕ∞)
  blowupChartAt : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), isBlowup π Z →
      ∀ x' : ↥X', x' ∉ (exceptionalIdeal π Z).support →
        ∀ A : T.scheme.IdealSheafData, orderAt (A.comap π) x' = orderAt A (π x')
  boundary_order_eq_one : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → orderAt D x = 1
  componentFamilyProperty : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ boundaryIntersectionComponents T.boundary J →
      IsOpen (⇑(boundaryIntersectionIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)
  boundaryChange : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ E' : List T.scheme.IdealSheafData, ResolutionProblem.BoundaryEquiv T.boundary E' →
      (T.withBoundary E').Valid3

end SchemeGeometry

end
