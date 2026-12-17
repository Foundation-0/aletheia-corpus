/- Reading edition
Derives dimension bounds, preservation of adapted hypersurfaces under strict transform,
normal crossings with an added boundary component, and reducedness of centers from the
cover hypotheses.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

structure CoverCenterHypotheses : Prop where
  fieldCompat :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      CenterHasNormalCrossings p Z E → isBlowup π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ orderLocus A μ →
        exceptionalIdeal π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, IsAdaptedHypersurface k p A μ H →
          IsAdaptedHypersurface k (π ≫ p) A₁ μ (strictTransformIdeal π Z H)
  blowupGeometry :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), isBlowup π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        exceptionalIdeal π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ orderLocus A μ →
        orderLocus A₁ μ ⊆ (⇑π.base) ⁻¹' orderLocus A μ
  sequenceGeometry :
    ∀ T : ResolutionProblem.{u}, T.Valid3 → ∀ (s : T.Resolution3) (i : ℕ), i ≤ s.toBlowupSequence2.length →
      schemeDimNat (s.toBlowupSequence2.obj2 i) ≤ T.dim
  standardGeometry :
    ∀ (T : ResolutionProblem.{u}) (hWitness : T.Valid3),
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : CoordinateCoverResolution.CoordinateCoverData T,
        CoordinateCoverResolution.IsAdaptedCoordinateCover T D hWitness.locallyOfFiniteType
          (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T)
  ambientGeometry :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      IsSimpleNormalCrossings p (H :: N) → CenterHasNormalCrossings p Z N → H ≤ Z →
      CenterHasNormalCrossings p Z (H :: N)
  stageGeometry :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (s : T.Resolution3) (i : ℕ), i ≤ s.toBlowupSequence2.length →
      (T.stageProblem s i).Valid3
  orderAt_le_mult_at_resolution_stage :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.Resolution3) (i : ℕ), i ≤ s.toBlowupSequence2.length →
        ∀ x : ↥(s.toBlowupSequence2.obj2 i), orderAt (s.ideal i) x ≤ (T.mult : ℕ∞)
  coefficient_cover_dim_le :
    ∀ (T : ResolutionProblem.{u}) (hWitness : T.Valid3),
      schemeDimNat (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).scheme ≤ T.dim
  standardCondition :
    ∀ (T : ResolutionProblem.{u}) (hWitness : T.Valid3),
      (∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) →
      CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) →
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).Valid3
  standardCompatibility :
    ∀ (T : ResolutionProblem.{u}) (hWitness : T.Valid3),
      CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2],
        IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).base
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal (CoordinateCoverResolutionEquations.problemCoefficientWeight T)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness)
  standardBound :
    ∀ (T : ResolutionProblem.{u}) (hWitness : T.Valid3),
      CoordinateCoverResolution.IsAdaptedCoordinateCover T (CoordinateCoverResolutionEquations.coefficientCover T hWitness) hWitness.locallyOfFiniteType
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) →
      IsSimpleNormalCrossings (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
        [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness]
  transformFormula : WeightedDerivativeIdealTheory.{u}

theorem CoverCenterHypotheses.stage_dim_le_problem_dim (hf : CoverCenterHypotheses.{u}) {S : ResolutionProblem.{u}} (hWitness : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    schemeDimNat (s.obj i) ≤ S.dim :=
  hf.sequenceGeometry S hWitness s.toPrincipalization2 i (by simpa using hi)

theorem CoverCenterHypotheses.auxiliary_problem_dim_le (hf : CoverCenterHypotheses.{u}) {T S : ResolutionProblem.{u}} (hWitness : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.stage_dim_le_problem_dim hWitness s s.length le_rfl) hdim

private theorem adapted_hypersurface_congr_base_map {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : IsAdaptedHypersurface k p A m H) :
    IsAdaptedHypersurface k q A m H := by
  subst h
  exact hH

theorem CoverCenterHypotheses.adapted_hypersurface_strict_transform (hf : CoverCenterHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hWitness : T.Valid3) (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.Resolution3) (i : ℕ) (hi : i < s.toBlowupSequence2.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.stageStructureMap i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.stageStructureMap (i + 1))]
    (H : (s.toBlowupSequence2.obj2 i).IdealSheafData)
    (hH : IsAdaptedHypersurface T.base (s.stageStructureMap i) (s.ideal i) T.mult H) :
    IsAdaptedHypersurface T.base (s.stageStructureMap (i + 1)) (s.ideal (i + 1)) T.mult
      (strictTransformIdeal (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i) H) := by
  have hi' : i ≤ s.toBlowupSequence2.length := le_of_lt hi
  have hStageI := hf.stageGeometry T hWitness s i hi'
  have hStep33 := hf.stageGeometry T hWitness s (i + 1) hi
  have : CharZero T.base := hWitness.charZero
  have : AlgebraicGeometry.Smooth (s.stageStructureMap i) := hStageI.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 (i + 1)) := hStep33.is_noetherian
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toBlowupSequence2.obj2 (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.toBlowupSequence2.stepMap2 i ≫ s.stageStructureMap i) := by
    rw [← MarkedBlowupSequence.stageStructureMap_succ]
    infer_instance
  have hNormalCrossings2 : CenterHasNormalCrossings (s.stageStructureMap i) (s.toBlowupSequence2.center i) (s.boundary i) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact s.component_union_has_normal_crossings i hi
  have key := hf.fieldCompat T.base (s.stageStructureMap i)
    (s.toBlowupSequence2.stepMap2 i) (s.toBlowupSequence2.center i) (s.boundary i) hNormalCrossings2
    (s.toBlowupSequence2.step_center_spec i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    hWitness.one_le_mult (hf.orderAt_le_mult_at_resolution_stage T hWitness hSplit23 s i hi') (s.stepValid i hi)
    (s.idealStep i hi) H hH
  exact adapted_hypersurface_congr_base_map (MarkedBlowupSequence.stageStructureMap_succ s i).symm key

theorem CoverCenterHypotheses.center_normal_crossings_cons (hf : CoverCenterHypotheses.{u}) {T : ResolutionProblem.{u}}
    (s : T.Resolution3) (i : ℕ) (hi : i < s.toBlowupSequence2.length)
    [AlgebraicGeometry.Smooth (s.stageStructureMap i)]
    (H : (s.toBlowupSequence2.obj2 i).IdealSheafData)
    (N : List (s.toBlowupSequence2.obj2 i).IdealSheafData)
    (hNormalCrossings2 : IsSimpleNormalCrossings (s.stageStructureMap i) (H :: N))
    (hNC : CenterHasNormalCrossings (s.stageStructureMap i) (s.toBlowupSequence2.center i) N)
    (hHLe11 : H ≤ s.toBlowupSequence2.center i) :
    CenterHasNormalCrossings (s.stageStructureMap i) (s.toBlowupSequence2.center i) (H :: N) := by
  have hSmooth31 : AlgebraicGeometry.Smooth
      ((s.toBlowupSequence2.center i).subschemeι ≫ s.stageStructureMap i) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact s.smooth_component_union_center i hi
  exact hf.ambientGeometry T.base (s.stageStructureMap i) (s.toBlowupSequence2.center i) H N hSmooth31 hNormalCrossings2 hNC hHLe11

theorem le_smooth_center_of_support_subset {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (hDataZ : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    vanishing_ideal_support_of_smooth p Z hDataZ
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have hGc := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := hGc.mp hle
  rw [hZ'] at h2
  exact h2

theorem CoverCenterHypotheses.le_stage_center_of_support_subset (hf : CoverCenterHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hWitness : T.Valid3) (s : T.Resolution3) (i : ℕ) (hi : i < s.toBlowupSequence2.length)
    (J : (s.toBlowupSequence2.obj2 i).IdealSheafData)
    (hsupp : ((s.toBlowupSequence2.center i).support : Set ↥(s.toBlowupSequence2.obj2 i))
      ⊆ (J.support : Set ↥(s.toBlowupSequence2.obj2 i))) :
    J ≤ s.toBlowupSequence2.center i := by
  have : CharZero T.base := hWitness.charZero
  have hSmooth31 : AlgebraicGeometry.Smooth (s.stageStructureMap i) :=
    (hf.stageGeometry T hWitness s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.toBlowupSequence2.center i).subschemeι ≫ s.stageStructureMap i) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact s.smooth_component_union_center i hi
  exact le_smooth_center_of_support_subset (s.stageStructureMap i) (s.toBlowupSequence2.center i) J hc hsupp

theorem CoverCenterHypotheses.resolution_centers_reduced (hf : CoverCenterHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hWitness : T.Valid3) (s : T.Resolution3) : centersReduced s := by
  intro i hi
  exact fun J hsupp => hf.le_stage_center_of_support_subset hWitness s i hi J hsupp

theorem CoverCenterHypotheses.marked_data_centers_reduced (hf : CoverCenterHypotheses.{u}) {S : ResolutionProblem.{u}}
    (hWitness : S.Valid3) (u : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) :
    centersReduced u.toPrincipalization2 :=
  hf.resolution_centers_reduced hWitness u.toPrincipalization2

end SchemeGeometry
