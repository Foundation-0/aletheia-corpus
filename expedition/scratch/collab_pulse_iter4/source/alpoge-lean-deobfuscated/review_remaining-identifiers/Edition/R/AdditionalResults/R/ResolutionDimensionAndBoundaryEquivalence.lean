/- Reading edition
Establishes the dimension bound for resolution stages and proves that replacing a boundary
by an equivalent list preserves standardness.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.N.NormalCrossingsBlowupDimensionBound
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.T.TrivialBoundaryDivisorRemoval
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.K.KrullDimensionDropForClosedSubsets
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem schemeDimNat_eq_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    schemeDimNat X = schemeDimNat Y := by
  have f : ↥X ≃ₜ ↥Y := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  rw [schemeDimNat_eq, schemeDimNat_eq, krull_dim_eq_of_homeomorph f]

theorem stage_dimension_bound : StageDimensionBound.{u} := by
  intro T hT s i
  induction i with
  | zero =>
      intro _
      exact le_of_eq (schemeDimNat_eq_of_iso s.toBlowupSequence2.isoZero)
  | succ n ih =>
      intro hi
      have hlt : n < s.toBlowupSequence2.length := hi
      have hn : n ≤ s.toBlowupSequence2.length := Nat.le_of_lt hlt
      have hvalid := ResolutionProblem.Valid3.stageProblem_valid divisor_support_avoids_components hT s n hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (s.stageStructureMap n) :=
        hvalid.locallyOfFiniteType
      have hqc : AlgebraicGeometry.QuasiCompact (s.stageStructureMap n) :=
        hvalid.valid6
      have hStageProp : CenterHasNormalCrossings (s.stageStructureMap n) (s.toBlowupSequence2.center n) (s.boundary n) := by
        rw [MarkedBlowupSequence.stageStructureMap_eq]
        exact s.component_union_has_normal_crossings n hlt
      have hb : schemeDimNat (s.toBlowupSequence2.obj2 (n + 1)) ≤ schemeDimNat (s.toBlowupSequence2.obj2 n) :=
        blowup_scheme_dim_nat_le (s.stageStructureMap n) (s.toBlowupSequence2.stepMap2 n)
          (s.toBlowupSequence2.center n) (s.boundary n) hStageProp
          (s.toBlowupSequence2.step_center_spec n hlt)
      exact le_trans hb (ih hn)

private theorem removeUnitIdeals_eq_dropTrivial {X : Scheme.{u}} (E : List X.IdealSheafData) :
    ResolutionProblem.removeUnitIdeals E = dropTrivial E := by
  unfold ResolutionProblem.removeUnitIdeals dropTrivial
  apply List.filter_congr
  intro D _
  simp

namespace ResolutionProblem

theorem standard_under_boundary_equiv : ResolutionProblem.StandardUnderBoundaryEquiv.{u} := by
  intro T E hV hEProp
  have hSmooth : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  have h : dropTrivial T.boundary = dropTrivial E := by
    rw [← removeUnitIdeals_eq_dropTrivial, ← removeUnitIdeals_eq_dropTrivial]
    exact (ResolutionProblem.boundary_equiv_iff T.boundary E).mp hEProp
  exact ⟨hV.charZero, hV.locallyOfFiniteType, hV.ideal_ne_zero, hV.one_le_mult,
    hV.valid6, hV.smooth,
    snc_of_drop_trivial_eq T.structureMap2 T.boundary E h hV.hChart8⟩

end ResolutionProblem

end SchemeGeometry

end
