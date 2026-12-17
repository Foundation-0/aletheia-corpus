/- Reading edition
Under a component avoidance hypothesis, proves that each stage of a standard resolution
problem remains standard and formulates a separate bound on stage dimensions.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem simpleNormalCrossings_comap_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : IsSimpleNormalCrossings q L) :
    IsSimpleNormalCrossings (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [simple_normal_crossings_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact CenterIsoTransport.smooth_cartier_divisor_comap_iso q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      EtaleCoordinateChart.transport q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti htj
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti htj
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrictIdeal_comap, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [restrictIdeal_comap, hsome i hi' t ht, EtaleCoordinateChart.transported_chart_coordIdeal]

namespace MarkedBlowupSequence

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem stageStructureMap_zero (s : MarkedBlowupSequence p I m E) :
    s.stageStructureMap 0 = s.toBlowupSequence2.isoZero.hom ≫ p := by
  rw [MarkedBlowupSequence.stageStructureMap_eq, MarkedBlowupSequence.stage_map_zero]

theorem stageStructureMap_succ (s : MarkedBlowupSequence p I m E) (i : ℕ) :
    s.stageStructureMap (i + 1) = s.toBlowupSequence2.stepMap2 i ≫ s.stageStructureMap i := by
  have h : s.toBlowupSequence2.stepMap2 i ≫ s.toBlowupSequence2.structureMap2 i
      = s.toBlowupSequence2.structureMap2 (i + 1) := by
    rw [s.toBlowupSequence2.step_eq_transition i]
    exact s.toBlowupSequence2.transition_comp_structure_map (Nat.le_succ i)
  rw [MarkedBlowupSequence.stageStructureMap_eq, MarkedBlowupSequence.stageStructureMap_eq, ← h, Category.assoc]

theorem isNoetherian_modelOver (hResolution5 : DivisorSupportAvoidsComponents.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : T.Resolution3) (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian
      exact noetherian_of_iso s.toBlowupSequence2.isoZero.symm
  | succ n ih =>
      have hn : n < s.toBlowupSequence2.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 n) := ih (le_of_lt hn)
      exact noetherian_of_blowup (s.toBlowupSequence2.step_center_spec n hn)

end MarkedBlowupSequence

private theorem smooth_and_snc_at_stages (hCartier2 : DivisorSupportAvoidsComponents.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : T.Resolution3) :
    ∀ i : ℕ, i ≤ s.toBlowupSequence2.length →
      AlgebraicGeometry.Smooth (s.stageStructureMap i) ∧ IsSimpleNormalCrossings (s.stageStructureMap i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [MarkedBlowupSequence.stageStructureMap_zero]
        infer_instance
      · rw [MarkedBlowupSequence.stageStructureMap_zero, s.boundary_zero]
        exact simpleNormalCrossings_comap_iso T.structureMap2 s.toBlowupSequence2.isoZero T.boundary hT.hChart8
  | succ n ih =>
      intro hn
      have hn' : n < s.toBlowupSequence2.length := hn
      obtain ⟨hSmooth31, hNormalCrossings2⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.stageStructureMap n) := hSmooth31
      have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 (n + 1)) :=
        MarkedBlowupSequence.isNoetherian_modelOver hCartier2 hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.toBlowupSequence2.obj2 (n + 1)) := inferInstance
      have hπ := s.toBlowupSequence2.step_center_spec n hn'
      have hStageProp : CenterHasNormalCrossings (s.stageStructureMap n) (s.toBlowupSequence2.center n) (s.boundary n) := by
        rw [MarkedBlowupSequence.stageStructureMap_eq]
        exact s.component_union_has_normal_crossings n hn'
      refine ⟨?_, ?_⟩
      · rw [MarkedBlowupSequence.stageStructureMap_succ]
        exact smooth_blowup_of_normal_crossings hStageProp hπ
      · rw [MarkedBlowupSequence.stageStructureMap_succ, s.boundaryStep n hn']
        exact simple_normal_crossings_blowup (s.stageStructureMap n) (s.toBlowupSequence2.stepMap2 n)
          (s.toBlowupSequence2.center n) (s.boundary n) hπ hNormalCrossings2 hStageProp

namespace MarkedBlowupSequence

theorem smooth_stageStructureMap (hCartier2 : DivisorSupportAvoidsComponents.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : T.Resolution3) (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    AlgebraicGeometry.Smooth (s.stageStructureMap i) :=
  (smooth_and_snc_at_stages hCartier2 hT s i hi).1

theorem simpleNormalCrossings_stage (hCartier2 : DivisorSupportAvoidsComponents.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : T.Resolution3) (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    IsSimpleNormalCrossings (s.stageStructureMap i) (s.boundary i) :=
  (smooth_and_snc_at_stages hCartier2 hT s i hi).2

theorem smooth_proj_comp_structureMap (hCartier2 : DivisorSupportAvoidsComponents.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : T.Resolution3) (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    AlgebraicGeometry.Smooth (s.toBlowupSequence2.structureMap2 i ≫ T.structureMap2) := by
  rw [← MarkedBlowupSequence.stageStructureMap_eq]
  exact smooth_stageStructureMap hCartier2 hT s i hi

theorem snc_proj_comp_structureMap (hCartier2 : DivisorSupportAvoidsComponents.{u})
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (s : T.Resolution3) (i : ℕ)
    (hi : i ≤ s.toBlowupSequence2.length) :
    IsSimpleNormalCrossings (s.toBlowupSequence2.structureMap2 i ≫ T.structureMap2) (s.boundary i) := by
  rw [← MarkedBlowupSequence.stageStructureMap_eq]
  exact simpleNormalCrossings_stage hCartier2 hT s i hi

end MarkedBlowupSequence

def StageDimensionBound : Prop :=
  ∀ T : ResolutionProblem.{u}, T.Valid3 → ∀ (s : T.Resolution3) (i : ℕ), i ≤ s.toBlowupSequence2.length →
    schemeDimNat (s.toBlowupSequence2.obj2 i) ≤ T.dim

namespace ResolutionProblem

def stageProblem (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) : ResolutionProblem.{u} where
  base := T.base
  instField := T.instField
  scheme := s.toBlowupSequence2.obj2 i
  structureMap2 := s.stageStructureMap i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem stageProblem_base (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    (T.stageProblem s i).base = T.base := rfl

@[simp]
theorem stageProblem_scheme (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    (T.stageProblem s i).scheme = s.toBlowupSequence2.obj2 i := rfl

@[simp]
theorem stageProblem_structureMap (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    (T.stageProblem s i).structureMap2 = s.stageStructureMap i := rfl

@[simp]
theorem stageProblem_ideal (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    (T.stageProblem s i).ideal = s.ideal i := rfl

@[simp]
theorem stageProblem_mult (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    (T.stageProblem s i).mult = T.mult := rfl

@[simp]
theorem stageProblem_boundary (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    (T.stageProblem s i).boundary = s.boundary i := rfl

@[simp]
theorem stageProblem_dim (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    (T.stageProblem s i).dim = schemeDimNat (s.toBlowupSequence2.obj2 i) := rfl

theorem Valid3.stageProblem_valid (hCartier2 : DivisorSupportAvoidsComponents.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : T.Resolution3) (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    (T.stageProblem s i).Valid3 := by
  obtain ⟨hSmooth31, hNormalCrossings2⟩ := smooth_and_snc_at_stages hCartier2 hT s i hi
  have : AlgebraicGeometry.Smooth (s.stageStructureMap i) := hSmooth31
  have : AlgebraicGeometry.IsNoetherian (s.toBlowupSequence2.obj2 i) :=
    MarkedBlowupSequence.isNoetherian_modelOver hCartier2 hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.toBlowupSequence2.obj2 i) := inferInstance
  refine
    { charZero := hT.charZero
      locallyOfFiniteType := ?_
      ideal_ne_zero := MarkedBlowupSequence.ideal_not_contains_component hCartier2 hT s i hi
      one_le_mult := hT.one_le_mult
      valid6 := ?_
      smooth := hSmooth31
      hChart8 := hNormalCrossings2 }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.stageStructureMap i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.stageStructureMap i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem stageProblem_dim_le (hdim : StageDimensionBound.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (s : T.Resolution3) (i : ℕ) (hi : i ≤ s.toBlowupSequence2.length) :
    (T.stageProblem s i).dim ≤ T.dim :=
  hdim T hT s i hi

end ResolutionProblem

end SchemeGeometry

end
