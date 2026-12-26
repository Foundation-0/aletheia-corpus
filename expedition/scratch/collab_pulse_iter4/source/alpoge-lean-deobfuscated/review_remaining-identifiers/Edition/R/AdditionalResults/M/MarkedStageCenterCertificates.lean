/- Reading edition
Defines boundary support and nonempty center certificates for marked blowup stages,
establishes isomorphism invariance, and transfers stage certificates to the associated
sequence.
-/

import Mathlib
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionTransportByIsomorphisms
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.M.MarkedBlowupStageTransportAndAppend
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace MarkedBlowupStage

variable {k : Type u} [Field k]

def boundarySupport2 (D : MarkedBlowupStage.{u} k) : Set ↥D.scheme3 :=
  {x : ↥D.scheme3 | ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.scheme3)}

theorem mem_boundary_support_iff2 (D : MarkedBlowupStage.{u} k) (x : ↥D.scheme3) :
    x ∈ D.boundarySupport2 ↔ ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.scheme3) :=
  Iff.rfl

end MarkedBlowupStage

theorem mem_comap_support_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    (J : Y.IdealSheafData) (x : ↥X) :
    x ∈ (J.comap f).support ↔ f.base x ∈ J.support := by
  simp only [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

namespace MarkedBlowupStage

variable {k : Type u} [Field k]

theorem boundary_support_transport_iso (D : MarkedBlowupStage.{u} k) {A : Scheme.{u}} (e : A ≅ D.scheme3) :
    (D.transport e).boundarySupport2 = e.hom.base ⁻¹' D.boundarySupport2 := by
  ext x
  constructor
  · rintro ⟨J, hJMem, hx⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hJMem
    exact ⟨K, hK, (mem_comap_support_iff e.hom K x).1 hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.comap e.hom, List.mem_map.2 ⟨K, hK, rfl⟩,
      (mem_comap_support_iff e.hom K x).2 hx⟩

end MarkedBlowupStage

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem stage_boundary_support_eq (s : MarkedBlowupSequenceData p I m E) (i : ℕ) :
    (s.stage5 i).boundarySupport2 = s.toPrincipalization2.boundarySupport i := by
  ext x
  refine Iff.trans (MarkedBlowupStage.mem_boundary_support_iff2 (s.stage5 i) x) ?_
  exact (MarkedBlowupSequence.mem_boundary_support_iff s.toPrincipalization2 i x).symm

end MarkedBlowupSequenceData

structure StageCenterCertificate {k : Type u} [Field k] (μ : ℕ) (D : MarkedBlowupStage.{u} k) : Prop where
  center_nonempty : (↑D.center.support : Set ↥D.scheme3).Nonempty
  cert : CenterCondition D.scheme3 D.structureMap2 D.ideal μ D.boundarySupport2 D.center

theorem stage_center_certificate_iso_invariant {k : Type u} [Field k] (hT : AuxiliaryDivisorIsoTransport.{u}) (μ : ℕ) :
    IsIsoInvariant (fun D : MarkedBlowupStage.{u} k => StageCenterCertificate μ D) := by
  intro D A e hD
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.center_nonempty
    refine ⟨e.inv.base x, ?_⟩
    have key : e.hom.base (e.inv.base x) = x := by
      simp
    have hmem : e.hom.base (e.inv.base x) ∈ D.center.support := by
      rw [key]; exact hx
    exact (mem_comap_support_iff e.hom D.center (e.inv.base x)).2 hmem
  · have hCert := CenterCondition.comap_iso hT e hD.cert
    rw [MarkedBlowupStage.boundary_support_transport_iso]
    exact hCert

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem sequence_centers_of_stage_certificates (s : MarkedBlowupSequenceData p I m E) (μ : ℕ)
    (hs : ∀ i < s.toBlowupSequenceData.length, StageCenterCertificate μ (s.stage5 i)) :
    (∀ i < s.toPrincipalization2.length,
        (↑(s.toPrincipalization2.center i).support : Set ↥(s.toPrincipalization2.obj2 i)).Nonempty) ∧
      (∀ i < s.toPrincipalization2.length,
        CenterCondition (s.toPrincipalization2.obj2 i) (s.toPrincipalization2.stageStructureMap i) (s.toPrincipalization2.ideal i) μ
          (s.toPrincipalization2.boundarySupport i) (s.toPrincipalization2.center i)) := by
  constructor
  · intro i hi
    have hi' : i < s.toBlowupSequenceData.length := by
      rw [← s.toPrincipalization_length]; exact hi
    exact (hs i hi').center_nonempty
  · intro i hi
    have hi' : i < s.toBlowupSequenceData.length := by
      rw [← s.toPrincipalization_length]; exact hi
    have h := (hs i hi').cert
    rw [s.stage_boundary_support_eq i] at h
    rw [toPrincipalization_stageStructureMap]
    exact h

end MarkedBlowupSequenceData

end SchemeGeometry

end
