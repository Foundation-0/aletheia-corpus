/- Reading edition
Shows that each enabled recursive resolution step strictly decreases residual order and
that iteration stabilizes with residual order everywhere below the original multiplicity.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundedOrderSupremaAndMixedPowers
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.B.BoundaryFactorizationAlongBlowups
import R.AdditionalResults.M.MarkedBlowupStageTransportAndAppend
import R.AdditionalResults.M.MarkedStageCenterCertificates
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

section Transport

theorem map_comap_id_boundary (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem order_locus_comap_eq_to_hom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    orderLocus (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' orderLocus J c := by
  subst h
  simp

theorem is_standard_congr {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (ResolutionProblem.mk k A p I m E).Valid3) :
    (ResolutionProblem.mk k A q J n F).Valid3 := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem boundary_of_marked_sequence_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.boundaryList2 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [BlowupSequenceData.boundaryList_zero]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [BlowupSequenceData.boundaryList_succ, ih (Nat.le_of_lt hlt)]
      exact (s.boundaryStep i hlt).symm

end Transport

section OrderBounds

abbrev restrictAlgorithmToDimension (T : ResolutionProblem.{u}) (A : ResolutionAlgorithm.{u}) :
    (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3 :=
  fun S _ => A S

private theorem quasi_compact_of_noetherian_source {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem locally_of_finite_type_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem terminal_problem_is_standard (hBlowupHyp : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := by
  have hlen : s.length ≤ s.toPrincipalization2.length :=
    le_of_eq (MarkedBlowupSequenceData.toPrincipalization_length s).symm
  have hSmoothFinal : Smooth (s.proj s.length ≫ T.structureMap2) := by
    have h := MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hT s.toPrincipalization2
      s.length hlen
    rwa [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap] at h
  have hnz : SupportContainsNoComponent (s.ideal s.length) := by
    have h := MarkedBlowupSequence.ideal_not_contains_component divisor_support_avoids_components hT
      s.toPrincipalization2 s.length hlen
    rwa [MarkedBlowupSequenceData.toPrincipalization_ideal] at h
  have hSncFinal : IsSimpleNormalCrossings (s.proj s.length ≫ T.structureMap2) (s.boundary s.length) := by
    have h := MarkedBlowupSequence.simpleNormalCrossings_stage divisor_support_avoids_components hT s.toPrincipalization2
      s.length hlen
    rwa [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap, MarkedBlowupSequenceData.toPrincipalization_boundary] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hT s.toPrincipalization2
      s.length hlen
    rwa [MarkedBlowupSequenceData.toPrincipalization_modelOver] at h
  exact ⟨hT.charZero, locally_of_finite_type_of_smooth _ hSmoothFinal, hnz, hT.one_le_mult,
    quasi_compact_of_noetherian_source _ hno, hSmoothFinal, hSncFinal⟩

theorem terminal_problem_dim_le (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (terminalResolutionProblem T s J μ).dim ≤ T.dim := by
  rw [terminal_problem_dim]
  have hlen : s.length ≤ s.toPrincipalization2.length :=
    le_of_eq (MarkedBlowupSequenceData.toPrincipalization_length s).symm
  have h := hG.monomialData.stageProperty2 T hT s.toPrincipalization2 s.length hlen
  rwa [MarkedBlowupSequenceData.toPrincipalization_modelOver] at h

theorem terminal_boundary_factorization (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    BoundaryFactorization (s.boundary s.length) (s.ideal s.length)
      (boundaryMonomialPart (s.boundary s.length) (s.ideal s.length)) (terminalResidualIdeal T s) := by
  have h := hG.canonical_boundary_factorization (terminalResolutionProblem T s (s.ideal s.length) T.mult)
    (terminal_problem_is_standard hG hT s)
  exact h

theorem terminal_residual_order_bounded (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), orderAt (terminalResidualIdeal T s) x ≤ (B : ℕ∞) := by
  have hTerminalSpec := terminal_problem_is_standard hG hT s
  have hnz : SupportContainsNoComponent (s.ideal s.length) := hTerminalSpec.ideal_ne_zero
  have hsplit := terminal_boundary_factorization hG hT s
  have hResidualNoComp : SupportContainsNoComponent (terminalResidualIdeal T s) :=
    hsplit.residual_contains_no_component hnz
  exact hG.monomialData.idealProperty (terminalResolutionProblem T s (s.ideal s.length) T.mult) hTerminalSpec
    (terminalResidualIdeal T s) hResidualNoComp

theorem order_at_le_terminal_residual_order (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    orderAt (terminalResidualIdeal T s) x ≤ ((terminalResidualOrder T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := terminal_residual_order_bounded hG hT s
  have h : terminalResidualOrder T s = orderSup (terminalResidualIdeal T s) := rfl
  rw [h]
  exact order_at_le_order_sup (terminalResidualIdeal T s) hB x

abbrev terminalResidualProblem (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) : ResolutionProblem.{u} :=
  terminalResolutionProblem T s (terminalResidualIdeal T s) (terminalResidualOrder T s)

theorem terminal_residual_problem_standard (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : ResidualStepEnabled T s) :
    (terminalResidualProblem T s).Valid3 := by
  have hbase : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have hsplit : BoundaryFactorization (s.boundary s.length) (s.ideal s.length)
      (boundaryMonomialPart (s.boundary s.length) (s.ideal s.length)) (terminalResidualIdeal T s) :=
    terminal_boundary_factorization hG hT s
  have hIdealNoComp : SupportContainsNoComponent (s.ideal s.length) := hbase.ideal_ne_zero
  have hnz : SupportContainsNoComponent (terminalResidualIdeal T s) :=
    hsplit.residual_contains_no_component hIdealNoComp
  have hOneLeOrder : 1 ≤ terminalResidualOrder T s :=
    le_trans hT.one_le_mult ((residual_step_enabled_iff T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.locallyOfFiniteType, hnz, hOneLeOrder, hbase.valid6, hbase.smooth,
    hbase.hChart8⟩

end OrderBounds

section Round

theorem recursive_residual_sequence_admissible (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    (MarkedBlowupSequenceData.ofMarkedSequence
          (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
            (terminal_problem_dim_le hG hT s _ _))).toBlowupSequenceData.MarkedAdmissible
      (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ terminalResidualOrder T s := ((residual_step_enabled_iff T s).1 hcont).1
  have hTop : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have haux : (terminalResidualProblem T s).Valid3 := terminal_residual_problem_standard hG hT s hcont
  have hsplit : BoundaryFactorization (s.boundary s.length) (s.ideal s.length)
      (boundaryMonomialPart (s.boundary s.length) (s.ideal s.length)) (terminalResidualIdeal T s) :=
    terminal_boundary_factorization hG hT s
  have hDimLe17 : (terminalResidualProblem T s).dim ≤ n :=
    le_trans (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)) hdim
  have hOrderBounded4 : (terminalResidualProblem T s).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff (terminalResidualProblem T s)).2 fun x =>
      order_at_le_terminal_residual_order hG hT s x
  have hSplit23 := hspec.order_le (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4
  exact markedAdmissible_of_bounded_order hG hTop hsplit hμ
    (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
      (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))) hSplit23

def remarkedResidualSequence (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    MarkedBlowupSequenceData (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  BlowupSequenceData.toMarked
    (MarkedBlowupSequenceData.ofMarkedSequence
        (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
          (terminal_problem_dim_le hG hT s _ _))).toBlowupSequenceData
    (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length)
    (recursive_residual_sequence_admissible hG hspec hT hdim s hcont)

@[simp]
theorem remarked_residual_sequence_length (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    (remarkedResidualSequence hG hspec hT hdim s hcont).length =
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
        (terminal_problem_dim_le hG hT s _ _)).length := by
  exact MarkedBlowupSequenceData.ofMarkedSequence_length
    (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
      (terminal_problem_dim_le hG hT s _ _))

private theorem order_locus_nonempty_comap_iso {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (hNonzero : (orderLocus N c).Nonempty) :
    (orderLocus (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := hNonzero
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := image_order_locus_smooth_pullback k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem recursive_residual_length_pos (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    0 < (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
      (terminal_problem_dim_le hG hT s _ _)).length := by
  have haux : (terminalResidualProblem T s).Valid3 := terminal_residual_problem_standard hG hT s hcont
  have hDimLe17 : (terminalResidualProblem T s).dim ≤ n :=
    le_trans (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)) hdim
  have hOrderBounded4 : (terminalResidualProblem T s).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff (terminalResidualProblem T s)).2 fun x =>
      order_at_le_terminal_residual_order hG hT s x
  have key : 0 < (A (terminalResidualProblem T s)).length := by
    by_contra hResidualZero
    have hlen : (A (terminalResidualProblem T s)).length = 0 := by omega
    have hres := hspec.output_satisfies_requirement (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4
    rw [MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top] at hres
    rw [MarkedBlowupSequence.final_ideal_def] at hres
    rw [hlen] at hres
    rw [MarkedBlowupSequence.boundary5] at hres
    have := haux.charZero
    have hAuxSmooth : AlgebraicGeometry.Smooth ((A (terminalResidualProblem T s)).stageStructureMap 0) :=
      MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components haux
        (A (terminalResidualProblem T s)) 0 (Nat.zero_le _)
    have hNonzero : (orderLocus ((terminalResidualProblem T s).ideal.comap
        (A (terminalResidualProblem T s)).isoZero.hom) (terminalResidualProblem T s).mult).Nonempty :=
      order_locus_nonempty_comap_iso ((A (terminalResidualProblem T s)).stageStructureMap 0) hAuxSmooth
        (A (terminalResidualProblem T s)).isoZero (terminalResidualProblem T s).ideal
        (terminalResidualProblem T s).mult (((residual_step_enabled_iff T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp hNonzero)
  exact key

theorem residual_step_eq_append (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : ResidualStepEnabled T s) :
    residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s =
      s.append4 (remarkedResidualSequence hG hspec hT hdim s hcont) hinv := by
  have h := append_recursive_of_compatible hinv T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
    (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))
    (recursive_residual_sequence_admissible hG hspec hT hdim s hcont)
  exact h

private theorem residual_ideal_comap_eq_to_hom {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    residualPart (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (residualPart F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [map_comap_id_boundary]
  simp

theorem terminal_residual_ideal_append (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.append4 t hinv).obj (s.append4 t hinv).length = t.obj t.length) :
    terminalResidualIdeal T (s.append4 t hinv) =
      (residualPart (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : MarkedBlowupStage.{u} T.base,
      D = (s.append4 t hinv).stage5 (s.append4 t hinv).length →
      ∀ hh : D.scheme3 = t.obj t.length,
        residualPart D.boundary D.ideal =
          (residualPart (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [MarkedBlowupSequenceData.append_stage_final_of_pos s t hinv ht]
    intro hh
    simp only [MarkedBlowupStage.transport_ideal, MarkedBlowupStage.transport_boundary]
    exact residual_ideal_comap_eq_to_hom hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.append4 t hinv).stage5 (s.append4 t hinv).length) rfl h

private def residualOrderOfData {k : Type u} [Field k] (D : MarkedBlowupStage.{u} k) : ℕ :=
  orderSup (residualPart D.boundary D.ideal)

private theorem residual_order_transport_eq_to_iso {k : Type u} [Field k] (D : MarkedBlowupStage.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.scheme3) :
    residualOrderOfData (D.transport (eqToIso hY)) = residualOrderOfData D := by
  subst hY
  rw [eqToIso_refl, MarkedBlowupStage.transport_refl]

private theorem boundary_factorization_congr {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : BoundaryFactorization F J M N) : BoundaryFactorization E I M N := by
  subst hE
  subst hI
  exact h

private theorem transform_of_marked_sequence_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.controlledIdeal J c i
      = MarkedBlowupSequence.controlledTransform s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.obj2 i).IdealSheafData =>
          divideByIdealPower (Z.comap (s.stepMap2 i)) (s.exceptionalIdeal2 i) c) ih

private theorem remarked_residual_length_pos (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    0 < (remarkedResidualSequence hG hspec hT hdim s hcont).length := by
  rw [remarked_residual_sequence_length hG hspec hT hdim s hcont]
  exact recursive_residual_length_pos hG hspec hT hdim s hcont

private theorem remarked_residual_boundary_eq (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    (remarkedResidualSequence hG hspec hT hdim s hcont).boundary
        (remarkedResidualSequence hG hspec hT hdim s hcont).length
      = (A (terminalResidualProblem T s)).boundary (A (terminalResidualProblem T s)).length :=
  boundary_of_marked_sequence_eq (A (terminalResidualProblem T s)) (A (terminalResidualProblem T s)).length le_rfl

private theorem remarked_residual_ideal_eq_transform (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    (remarkedResidualSequence hG hspec hT hdim s hcont).ideal (remarkedResidualSequence hG hspec hT hdim s hcont).length
      = MarkedBlowupSequence.controlledTransform (A (terminalResidualProblem T s))
          (terminalResolutionProblem T s (s.ideal s.length) T.mult).ideal
          (terminalResolutionProblem T s (s.ideal s.length) T.mult).mult
          (A (terminalResidualProblem T s)).length :=
  transform_of_marked_sequence_eq
    (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
      (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)))
    (s.ideal s.length) T.mult
    (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
      (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))).length

private theorem remarked_residual_part_eq (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    residualPart
        ((remarkedResidualSequence hG hspec hT hdim s hcont).boundary
          (remarkedResidualSequence hG hspec hT hdim s hcont).length)
        ((remarkedResidualSequence hG hspec hT hdim s hcont).ideal
          (remarkedResidualSequence hG hspec hT hdim s hcont).length)
      = (A (terminalResidualProblem T s)).ideal (A (terminalResidualProblem T s)).length := by
  have hMultLe3 : T.mult ≤ terminalResidualOrder T s := ((residual_step_enabled_iff T s).1 hcont).1
  have hTop : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have haux : (terminalResidualProblem T s).Valid3 := terminal_residual_problem_standard hG hT s hcont
  have hsplit : BoundaryFactorization (s.boundary s.length) (s.ideal s.length)
      (boundaryMonomialPart (s.boundary s.length) (s.ideal s.length)) (terminalResidualIdeal T s) :=
    terminal_boundary_factorization hG hT s
  have hDimLe17 : (terminalResidualProblem T s).dim ≤ n :=
    le_trans (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)) hdim
  have hOrderBounded4 : (terminalResidualProblem T s).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff (terminalResidualProblem T s)).2 fun x =>
      order_at_le_terminal_residual_order hG hT s x
  have hOrderLe := hspec.order_le (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4
  have hAuxResult := (boundaryFactorization_along_sequence hG hTop hsplit hMultLe3 (A (terminalResidualProblem T s)) hOrderLe
      (A (terminalResidualProblem T s)).length le_rfl).1
  have hvalid := terminal_problem_is_standard hG hTop (remarkedResidualSequence hG hspec hT hdim s hcont)
  exact hG.residual_part_eq_of_boundary_factorization _ hvalid _ _
    (boundary_factorization_congr (remarked_residual_boundary_eq hG hspec hT hdim s hcont)
      (remarked_residual_ideal_eq_transform hG hspec hT hdim s hcont) hAuxResult)

private theorem recursive_terminal_order_lt (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) :
    orderSup ((A (terminalResidualProblem T s)).ideal (A (terminalResidualProblem T s)).length)
      < terminalResidualOrder T s := by
  have hMultLe3 : T.mult ≤ terminalResidualOrder T s := ((residual_step_enabled_iff T s).1 hcont).1
  have hOneLeOrder2 : 1 ≤ terminalResidualOrder T s := le_trans hT.one_le_mult hMultLe3
  have haux : (terminalResidualProblem T s).Valid3 := terminal_residual_problem_standard hG hT s hcont
  have hDimLe17 : (terminalResidualProblem T s).dim ≤ n :=
    le_trans (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)) hdim
  have hOrderBounded4 : (terminalResidualProblem T s).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff (terminalResidualProblem T s)).2 fun x =>
      order_at_le_terminal_residual_order hG hT s x
  have hres := hspec.output_satisfies_requirement (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4
  rw [MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top, MarkedBlowupSequence.final_ideal_def] at hres
  exact orderSup_lt_of_orderLocus_empty (A (terminalResidualProblem T s))
    (hspec.order_le (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4) hres hOneLeOrder2

theorem residual_step_order_lt (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : ResidualStepEnabled T s) :
    terminalResidualOrder T (residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s) < terminalResidualOrder T s := by
  have ht : 0 < (remarkedResidualSequence hG hspec hT hdim s hcont).length :=
    remarked_residual_length_pos hG hspec hT hdim s hcont
  have hconv : terminalResidualOrder T (s.append4 (remarkedResidualSequence hG hspec hT hdim s hcont) hinv)
      = orderSup (residualPart
          ((remarkedResidualSequence hG hspec hT hdim s hcont).boundary
            (remarkedResidualSequence hG hspec hT hdim s hcont).length)
          ((remarkedResidualSequence hG hspec hT hdim s hcont).ideal
            (remarkedResidualSequence hG hspec hT hdim s hcont).length)) := by
    show residualOrderOfData ((s.append4 (remarkedResidualSequence hG hspec hT hdim s hcont) hinv).stage5
      (s.append4 (remarkedResidualSequence hG hspec hT hdim s hcont) hinv).length) = _
    rw [MarkedBlowupSequenceData.append_stage_final_of_pos s (remarkedResidualSequence hG hspec hT hdim s hcont) hinv ht]
    exact residual_order_transport_eq_to_iso _ _
  rw [residual_step_eq_append hG hinv hspec hT hdim s hcont, hconv,
    remarked_residual_part_eq hG hspec hT hdim s hcont]
  exact recursive_terminal_order_lt hG hspec hT hdim s hcont

end Round

section ResolutionSequence

private theorem terminal_residual_order_trivial (T : ResolutionProblem.{u}) :
    terminalResidualOrder T (trivialMarkedData T.structureMap2 T.ideal T.mult T.boundary) =
      orderSup (residualPart T.boundary T.ideal) := by
  rfl

private theorem residual_order_add_le_of_enabled_up_to (hG : ResolutionBlowupHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) (N : ℕ)
    (hEnabled : ∀ f : ℕ, f ≤ N → ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f)) (f : ℕ) :
    f ≤ N →
      terminalResidualOrder T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f) + f ≤
        orderSup (residualPart T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : terminalResidualOrder T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) 0) =
          orderSup (residualPart T.boundary T.ideal) := by
        rw [residual_loop_zero hinv T (restrictAlgorithmToDimension T A)]
        exact terminal_residual_order_trivial T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := hEnabled f hf'
      have hAlgSpec := residual_loop_succ_of_enabled hinv T (restrictAlgorithmToDimension T A) f hc
      have hlt := residual_step_order_lt hG hinv hspec hT hdim
        (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f) hc
      have hIndHyp := ih hf'
      rw [hAlgSpec]
      omega

theorem residual_step_enabled_of_le (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3) {f g : ℕ} (hgf : g ≤ f)
    (h : ResidualStepEnabled T (iterateGlobalResidualOrder hinv T rc f)) :
    ResidualStepEnabled T (iterateGlobalResidualOrder hinv T rc g) := by
  by_contra hn
  have he := residual_loop_stable_of_disabled hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem residual_order_add_iterations_le (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f)) :
    terminalResidualOrder T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f) + f ≤
      orderSup (residualPart T.boundary T.ideal) :=
  residual_order_add_le_of_enabled_up_to hG hinv hspec hT hdim f
    (fun _g hg => residual_step_enabled_of_le hinv T (restrictAlgorithmToDimension T A) hg hcont) f le_rfl

theorem final_residual_step_disabled (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) :
    ¬ ResidualStepEnabled T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) := by
  intro hcont
  rw [residual_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)] at hcont
  have hEnabled : ∀ f : ℕ, f ≤ orderSup (residualPart T.boundary T.ideal) + 1 →
      ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f) := by
    intro f hf
    by_contra hnc
    have he := residual_loop_stable_of_disabled hinv T (restrictAlgorithmToDimension T A) f hnc
      (orderSup (residualPart T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := residual_order_add_le_of_enabled_up_to hG hinv hspec hT hdim
    (orderSup (residualPart T.boundary T.ideal) + 1) hEnabled
    (orderSup (residualPart T.boundary T.ideal) + 1) le_rfl
  omega

theorem residual_iteration_stabilizes (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : orderSup (residualPart T.boundary T.ideal) + 1 ≤ g) :
    iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) g = globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A) := by
  have hnc : ¬ ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A)
      (orderSup (residualPart T.boundary T.ideal) + 1)) := by
    rw [← residual_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)]
    exact final_residual_step_disabled hG hinv hspec hT hdim
  rw [residual_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)]
  exact residual_loop_stable_of_disabled hinv T (restrictAlgorithmToDimension T A)
    (orderSup (residualPart T.boundary T.ideal) + 1) hnc g hg

private theorem step_condition_of_nonempty_center {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : MarkedBlowupSequenceData p I m E) (μ i : ℕ)
    (hNonzero : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (hStageHyp2 : CenterCondition (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.toPrincipalization2.boundarySupport i) (t.center i)) :
    StageCenterCertificate μ (t.stage5 i) := by
  refine ⟨hNonzero, ?_⟩
  rw [MarkedBlowupSequenceData.stage_boundary_support_eq]
  exact hStageHyp2

private theorem remarked_residual_step_condition (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : ResidualStepEnabled T s) (i : ℕ)
    (hi : i < (remarkedResidualSequence hG hspec hT hdim s hcont).length) :
    StageCenterCertificate T.mult ((remarkedResidualSequence hG hspec hT hdim s hcont).stage5 i) := by
  have haux : (terminalResidualProblem T s).Valid3 := terminal_residual_problem_standard hG hT s hcont
  have hDimLe17 : (terminalResidualProblem T s).dim ≤ n :=
    le_trans (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)) hdim
  have hOrderBounded4 : (terminalResidualProblem T s).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff (terminalResidualProblem T s)).2 fun x =>
      order_at_le_terminal_residual_order hG hT s x
  have hMultLe3 : T.mult ≤ terminalResidualOrder T s := ((residual_step_enabled_iff T s).1 hcont).1
  have hTop : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have hsplit := terminal_boundary_factorization hG hT s
  have hSplit23 := hspec.order_le (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4
  have hCert := hspec.cert (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4
  have hNonzero := hspec.center_nonempty (terminalResidualProblem T s) haux hDimLe17 hOrderBounded4
  rw [remarked_residual_sequence_length hG hspec hT hdim s hcont] at hi
  have hprinc := centerCondition_of_auxiliary hG hTop hsplit hMultLe3
    (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
      (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))) hSplit23 hCert i hi
  have hidl : (remarkedResidualSequence hG hspec hT hdim s hcont).ideal i =
      MarkedBlowupSequence.controlledTransform
        (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
          (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)))
        (s.ideal s.length) T.mult i :=
    transform_of_marked_sequence_eq
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
        (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s)))
      (s.ideal s.length) T.mult i
  have hProjEq : (remarkedResidualSequence hG hspec hT hdim s hcont).proj i =
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
        (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))).structureMap2 i :=
    BlowupSequenceData.ofBlowupSequence_proj
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
        (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))).toBlowupSequence2 i
  have hBoundaryEq : (remarkedResidualSequence hG hspec hT hdim s hcont).toPrincipalization2.boundary i =
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
        (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))).boundary i := by
    rw [MarkedBlowupSequenceData.toPrincipalization_boundary]
    exact boundary_of_marked_sequence_eq
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
        (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))) i (le_of_lt hi)
  have hloc : (remarkedResidualSequence hG hspec hT hdim s hcont).toPrincipalization2.boundarySupport i =
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
        (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))).boundarySupport i := by
    apply Set.ext
    intro x
    rw [MarkedBlowupSequence.mem_boundary_support_iff
      (remarkedResidualSequence hG hspec hT hdim s hcont).toPrincipalization2 i x]
    constructor
    · intro hx
      rw [hBoundaryEq] at hx
      exact (MarkedBlowupSequence.mem_boundary_support_iff
        (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
          (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))) i x).2 hx
    · intro hx
      have hx' := (MarkedBlowupSequence.mem_boundary_support_iff
        (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s)
          (terminal_problem_dim_le hG hT s (terminalResidualIdeal T s) (terminalResidualOrder T s))) i x).1 hx
      rw [← hBoundaryEq] at hx'
      exact hx'
  refine step_condition_of_nonempty_center (remarkedResidualSequence hG hspec hT hdim s hcont) T.mult i (hNonzero i hi) ?_
  rw [hProjEq, hidl, hloc]
  exact hprinc

private theorem residual_iteration_step_condition (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).length,
      StageCenterCertificate T.mult ((iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).stage5 i) := by
  induction f with
  | zero =>
      intro i hi
      rw [residual_loop_zero hinv T (restrictAlgorithmToDimension T A)] at hi
      rw [trivialMarkedData_length] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f)
      · have he : iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) (f + 1) =
            (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).append4
              (remarkedResidualSequence hG hspec hT hdim (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f) hc) hinv := by
          rw [residual_loop_succ_of_enabled hinv T (restrictAlgorithmToDimension T A) f hc,
            residual_step_eq_append hG hinv hspec hT hdim (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f) hc]
        rw [he]
        intro i hi
        exact MarkedBlowupSequenceData.append_preserves_stage_property _ _ hinv
          (fun D => StageCenterCertificate T.mult D)
          (stage_center_certificate_iso_invariant hG.auxiliary_divisor_iso_transport T.mult) ih
          (fun j hj => remarked_residual_step_condition hG hspec hT hdim _ hc j hj) i hi
      · rw [residual_loop_succ_of_disabled hinv T (restrictAlgorithmToDimension T A) f hc]
        exact ih

theorem final_residual_step_condition (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).length) :
    StageCenterCertificate T.mult ((globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).stage5 i) := by
  rw [residual_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)] at hi ⊢
  exact residual_iteration_step_condition hG hinv hspec hT hdim _ i hi

theorem final_residual_order_at_lt_mult (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n)
    (x : ↥((globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).obj (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).length)) :
    orderAt (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).obj (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).length),
      orderAt (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) y ≤
        ((terminalResidualOrder T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) : ℕ) : ℕ∞) :=
    fun y => order_at_le_terminal_residual_order hG hT (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) y
  have : Nonempty
      ↥((globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).obj (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).length) := ⟨x⟩
  have hNonzero : (orderLocus (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)))
      (orderSup (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))))).Nonempty :=
    order_locus_order_sup_nonempty (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) hB
  have hnc : ¬ ResidualStepEnabled T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) :=
    final_residual_step_disabled hG hinv hspec hT hdim
  rw [residual_step_enabled_iff] at hnc
  have hmax : terminalResidualOrder T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) =
      orderSup (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) := rfl
  have hlt : orderSup (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact hNonzero⟩
  exact order_at_lt_of_order_sup_lt (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) hB hlt x

end ResolutionSequence

end SchemeGeometry

end
