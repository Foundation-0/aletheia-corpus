/- Reading edition
Shows that enabled mixed resolution steps strictly decrease residual order on the marked
locus and that iteration yields a terminal problem monomial on its order locus.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundedOrderSupremaAndMixedPowers
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.B.BoundaryFactorizationAlongBlowups
import R.AdditionalResults.M.MixedPowerTransformFactorization
import R.AdditionalResults.M.MarkedBlowupStageTransportAndAppend
import R.AdditionalResults.M.MarkedStageCenterCertificates
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

section LocalCoordinates2

abbrev mixedPowerProblem (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) : ResolutionProblem.{u} :=
  terminalResolutionProblem T s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)

theorem terminal_residual_order_le (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    ∀ x ∈ orderLocus (s.ideal s.length) T.mult,
      orderAt (terminalResidualIdeal T s) x ≤ ((residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := terminal_residual_order_bounded hG hT s
  intro x hx
  have h := order_at_le_order_sup_on (terminalResidualIdeal T s) hB
    (orderLocus (s.ideal s.length) T.mult) hx
  exact h

theorem mixed_power_order_le (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : MixedStepEnabled T s) :
    ∀ x : ↥(s.obj s.length),
      orderAt (mixedPowerIdeal T s) x ≤ ((T.mult * residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) := by
  have hs : 1 ≤ residualOrderOnMarkedLocus T s := (mixed_step_enabled_iff T s).mp hcont
  have hT' : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have hSplit23 := terminal_residual_order_le hG hT s
  intro x
  exact (mixed_power_standard_and_order_le hT' hs hSplit23).2 x

theorem mixed_power_problem_standard (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : MixedStepEnabled T s) :
    (mixedPowerProblem T s).Valid3 := by
  have h1 : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have hWitness : 1 ≤ residualOrderOnMarkedLocus T s := (mixed_step_enabled_iff T s).mp hcont
  have hSplit23 : ∀ x ∈ orderLocus (s.ideal s.length) T.mult,
      orderAt (terminalResidualIdeal T s) x ≤ ((residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) :=
    terminal_residual_order_le hG hT s
  exact (mixed_power_standard_and_order_le h1 hWitness hSplit23).1

theorem order_at_comap_eq_to_hom {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (x : ↥A) :
    orderAt (J.comap (eqToHom h)) x = orderAt J ((eqToHom h).base x) := by
  subst h
  simp

end LocalCoordinates2

section Round

theorem mixed_resolution_marked_admissible (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (A : ResolutionAlgorithm.{u}) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : MixedStepEnabled T s) :
    (MarkedBlowupSequenceData.ofMarkedSequence
          (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
            (terminal_problem_dim_le hG hT s _ _))).toBlowupSequenceData.MarkedAdmissible
      (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hs : 1 ≤ residualOrderOnMarkedLocus T s := (mixed_step_enabled_iff T s).mp hcont
  have hT' : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have hsplit := terminal_boundary_factorization hG hT s
  have hSplit23 := terminal_residual_order_le hG hT s
  exact mixed_power_marked_admissible hG hT' hsplit hs hSplit23
    (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
      (terminal_problem_dim_le hG hT s _ _))

def mixedResolutionExtension (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (A : ResolutionAlgorithm.{u}) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : MixedStepEnabled T s) :
    MarkedBlowupSequenceData (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  BlowupSequenceData.toMarked
    (MarkedBlowupSequenceData.ofMarkedSequence
        (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
          (terminal_problem_dim_le hG hT s _ _))).toBlowupSequenceData
    (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length)
    (mixed_resolution_marked_admissible hG hT A s hcont)

@[simp]
theorem mixed_resolution_extension_length (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (A : ResolutionAlgorithm.{u}) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : MixedStepEnabled T s) :
    (mixedResolutionExtension hG hT A s hcont).length =
      (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
        (terminal_problem_dim_le hG hT s _ _)).length :=
  rfl

private theorem order_locus_empty_of_comap_iso {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (e : Y ≅ X) (J : X.IdealSheafData) (c : ℕ)
    (hIndexJ : orderLocus (J.comap e.hom) c = ∅) : orderLocus J c = ∅ := by
  have hhom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hinv : AlgebraicGeometry.Smooth e.inv := inferInstance
  have hp : AlgebraicGeometry.Smooth (e.hom ≫ p) := inferInstance
  have hcomp : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have key := image_order_locus_smooth_pullback k (e.hom ≫ p) e.inv (J.comap e.hom) c
  rw [hcomp, hIndexJ] at key
  exact Set.image_eq_empty.mp (Set.subset_empty_iff.mp key)

theorem mixed_resolution_length_pos (hG : ResolutionBlowupHypotheses.{u}) {n : ℕ} {A B : ResolutionAlgorithm.{u}}
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (hdim : T.dim ≤ n) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : MixedStepEnabled T s) :
    0 < (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
      (terminal_problem_dim_le hG hT s _ _)).length := by
  have hWitness : 1 ≤ residualOrderOnMarkedLocus T s := (mixed_step_enabled_iff T s).mp hcont
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hTransformStandard : (mixedPowerProblem T s).Valid3 := mixed_power_problem_standard hG hT s hcont
  have hDimLe5 : (mixedPowerProblem T s).dim ≤ n :=
    le_trans (terminal_problem_dim_le hG hT s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)) hdim
  have hTransformCond : (mixedPowerProblem T s).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff _).mpr (mixed_power_order_le hG hT s hcont)
  have hControl : recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
      (terminal_problem_dim_le hG hT s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)) =
      A (mixedPowerProblem T s) := rfl
  rw [hControl]
  rcases Nat.eq_zero_or_pos (A (mixedPowerProblem T s)).length with h0 | hpos
  · exfalso
    have hcz : CharZero T.base := hT.charZero
    have hSmooth : AlgebraicGeometry.Smooth (s.proj s.length ≫ T.structureMap2) := hTransformStandard.smooth
    have hres := (MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top (A (mixedPowerProblem T s))).mp
      (hspec.output_satisfies_requirement (mixedPowerProblem T s) hTransformStandard hDimLe5 hTransformCond)
    rw [MarkedBlowupSequence.final_ideal_def, h0, MarkedBlowupSequence.boundary5] at hres
    have hempty : orderLocus (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s) = ∅ :=
      order_locus_empty_of_comap_iso (s.proj s.length ≫ T.structureMap2)
        (A (mixedPowerProblem T s)).isoZero (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s) hres
    have hProjAux4 := (order_locus_sup_powers_empty_iff T.base (s.proj s.length ≫ T.structureMap2)
      (terminalResidualIdeal T s) (s.ideal s.length) hm hWitness).mp hempty
    obtain ⟨orderBound5, hOrderBound10⟩ := terminal_residual_order_bounded hG hT s
    have hlt := order_sup_on_lt_of_forall_lt (terminalResidualIdeal T s) hOrderBound10
      (orderLocus (s.ideal s.length) T.mult) hWitness hProjAux4
    have hpi : residualOrderOnMarkedLocus T s =
        orderSupOn (terminalResidualIdeal T s) (orderLocus (s.ideal s.length) T.mult) := rfl
    rw [hpi] at hlt
    exact lt_irrefl _ hlt
  · exact hpos

theorem mixed_resolution_step_eq_append (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (A : ResolutionAlgorithm.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : MixedStepEnabled T s) :
    mixedResolutionStep hinv T (restrictAlgorithmToDimension T A) s =
      s.append4 (mixedResolutionExtension hG hT A s hcont) hinv := by
  exact append_recursive_of_compatible hinv T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s)
    (T.mult * residualOrderOnMarkedLocus T s) (terminal_problem_dim_le hG hT s _ _)
    (mixed_resolution_marked_admissible hG hT A s hcont)

private noncomputable def stageResidualOrderOnLocus {k : Type u} [Field k] (μ : ℕ)
    (D : MarkedBlowupStage k) : ℕ :=
  orderSupOn (residualPart D.boundary D.ideal) (orderLocus D.ideal μ)

private theorem stage_residual_order_eq_to_iso {k : Type u} [Field k] (μ : ℕ)
    (D : MarkedBlowupStage k) {A : Scheme.{u}} (h : A = D.scheme3) :
    stageResidualOrderOnLocus μ (D.transport (eqToIso h)) = stageResidualOrderOnLocus μ D := by
  subst h
  exact congrArg (stageResidualOrderOnLocus μ) (MarkedBlowupStage.transport_refl D)

private noncomputable def recursiveMixedResolution (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) (A : ResolutionAlgorithm.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    MarkedBlowupSequence (s.proj s.length ≫ T.structureMap2) (mixedPowerIdeal T s)
      (T.mult * residualOrderOnMarkedLocus T s) (s.boundary s.length) :=
  recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
    (terminal_problem_dim_le hG hT s _ _)

private theorem mixed_extension_ideal_eq_controlled (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    (A : ResolutionAlgorithm.{u}) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : MixedStepEnabled T s) : ∀ i : ℕ,
    (mixedResolutionExtension hG hT A s hcont).ideal i
      = MarkedBlowupSequence.controlledTransform (recursiveMixedResolution hG hT A s) (s.ideal s.length)
          T.mult i := by
  intro i
  induction i with
  | zero => rfl
  | succ j ih =>
      rw [MarkedBlowupSequence.controlledTransform_succ, ← ih]
      rfl

theorem mixed_step_residual_order_lt (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : MixedStepEnabled T s) :
    residualOrderOnMarkedLocus T (mixedResolutionStep hinv T (restrictAlgorithmToDimension T A) s) < residualOrderOnMarkedLocus T s := by
  have hs1 : 1 ≤ residualOrderOnMarkedLocus T s := (mixed_step_enabled_iff T s).mp hcont
  have ht : 0 < (mixedResolutionExtension hG hT A s hcont).length :=
    mixed_resolution_length_pos hG hspec hT hdim s hcont
  have hStandard2 : (terminalResolutionProblem T s (s.ideal s.length) T.mult).Valid3 := terminal_problem_is_standard hG hT s
  have hsplit := terminal_boundary_factorization hG hT s
  have hSplit23 := terminal_residual_order_le hG hT s
  have hBoundary : (mixedResolutionExtension hG hT A s hcont).boundary (mixedResolutionExtension hG hT A s hcont).length
      = (recursiveMixedResolution hG hT A s).boundary
          (recursiveMixedResolution hG hT A s).length := by
    exact boundary_of_marked_sequence_eq (recursiveMixedResolution hG hT A s)
      (recursiveMixedResolution hG hT A s).length le_rfl
  have hIdeal2 : (mixedResolutionExtension hG hT A s hcont).ideal (mixedResolutionExtension hG hT A s hcont).length
      = MarkedBlowupSequence.controlledTransform (recursiveMixedResolution hG hT A s) (s.ideal s.length)
          T.mult (recursiveMixedResolution hG hT A s).length := by
    exact mixed_extension_ideal_eq_controlled hG hT A s hcont (mixedResolutionExtension hG hT A s hcont).length
  have hIdeal : (mixedResolutionExtension hG hT A s hcont).ideal (mixedResolutionExtension hG hT A s hcont).length
      = MarkedBlowupSequence.controlledTransform (recursiveMixedResolution hG hT A s)
          (terminalResolutionProblem T s (s.ideal s.length) T.mult).ideal
          (terminalResolutionProblem T s (s.ideal s.length) T.mult).mult
          (recursiveMixedResolution hG hT A s).length := by
    exact hIdeal2
  have hempty : orderLocus ((recursiveMixedResolution hG hT A s).ideal
      (recursiveMixedResolution hG hT A s).length) (T.mult * residualOrderOnMarkedLocus T s) = ∅ := by
    have hres := hspec.output_satisfies_requirement (mixedPowerProblem T s) (mixed_power_problem_standard hG hT s hcont)
      (le_trans (terminal_problem_dim_le hG hT s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)) hdim)
      ((ResolutionProblem.order_bounded_by_mult_iff _).mpr (mixed_power_order_le hG hT s hcont))
    have h2 := (MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top _).mp hres
    rw [MarkedBlowupSequence.final_ideal_def] at h2
    exact h2
  have hMain := residual_order_lt_of_mixed_empty hG hStandard2 hsplit hs1 hSplit23
    (recursiveMixedResolution hG hT A s) hempty
  have hlt : ∀ x ∈ orderLocus (MarkedBlowupSequence.controlledTransform (recursiveMixedResolution hG hT A s)
        (s.ideal s.length) T.mult (recursiveMixedResolution hG hT A s).length) T.mult,
      orderAt (MarkedBlowupSequence.residualTransform (recursiveMixedResolution hG hT A s)
        (terminalResidualIdeal T s) (residualOrderOnMarkedLocus T s)
        (recursiveMixedResolution hG hT A s).length) x
        < ((residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) := by
    exact hMain
  have hAux := (mixed_power_transform_invariants hG hStandard2 hsplit hs1 hSplit23 (recursiveMixedResolution hG hT A s)
    (recursiveMixedResolution hG hT A s).length le_rfl).2.1
  have hBoundaryProp : BoundaryFactorization
      ((mixedResolutionExtension hG hT A s hcont).boundary (mixedResolutionExtension hG hT A s hcont).length)
      ((mixedResolutionExtension hG hT A s hcont).ideal (mixedResolutionExtension hG hT A s hcont).length)
      (MarkedBlowupSequence.boundaryMonomialTransform (recursiveMixedResolution hG hT A s)
        (boundaryMonomialPart (s.boundary s.length) (s.ideal s.length)) T.mult (residualOrderOnMarkedLocus T s)
        (recursiveMixedResolution hG hT A s).length)
      (MarkedBlowupSequence.residualTransform (recursiveMixedResolution hG hT A s) (terminalResidualIdeal T s)
        (residualOrderOnMarkedLocus T s) (recursiveMixedResolution hG hT A s).length) := by
    rw [hBoundary, hIdeal]
    exact hAux
  have hT' := terminal_problem_is_standard hG hStandard2 (mixedResolutionExtension hG hT A s hcont)
  have hRes := hG.residual_part_eq_of_boundary_factorization _ hT' _ _ hBoundaryProp
  have hNM : residualPart
      ((mixedResolutionExtension hG hT A s hcont).boundary (mixedResolutionExtension hG hT A s hcont).length)
      ((mixedResolutionExtension hG hT A s hcont).ideal (mixedResolutionExtension hG hT A s hcont).length)
      = MarkedBlowupSequence.residualTransform (recursiveMixedResolution hG hT A s) (terminalResidualIdeal T s)
          (residualOrderOnMarkedLocus T s) (recursiveMixedResolution hG hT A s).length := by
    exact hRes
  obtain ⟨orderBound5, hOrderBound10⟩ := terminal_residual_order_bounded hG hStandard2 (mixedResolutionExtension hG hT A s hcont)
  have hModelPoints : ∀ x : ↥((recursiveMixedResolution hG hT A s).obj2
        (recursiveMixedResolution hG hT A s).length),
      orderAt (MarkedBlowupSequence.residualTransform (recursiveMixedResolution hG hT A s)
        (terminalResidualIdeal T s) (residualOrderOnMarkedLocus T s)
        (recursiveMixedResolution hG hT A s).length) x ≤ (orderBound5 : ℕ∞) := by
    intro x
    have h0 : orderAt (residualPart
        ((mixedResolutionExtension hG hT A s hcont).boundary (mixedResolutionExtension hG hT A s hcont).length)
        ((mixedResolutionExtension hG hT A s hcont).ideal (mixedResolutionExtension hG hT A s hcont).length)) x
          ≤ (orderBound5 : ℕ∞) := hOrderBound10 x
    rw [hNM] at h0
    exact h0
  have key : residualOrderOnMarkedLocus T (s.append4 (mixedResolutionExtension hG hT A s hcont) hinv)
      = stageResidualOrderOnLocus T.mult
        ((mixedResolutionExtension hG hT A s hcont).stage5 (mixedResolutionExtension hG hT A s hcont).length) := by
    have h1 : residualOrderOnMarkedLocus T (s.append4 (mixedResolutionExtension hG hT A s hcont) hinv)
        = stageResidualOrderOnLocus T.mult ((s.append4 (mixedResolutionExtension hG hT A s hcont) hinv).stage5
            (s.append4 (mixedResolutionExtension hG hT A s hcont) hinv).length) := rfl
    rw [h1, MarkedBlowupSequenceData.append_stage_final_of_pos s (mixedResolutionExtension hG hT A s hcont) hinv ht]
    exact stage_residual_order_eq_to_iso T.mult
      ((mixedResolutionExtension hG hT A s hcont).stage5 (mixedResolutionExtension hG hT A s hcont).length) _
  rw [mixed_resolution_step_eq_append hG hinv hT A s hcont, key]
  show orderSupOn (residualPart
      ((mixedResolutionExtension hG hT A s hcont).boundary (mixedResolutionExtension hG hT A s hcont).length)
      ((mixedResolutionExtension hG hT A s hcont).ideal (mixedResolutionExtension hG hT A s hcont).length))
      (orderLocus ((mixedResolutionExtension hG hT A s hcont).ideal (mixedResolutionExtension hG hT A s hcont).length)
        T.mult) < residualOrderOnMarkedLocus T s
  rw [hNM, hIdeal2]
  exact order_sup_on_lt_of_forall_lt _ hModelPoints _ hs1 hlt

private theorem support_nonempty_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (h : (J.support : Set ↥Y).Nonempty) :
    ((J.comap e.hom).support : Set ↥X).Nonempty := by
  obtain ⟨y, hy⟩ := h
  refine ⟨e.inv y, ?_⟩
  have hy2 : e.hom (e.inv y) ∈ J.support := by
    rw [Scheme.inv_hom_apply]
    exact hy
  exact (mem_comap_support_iff e.hom J (e.inv y)).mpr hy2

private theorem stage_certificate_iso_invariant {k : Type u} [Field k] {μ : ℕ}
    (hμ : 2 ≤ μ) : IsIsoInvariant (fun D : MarkedBlowupStage.{u} k => StageCenterCertificate μ D) := by
  intro D A e hD
  exact ⟨support_nonempty_comap_iso e D.center hD.center_nonempty,
    CenterCondition.of_two_le_mult _ _ _ _ _ _ hμ⟩

theorem mixed_step_preserves_stage_cert (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (hcont : MixedStepEnabled T s)
    (hm : 2 ≤ T.mult) (hs : ∀ i < s.length, StageCenterCertificate T.mult (s.stage5 i)) (i : ℕ)
    (hi : i < (mixedResolutionStep hinv T (restrictAlgorithmToDimension T A) s).length) :
    StageCenterCertificate T.mult ((mixedResolutionStep hinv T (restrictAlgorithmToDimension T A) s).stage5 i) := by
  have hStandard : (mixedPowerProblem T s).Valid3 := mixed_power_problem_standard hG hT s hcont
  have hd : (mixedPowerProblem T s).dim ≤ n :=
    le_trans (terminal_problem_dim_le hG hT s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)) hdim
  have hGood : (mixedPowerProblem T s).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff (mixedPowerProblem T s)).mpr
      (mixed_power_order_le hG hT s hcont)
  have ht : ∀ j < (mixedResolutionExtension hG hT A s hcont).length,
      StageCenterCertificate T.mult ((mixedResolutionExtension hG hT A s hcont).stage5 j) := by
    intro j hj
    exact ⟨hspec.center_nonempty (mixedPowerProblem T s) hStandard hd hGood j hj,
      CenterCondition.of_two_le_mult _ _ _ _ _ _ hm⟩
  rw [mixed_resolution_step_eq_append hG hinv hT A s hcont] at hi ⊢
  exact MarkedBlowupSequenceData.append_preserves_stage_property s (mixedResolutionExtension hG hT A s hcont) hinv
    (fun D => StageCenterCertificate T.mult D) (stage_certificate_iso_invariant hm) hs ht i hi

end Round

section Loop

theorem mixed_enabled_of_iterate_enabled (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3)
    (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (f : ℕ)
    (h : MixedStepEnabled T (iterateResidualOrderOnLocus hinv T rc s₀ f)) : MixedStepEnabled T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rwa [mixed_loop_zero] at h
  | succ n ih =>
      intro h
      by_cases hc : MixedStepEnabled T (iterateResidualOrderOnLocus hinv T rc s₀ n)
      · exact ih hc
      · rw [mixed_loop_succ_of_disabled hinv T rc s₀ n hc] at h
        exact ih h

theorem two_le_mult_of_global_phase_enabled (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    {n : ℕ} {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n)
    (hcont : MixedStepEnabled T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) : 2 ≤ T.mult := by
  have hWitness : 1 ≤ residualOrderOnMarkedLocus T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) :=
    (mixed_step_enabled_iff T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))).mp hcont
  obtain ⟨orderBound5, hOrderBound10⟩ := terminal_residual_order_bounded hG hT (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))
  have hlt : orderSupOn (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)))
      (orderLocus ((globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).ideal
        (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult) < T.mult :=
    order_sup_on_lt_of_forall_lt (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))) hOrderBound10
      (orderLocus ((globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).ideal
        (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult) hT.one_le_mult
      (fun x _ => final_residual_order_at_lt_mult hG hinv hspec hT hdim x)
  have hpi : residualOrderOnMarkedLocus T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) =
      orderSupOn (terminalResidualIdeal T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)))
        (orderLocus ((globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).ideal
          (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult) := rfl
  rw [← hpi] at hlt
  omega

theorem iterate_residual_order_add_le (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n)
    (s₀ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (f : ℕ)
    (h : MixedStepEnabled T (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s₀ f)) :
    residualOrderOnMarkedLocus T (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s₀ f) + f ≤ residualOrderOnMarkedLocus T s₀ := by
  revert h
  induction f with
  | zero =>
      intro h
      rw [mixed_loop_zero]
      omega
  | succ m ih =>
      intro h
      by_cases hc : MixedStepEnabled T (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s₀ m)
      · have hStep := mixed_loop_succ_of_enabled hinv T (restrictAlgorithmToDimension T A) s₀ m hc
        have hlt : residualOrderOnMarkedLocus T (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s₀ (m + 1)) <
            residualOrderOnMarkedLocus T (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s₀ m) := by
          rw [hStep]
          exact mixed_step_residual_order_lt hG hinv hspec hT hdim
            (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) s₀ m) hc
        have hIh := ih hc
        omega
      · exfalso
        rw [mixed_loop_succ_of_disabled hinv T (restrictAlgorithmToDimension T A) s₀ m hc] at h
        exact hc h

theorem iterate_from_global_phase_stage_cert (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) (f : ℕ) (i : ℕ)
    (hi : i <
      (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) f).length) :
    StageCenterCertificate T.mult
      ((iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) f).stage5 i) := by
  revert i
  induction f with
  | zero =>
      intro i hi
      rw [mixed_loop_zero] at hi ⊢
      exact final_residual_step_condition hG hinv hspec hT hdim i hi
  | succ m ih =>
      intro i hi
      by_cases hc : MixedStepEnabled T
          (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
      · have hResolved : MixedStepEnabled T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) :=
          mixed_enabled_of_iterate_enabled hinv T (restrictAlgorithmToDimension T A)
            (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m hc
        have hm : 2 ≤ T.mult :=
          two_le_mult_of_global_phase_enabled hG hinv hspec hT hdim hResolved
        rw [mixed_loop_succ_of_enabled hinv T (restrictAlgorithmToDimension T A)
          (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m hc] at hi ⊢
        exact mixed_step_preserves_stage_cert hG hinv hspec hT hdim
          (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m) hc hm
          (fun j hj => ih j hj) i hi
      · rw [mixed_loop_succ_of_disabled hinv T (restrictAlgorithmToDimension T A)
          (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m hc] at hi ⊢
        exact ih i hi

theorem locus_phase_mixed_step_disabled (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) :
    ¬ MixedStepEnabled T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)) := by
  intro h
  rw [mixed_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)] at h
  have hle := iterate_residual_order_add_le hG hinv hspec hT hdim
    (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) (residualOrderOnMarkedLocus T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) + 1) h
  omega

theorem locus_phase_stage_cert (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) {n : ℕ}
    {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) :
    StageCenterCertificate T.mult ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).stage5 i) := by
  rw [mixed_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)] at hi ⊢
  exact iterate_from_global_phase_stage_cert hG hinv hspec hT hdim
    (residualOrderOnMarkedLocus T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) + 1) i hi

theorem locus_phase_residual_order_zero (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    {n : ℕ} {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) :
    ∀ x ∈ orderLocus ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal
        (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult,
      orderAt (terminalResidualIdeal T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))) x = 0 := by
  have hnc := locus_phase_mixed_step_disabled hG hinv hspec hT hdim
  have hResidualZero : residualOrderOnMarkedLocus T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)) = 0 := by
    by_contra hNonzero
    exact hnc ((mixed_step_enabled_iff T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))).mpr
      (Nat.one_le_iff_ne_zero.mpr hNonzero))
  obtain ⟨orderBound5, hOrderBound10⟩ := terminal_residual_order_bounded hG hT (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))
  have hpi : residualOrderOnMarkedLocus T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)) =
      orderSupOn (terminalResidualIdeal T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)))
        (orderLocus ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal
          (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult) := rfl
  rw [hpi] at hResidualZero
  exact (order_sup_on_eq_zero_iff (terminalResidualIdeal T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))) hOrderBound10
    (orderLocus ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal
      (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult)).mp hResidualZero

private theorem foldr_mul_of_fn_eq_prod3 {X : Scheme.{u}} (m : ℕ)
    (g : Fin m → X.IdealSheafData) :
    (List.ofFn g).foldr (· * ·) ⊤ = ∏ i, g i := by
  induction m with
  | zero =>
      have h1 : List.ofFn g = [] := by simp
      rw [h1, List.foldr_nil, Fin.prod_univ_zero]
      exact Scheme.IdealSheafData.one_eq_top.symm
  | succ p ih =>
      rw [List.ofFn_succ, List.foldr_cons, ih, Fin.prod_univ_succ]

theorem locus_phase_monomial_on_order_locus (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    {n : ℕ} {A B : ResolutionAlgorithm.{u}} (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    {T : ResolutionProblem.{u}} (hT : T.Valid3) (hdim : T.dim ≤ n) :
    MonomialInvariant.IsMonomialOnOrderLocus
      (terminalResolutionProblem T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))
        ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult) := by
  refine ⟨terminal_problem_is_standard hG hT (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)), ?_⟩
  intro x hx
  have hx' : x ∈ orderLocus ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal
      (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult := hx
  have hResidualZero := locus_phase_residual_order_zero hG hinv hspec hT hdim x hx'
  obtain ⟨U, e, hxU, hU⟩ :=
    (terminal_boundary_factorization hG hT
      (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))).local_monomial_of_residual_order_zero hResidualZero
  exact ⟨U, hxU, e, hU.trans (foldr_mul_of_fn_eq_prod3 _ _).symm⟩

end Loop

end SchemeGeometry

end
