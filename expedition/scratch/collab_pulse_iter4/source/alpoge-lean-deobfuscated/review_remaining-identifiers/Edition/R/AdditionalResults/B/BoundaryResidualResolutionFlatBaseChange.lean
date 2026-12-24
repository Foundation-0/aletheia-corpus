/- Reading edition
Combines reindexed pullbacks of global and marked-locus residual iterations with terminal
boundary compatibility to establish flat base change for boundary residual resolution
under the stated hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.F.FlatBaseChangeCompatibility
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.O.OrderLocusContainmentAlongBlowups
import R.AdditionalResults.B.BoundaryResidualResolutionCertificates
import R.AdditionalResults.R.ResidualAndMixedStepBaseChange
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.M.MixedResolutionResidualOrderDescent
import R.AdditionalResults.R.ReindexedBlowupPullbacksAndAvoidedCenters
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.M.MarkedTransformsAlongReindexedPullbacks
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem marked_stage_is_noetherian (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (u : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.toPrincipalization2.length := hi.trans_eq (MarkedBlowupSequenceData.toPrincipalization_length u).symm
  have h := MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hT u.toPrincipalization2 i hlen
  rwa [MarkedBlowupSequenceData.toPrincipalization_modelOver] at h

private theorem reindexed_pullback_of_zero_lengths {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hFlat3 : AlgebraicGeometry.Flat g) (sourceSequence2 : BlowupSequence2 X) (sU : BlowupSequence2 Y)
    (hD : sourceSequence2.length = 0) (hU : sU.length = 0) :
    Nonempty (ReindexedPullbackData g sU sourceSequence2) := by
  have := hFlat3
  refine ⟨ReindexedPullbackData.unround (ReindexedPullbackData.ofFlatAvoidance g (BlowupSequenceData.ofBlowupSequence sourceSequence2) ?_
    (BlowupSequenceData.ofBlowupSequence sU) ?_)⟩
  · intro i hi
    rw [BlowupSequenceData.ofBlowupSequence_length sourceSequence2, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (BlowupSequenceData.ofBlowupSequence_length sU).trans hU

private theorem global_iteration_zero_length (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3) :
    (iterateGlobalResidualOrder hinv T rc 0).toPrincipalization2.toBlowupSequence2.length = 0 := by
  have h : (iterateGlobalResidualOrder hinv T rc 0).length = 0 := by
    rw [residual_loop_zero, trivialMarkedData_length]
  exact (MarkedBlowupSequenceData.toPrincipalization_length (iterateGlobalResidualOrder hinv T rc 0)).trans h

private theorem try_remark_ne_none_of_admissible {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : MarkedBlowupSequence (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (MarkedBlowupSequenceData.ofMarkedSequence σ).MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    tryRemarkSequence s J μ σ ≠ none := by
  have he : tryRemarkSequence s J μ σ = some ((MarkedBlowupSequenceData.ofMarkedSequence σ).toMarked
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold tryRemarkSequence
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem terminal_comap_of_reindexed_pullback {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m' E') (hm : m' = m)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFlat3 : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : ResolutionProblem.BoundaryEquiv E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.finalMap ∧
      ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.finalMap) := by
  subst hm
  have := hFlat3
  exact ReindexedPullbackData.terminal_ideal_and_boundary_pullback s s' c hI hE hN hN'

private theorem residual_step_pullback_or_skip (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hcont : ResidualStepEnabled T s) :
    (ResidualStepEnabled T' s' ∧ Nonempty (ReindexedPullbackData g
        (residualResolutionStep hinv T' (restrictAlgorithmToDimension T' A) s').toPrincipalization2.toBlowupSequence2
        (residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s).toPrincipalization2.toBlowupSequence2)) ∨
      Nonempty (ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2
        (residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s).toPrincipalization2.toBlowupSequence2) := by
  classical
  obtain ⟨hFinalIdealEq, hFinalBoundaryEq⟩ :=
    terminal_comap_of_reindexed_pullback s s' hMult c hbc.flat hIdealEq hBoundaryEquiv2
      (marked_stage_is_noetherian T hT s) (marked_stage_is_noetherian T' hT' s')
  have hle : terminalResidualOrder T' s' ≤ terminalResidualOrder T s :=
    terminal_residual_order_le2 hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc
      s s' c hFinalIdealEq hFinalBoundaryEq
  have hNM : terminalResidualIdeal T' s' = (terminalResidualIdeal T s).comap c.finalMap :=
    terminal_residual_ideal_comap hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq
  have hIndexJ : (terminalResolutionProblem T s (terminalResidualIdeal T s) (terminalResidualOrder T s)).Valid3 :=
    terminal_residual_problem_standard hG hT s hcont
  have hReindexAvoid : orderLocus ((terminalResidualIdeal T s).comap c.finalMap) (terminalResidualOrder T s) = ∅ →
      Nonempty (ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2
        (residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s).toPrincipalization2.toBlowupSequence2) := by
    intro hempty
    have hL : residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s
        = appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s) := rfl
    rw [hL]
    exact pullback_append_of_empty_order_locus hG hinv n A B hspec T T' g hT hT' hdim hDimLe17
      hMult hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq (terminalResidualIdeal T s) (terminalResidualOrder T s)
      hIndexJ hempty
  by_cases hcont' : ResidualStepEnabled T' s'
  · by_cases heq : terminalResidualOrder T' s' = terminalResidualOrder T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine residual_step_reindexed_pullback hG hinv n A B hspec T T' g hT hT' hdim
        hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact try_remark_ne_none_of_admissible s (terminalResidualIdeal T s) (terminalResidualOrder T s) _
          (recursive_residual_sequence_admissible hG hspec hT hdim s hcont)
      · have hPrimeSequence := recursive_residual_sequence_admissible hG hspec hT' hDimLe17 s' hcont'
        rw [hNM, heq] at hPrimeSequence
        exact try_remark_ne_none_of_admissible s' ((terminalResidualIdeal T s).comap c.finalMap) (terminalResidualOrder T s) _
          hPrimeSequence
    · refine Or.inr (hReindexAvoid ?_)
      exact residual_locus_empty_of_order_drop hG hinv n A T T' g hT hT'
        hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq (lt_of_le_of_ne hle heq)
  · refine Or.inr (hReindexAvoid ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact residual_locus_empty_of_order_drop hG hinv n A T T' g hT hT'
        hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq hlt
    · have h1 : T'.mult ≤ terminalResidualOrder T' s' := by
        rw [hMult, heq]
        exact ((residual_step_enabled_iff T s).1 hcont).1
      have h2 : ¬ (orderLocus (terminalResidualIdeal T' s') (terminalResidualOrder T' s')).Nonempty := fun hx =>
        hcont' ((residual_step_enabled_iff T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem global_iteration_reindexed_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2) (f : ℕ) :
    ∃ (f' : ℕ) (c : ReindexedPullbackData g
        (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f').toPrincipalization2.toBlowupSequence2
        (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).toPrincipalization2.toBlowupSequence2),
      (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f').ideal
          (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f').length =
        ((iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).ideal
          (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).length).comap c.finalMap ∧
      ResolutionProblem.BoundaryEquiv
        ((iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f').boundary
          (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f').length)
        (((iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).boundary
          (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f).length).map fun D => D.comap c.finalMap) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (ReindexedPullbackData g
      (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f').toPrincipalization2.toBlowupSequence2
      (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) j).toPrincipalization2.toBlowupSequence2) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, reindexed_pullback_of_zero_lengths g hbc.flat _ _
          (global_iteration_zero_length hinv T (restrictAlgorithmToDimension T A))
          (global_iteration_zero_length hinv T' (restrictAlgorithmToDimension T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) j)
        · rcases residual_step_pullback_or_skip hG hinv n A B hspec T T' g hT hT' hdim hDimLe17 hMult
            hIdealEq hBoundaryEquiv2 hbc (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) j)
            (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [residual_loop_succ_of_enabled hinv T (restrictAlgorithmToDimension T A) j hcont,
              residual_loop_succ_of_enabled hinv T' (restrictAlgorithmToDimension T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [residual_loop_succ_of_enabled hinv T (restrictAlgorithmToDimension T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [residual_loop_succ_of_disabled hinv T (restrictAlgorithmToDimension T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact terminal_comap_of_reindexed_pullback (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f)
    (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f') hMult c hbc.flat hIdealEq hBoundaryEquiv2
    (marked_stage_is_noetherian T hT (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) f))
    (marked_stage_is_noetherian T' hT' (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f'))

private theorem terminal_comap_of_standard_pullback (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hFlat3 : AlgebraicGeometry.Flat g)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2) :
    s'.ideal s'.length = (s.ideal s.length).comap c.finalMap ∧
      ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.finalMap) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hT s.toPrincipalization2 i
      (by rw [MarkedBlowupSequenceData.toPrincipalization_length]; exact hi)
    rwa [MarkedBlowupSequenceData.toPrincipalization_modelOver] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hT' s'.toPrincipalization2 j
      (by rw [MarkedBlowupSequenceData.toPrincipalization_length]; exact hj)
    rwa [MarkedBlowupSequenceData.toPrincipalization_modelOver] at h
  exact terminal_comap_of_reindexed_pullback s s' hMult c hFlat3 hIdealEq hBoundaryEquiv2 hN hN'

private theorem mixed_step_remark_ne_none (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (A : ResolutionAlgorithm.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hcont : MixedStepEnabled T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : mixedPowerIdeal T s = K) (hν : T.mult * residualOrderOnMarkedLocus T s = ν)
    (h : (terminalResolutionProblem T s K ν).dim ≤ T.dim) :
    ¬ (tryRemarkSequence s K ν (restrictAlgorithmToDimension T A (terminalResolutionProblem T s K ν) h) = none) := by
  subst hK
  subst hν
  exact try_remark_ne_none_of_admissible s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
    (restrictAlgorithmToDimension T A (terminalResolutionProblem T s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)) h)
    (mixed_resolution_marked_admissible hG hT A s hcont)

private theorem global_phase_reindexed_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2) :
    Nonempty (ReindexedPullbackData g
      (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)).toPrincipalization2.toBlowupSequence2
      (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)).toPrincipalization2.toBlowupSequence2) := by
  obtain ⟨f₁, c, hI, hB⟩ := global_iteration_reindexed_pullback hG hinv n A B hspec T T' g hT
    hT' hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc (orderSup (residualPart T.boundary T.ideal) + 1)
  have hIterEq : iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A)
      (orderSup (residualPart T.boundary T.ideal) + 1) = globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A) :=
    (residual_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)).symm
  have hNotDone : ¬ ResidualStepEnabled T (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A)
      (orderSup (residualPart T.boundary T.ideal) + 1)) := by
    rw [hIterEq]
    exact final_residual_step_disabled hG hinv hspec hT hdim
  have hPrimeNotDone : ¬ ResidualStepEnabled T' (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f₁) := by
    intro hc
    exact hNotDone (residual_step_enabled_of_pullback hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc
      (iterateGlobalResidualOrder hinv T (restrictAlgorithmToDimension T A) (orderSup (residualPart T.boundary T.ideal) + 1))
      (iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f₁) c hI hB hc)
  have h1 : iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A)
      (max f₁ (orderSup (residualPart T'.boundary T'.ideal) + 1))
      = iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f₁ :=
    residual_loop_stable_of_disabled hinv T' (restrictAlgorithmToDimension T' A) f₁ hPrimeNotDone
      (max f₁ (orderSup (residualPart T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A)
      (max f₁ (orderSup (residualPart T'.boundary T'.ideal) + 1))
      = globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A) :=
    residual_iteration_stabilizes hG hinv hspec hT' hDimLe17
      (max f₁ (orderSup (residualPart T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have hIterEqNew : iterateGlobalResidualOrder hinv T' (restrictAlgorithmToDimension T' A) f₁ = globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← hIterEqNew, ← hIterEq]
  exact c

theorem locus_iteration_reindexed_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2) (f : ℕ) :
    ∃ (f' : ℕ) (c : ReindexedPullbackData g
        (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A))
          f').toPrincipalization2.toBlowupSequence2
        (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))
          f).toPrincipalization2.toBlowupSequence2),
      (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f').ideal
          (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f').length =
        ((iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) f).ideal
          (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) f).length).comap
            c.finalMap ∧
      ResolutionProblem.BoundaryEquiv
        ((iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f').boundary
          (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f').length)
        (((iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) f).boundary
          (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) f).length).map
            fun D => D.comap c.finalMap) := by
  have hFlat3 : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (ReindexedPullbackData g
      (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A))
        f').toPrincipalization2.toBlowupSequence2
      (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))
        m).toPrincipalization2.toBlowupSequence2) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, global_phase_reindexed_pullback hG hinv n A B hspec T T' g hT hT' hdim hDimLe17 hMult
          hIdealEq hBoundaryEquiv2 hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : MixedStepEnabled T
            (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
        · obtain ⟨hI, hB⟩ := terminal_comap_of_standard_pullback T T' g hT hT' hFlat3 hMult hIdealEq hBoundaryEquiv2
            (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
            (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) c
          have hContinuationStep := mixed_loop_succ_of_enabled hinv T (restrictAlgorithmToDimension T A)
            (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m hcont
          have hle := residual_order_on_marked_locus_le hG hinv n A T T' g hT hT' hdim hDimLe17 hMult
            hIdealEq hBoundaryEquiv2 hbc
            (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
            (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have hIndexJ := mixed_power_problem_standard hG hT
              (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m) hcont
            have hempty := mixed_locus_empty_of_order_drop hG hinv n A
              T T' g hT hT' hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc
              (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
              (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [hContinuationStep]
            exact pullback_append_of_empty_order_locus hG hinv n A B hspec T T' g hT hT'
              hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc
              (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
              (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) c hI hB
              (mixedPowerIdeal T
                (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m))
              (T.mult * residualOrderOnMarkedLocus T
                (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)) hIndexJ hempty
          · have hOrderPos : (1 : ℕ) ≤ residualOrderOnMarkedLocus T
                (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m) := hcont
            have hcont' : MixedStepEnabled T'
                (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) := by
              show (1 : ℕ) ≤ residualOrderOnMarkedLocus T'
                (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁)
              exact le_trans hOrderPos heq.ge
            have hKey := mixed_power_ideal_comap_of_order_eq hG hinv n A T T' g hT hT' hdim
              hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc
              (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
              (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) c hI hB
              heq
            have hMultBound : T'.mult * residualOrderOnMarkedLocus T'
                (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁)
                = T.mult * residualOrderOnMarkedLocus T
                  (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m) := by
              rw [hMult, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [hContinuationStep, mixed_loop_succ_of_enabled hinv T' (restrictAlgorithmToDimension T' A)
              (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁ hcont']
            refine mixed_step_reindexed_pullback hG hinv n A B hspec T T' g hT hT'
              hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc
              (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)
              (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact mixed_step_remark_ne_none hG T hT A
                (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m) hcont
                (mixedPowerIdeal T
                  (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m))
                (T.mult * residualOrderOnMarkedLocus T
                  (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m))
                rfl rfl h
            · exact mixed_step_remark_ne_none hG T' hT' A
                (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f₁) hcont'
                ((mixedPowerIdeal T
                  (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m)).comap
                    c.finalMap)
                (T.mult * residualOrderOnMarkedLocus T
                  (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m))
                hKey hMultBound h'
        · refine ⟨f₁, ?_⟩
          rw [mixed_loop_succ_of_disabled hinv T (restrictAlgorithmToDimension T A)
            (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, terminal_comap_of_standard_pullback T T' g hT hT' hFlat3 hMult hIdealEq hBoundaryEquiv2
    (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) f)
    (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f') c⟩

private theorem stage_order_locus_maps_to_original (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (hT : T.Valid3) (σ : T.Resolution3)
    (j : ℕ) (hj : j ≤ σ.toBlowupSequence2.length) (z : ↥(σ.toBlowupSequence2.obj2 j))
    (hz : z ∈ orderLocus (σ.ideal j) T.mult) :
    (σ.toBlowupSequence2.structureMap2 j).base z ∈ orderLocus T.ideal T.mult := by
  have hStandard : ∀ l ≤ σ.toBlowupSequence2.length, (T.stageProblem σ l).Valid3 := by
    intro l hl
    exact hG.monomialData.stageStandard T hT σ l hl
  have hsub := MarkedBlowupSequence.order_locus_subset_preimage_stage
    (order_preserved_of_boundary_hypotheses hG.monomialData)
    T σ hStandard T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toBlowupSequence2.dropUnit (Nat.zero_le j)).base z ∈ orderLocus (σ.ideal 0) T.mult := hsub hz
  rw [σ.boundary5, hinv.order_locus_comap_smooth σ.toBlowupSequence2.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.toBlowupSequence2.structureMap2 j).base z
      = (σ.toBlowupSequence2.isoZero.hom).base ((σ.toBlowupSequence2.dropUnit (Nat.zero_le j)).base z) := by
    rw [BlowupSequence2.stage_map_eq_transition_comp_iso]
    simp
  rw [hcomp]
  exact h0

private theorem zero_pullback_of_centers_avoided {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hFlat3 : AlgebraicGeometry.Flat g) (sourceSequence2 : BlowupSequence2 X) (sU : BlowupSequence2 Y)
    (hU : sU.length = 0)
    (hVanish8 : ∀ i : ℕ, i < sourceSequence2.length → ∀ z : ↥(sourceSequence2.obj2 i), z ∈ (sourceSequence2.center i).support →
      ∀ y : ↥Y, g.base y ≠ (sourceSequence2.structureMap2 i).base z) :
    Nonempty (ReindexedPullbackData g sU sourceSequence2) := by
  have := hFlat3
  refine ⟨ReindexedPullbackData.unround (ReindexedPullbackData.ofFlatAvoidance g (BlowupSequenceData.ofBlowupSequence sourceSequence2) ?_
    (BlowupSequenceData.ofBlowupSequence sU) ?_)⟩
  · intro i hi z hz y
    rw [BlowupSequenceData.ofBlowupSequence_length sourceSequence2] at hi
    have hProjEq : (BlowupSequenceData.ofBlowupSequence sourceSequence2).proj i = sourceSequence2.structureMap2 i :=
      (BlowupSequenceData.toBlowupSequence_proj (BlowupSequenceData.ofBlowupSequence sourceSequence2) i).symm.trans
        (BlowupSequenceData.roundtrip_structureMap sourceSequence2 i)
    rw [hProjEq]
    exact hVanish8 i hi z hz y
  · exact (BlowupSequenceData.ofBlowupSequence_length sU).trans hU

private theorem terminal_pullback_congr_sequences {T T' : ResolutionProblem.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : ReindexedPullbackData g S₁.toPrincipalization2.toBlowupSequence2 R₁.toPrincipalization2.toBlowupSequence2,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.finalMap ∧
      ResolutionProblem.BoundaryEquiv (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.finalMap)) :
    ∃ c : ReindexedPullbackData g S₂.toPrincipalization2.toBlowupSequence2 R₂.toPrincipalization2.toBlowupSequence2,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.finalMap ∧
      ResolutionProblem.BoundaryEquiv (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.finalMap) := by
  subst hS
  subst hR
  exact hex

private theorem terminal_monomial_congr (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : MonomialInvariant.IsMonomialOnOrderLocus (terminalResolutionProblem T s J μ)) :
    MonomialInvariant.IsMonomialOnOrderLocus (terminalResolutionProblem T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem boundary_center_compat_congr (hinv : IsoTransportAxioms.{u})
    (T T' : ResolutionProblem.{u})
    (S : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (S' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : isPullbackAfterOmittingEmptyCenters f (boundaryCenterAlgorithm hinv (terminalResolutionProblem T' S' K₁ ν₁)).toBlowupSequence2
      (boundaryCenterAlgorithm hinv (terminalResolutionProblem T S J μ)).toBlowupSequence2) :
    isPullbackAfterOmittingEmptyCenters f (boundaryCenterAlgorithm hinv (terminalResolutionProblem T' S' K₂ ν₂)).toBlowupSequence2
      (boundaryCenterAlgorithm hinv (terminalResolutionProblem T S J μ)).toBlowupSequence2 := by
  subst hK
  subst hν
  exact h

private theorem terminal_boundary_center_compat (hinv : IsoTransportAxioms.{u})
    (hBasic5 : BoundaryIntersectionHypotheses.{u})
    (n : ℕ) (A : ResolutionAlgorithm.{u}) (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (S : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (S' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g S'.toPrincipalization2.toBlowupSequence2 S.toPrincipalization2.toBlowupSequence2)
    (hMult : T'.mult = T.mult)
    (hCenterSpec : S'.ideal S'.length = (S.ideal S.length).comap c.finalMap)
    (hTopEq3 : ResolutionProblem.BoundaryEquiv (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.finalMap))
    (hOriginalValid : MonomialInvariant.IsMonomialOnOrderLocus (terminalResolutionProblem T S (S.ideal S.length) T.mult))
    (hTransformedValid : MonomialInvariant.IsMonomialOnOrderLocus
      (terminalResolutionProblem T' S' (S'.ideal S'.length) T'.mult)) :
    isPullbackAfterOmittingEmptyCenters c.finalMap
      (boundaryCenterAlgorithm hinv (terminalResolutionProblem T' S' (S'.ideal S'.length) T'.mult)).toBlowupSequence2
      (boundaryCenterAlgorithm hinv (terminalResolutionProblem T S (S.ideal S.length) T.mult)).toBlowupSequence2 := by
  have hFrame := BoundaryIntersectionHypotheses.terminal_dim_le hBasic5 T hT S
  have hProduct9 := BoundaryIntersectionHypotheses.terminal_problem_is_standard2 hBasic5 T hT S
  have hTransformValid2 : MonomialInvariant.IsMonomialOnOrderLocus
      (terminalResolutionProblem T' S' ((S.ideal S.length).comap c.finalMap) T.mult) :=
    terminal_monomial_congr T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.finalMap) T'.mult T.mult hCenterSpec hMult hTransformedValid
  have hBcStep := hbc.baseChange4 (ReindexedPullbackData.terminalBaseChangeSquare g S S' c hFrame hProduct9) hOriginalValid
    (S'.boundary S'.length) hTopEq3.symm hTransformValid2
  exact boundary_center_compat_congr hinv T T' S S' c.finalMap (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.finalMap) (S'.ideal S'.length) T.mult T'.mult hCenterSpec.symm
    hMult.symm hBcStep

private theorem boundary_residual_compat_of_comap (hG : ResolutionBlowupHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (n : ℕ)
    (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2) :
    isPullbackAfterOmittingEmptyCenters g (boundaryResidualResolution hinv T' (restrictAlgorithmToDimension T' A)).toBlowupSequence2
      (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2 := by
  classical
  by_cases hemp : orderLocus T'.ideal T'.mult = ∅
  · have hU : (boundaryResidualResolution hinv T' (restrictAlgorithmToDimension T' A)).toBlowupSequence2.length = 0 :=
      boundary_residual_length_zero hinv T' A hemp
    have hVanish8 : ∀ i : ℕ, i < (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2.length →
        ∀ z : ↥((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2.obj2 i),
          z ∈ ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2.structureMap2 i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ orderLocus ((boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).ideal i) T.mult :=
        (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).stepValid i hi hz
      have hStep := stage_order_locus_maps_to_original hG hinv T hT (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at hStep
      have hBase := order_at_comap_of_flat_base_change hinv A n T hT g T'.base T'.structureMap2 hbc T.ideal y
      have hmem : y ∈ orderLocus T'.ideal T'.mult := by
        rw [mem_order_locus_iff, hIdealEq, hMult, hBase]
        exact (mem_order_locus_iff T.ideal T.mult (g.base y)).1 hStep
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := zero_pullback_of_centers_avoided g hbc.flat
      (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2
      (boundaryResidualResolution hinv T' (restrictAlgorithmToDimension T' A)).toBlowupSequence2 hU hVanish8
    exact cc.is_reindexed_pullback
  · have hLocusNonempty : (orderLocus T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have hLocusNonempty2 : (orderLocus T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (orderLocus T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [hIdealEq, hMult]
        exact order_locus_comap_empty_of_empty hinv A n T hT g T'.base T'.structureMap2 hbc h
      · exact h
    obtain ⟨f', hc⟩ := locus_iteration_reindexed_pullback hG hinv n A B hspec T T' g hT hT'
      hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc (residualOrderOnMarkedLocus T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) + 1)
    have hNotOriginal : ¬ MixedStepEnabled T
        (iterateResidualOrderOnLocus hinv T (restrictAlgorithmToDimension T A) (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A))
          (residualOrderOnMarkedLocus T (globalResidualOrderPhase hinv T (restrictAlgorithmToDimension T A)) + 1)) := by
      rw [← mixed_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)]
      exact locus_phase_mixed_step_disabled hG hinv hspec hT hdim
    have hNotTransformed : ¬ MixedStepEnabled T'
        (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact hNotOriginal (mixed_step_enabled_of_pullback hG hinv n A T T' g hT hT' hdim hDimLe17 hMult
        hIdealEq hBoundaryEquiv2 hbc _ _ c0 h1 h2 hcont)
    have hNotTransformedAux : ¬ MixedStepEnabled T'
        (iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A))
          (residualOrderOnMarkedLocus T' (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) + 1)) := by
      rw [← mixed_phase_eq_loop hinv T' (restrictAlgorithmToDimension T' A)]
      exact locus_phase_mixed_step_disabled hG hinv hspec hT' hDimLe17
    have hTransformWitness : iterateResidualOrderOnLocus hinv T' (restrictAlgorithmToDimension T' A) (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f'
        = residualOrderOnLocusPhase hinv T' (restrictAlgorithmToDimension T' A) := by
      rw [mixed_phase_eq_loop hinv T' (restrictAlgorithmToDimension T' A)]
      rcases le_total f' (residualOrderOnMarkedLocus T' (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) + 1) with h | h
      · exact (mixed_loop_stable_of_disabled hinv T' (restrictAlgorithmToDimension T' A)
          (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) f' hNotTransformed _ h).symm
      · exact mixed_loop_stable_of_disabled hinv T' (restrictAlgorithmToDimension T' A)
          (globalResidualOrderPhase hinv T' (restrictAlgorithmToDimension T' A)) _ hNotTransformedAux f' h
    obtain ⟨c, hCenterSpec, hTopEq3⟩ := terminal_pullback_congr_sequences g _ _ _ _ hTransformWitness
      (mixed_phase_eq_loop hinv T (restrictAlgorithmToDimension T A)).symm hc
    have hOriginalValid : MonomialInvariant.IsMonomialOnOrderLocus
        (terminalResolutionProblem T (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A))
          ((residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).ideal (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)).length) T.mult) :=
      locus_phase_monomial_on_order_locus hG hinv hspec hT hdim
    have hTransformedValid : MonomialInvariant.IsMonomialOnOrderLocus
        (terminalResolutionProblem T' (residualOrderOnLocusPhase hinv T' (restrictAlgorithmToDimension T' A))
          ((residualOrderOnLocusPhase hinv T' (restrictAlgorithmToDimension T' A)).ideal
            (residualOrderOnLocusPhase hinv T' (restrictAlgorithmToDimension T' A)).length) T'.mult) :=
      locus_phase_monomial_on_order_locus hG hinv hspec hT' hDimLe17
    have hIP := terminal_boundary_center_compat hinv hG.monomialData n A
      T T' g hT hbc (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)) (residualOrderOnLocusPhase hinv T' (restrictAlgorithmToDimension T' A)) c hMult
      hCenterSpec hTopEq3 hOriginalValid hTransformedValid
    obtain ⟨cc⟩ := hIP.nonempty_reindexed_pullback_data
    rw [principalization_of_locus_nonempty hinv T (restrictAlgorithmToDimension T A) hLocusNonempty2, principalization_of_locus_nonempty hinv T' (restrictAlgorithmToDimension T' A) hLocusNonempty,
      appendBoundaryPhase_eq_append hinv T A, appendBoundaryPhase_eq_append hinv T' A]
    exact append_principalization_pullback_fields g (residualOrderOnLocusPhase hinv T (restrictAlgorithmToDimension T A)) (terminalBoundarySequence hinv T A)
      (residualOrderOnLocusPhase hinv T' (restrictAlgorithmToDimension T' A)) (terminalBoundarySequence hinv T' A) hinv c
      (ReindexedPullbackData.toData2 cc)

theorem boundary_residual_compat_mk (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (n : ℕ)
    (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T : ResolutionProblem.{u}) (hT : T.Valid3) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : (ResolutionProblem.mk k' Y q (T.ideal.comap g) T.mult E').Valid3)
    (hDimLe17 : (ResolutionProblem.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : FlatBaseChangeCompat hinv A n T g k' q) :
    isPullbackAfterOmittingEmptyCenters g
      (boundaryResidualResolution hinv (ResolutionProblem.mk k' Y q (T.ideal.comap g) T.mult E')
        (restrictAlgorithmToDimension (ResolutionProblem.mk k' Y q (T.ideal.comap g) T.mult E') A)).toBlowupSequence2
      (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2 :=
  boundary_residual_compat_of_comap hG hinv n A B hspec T
    (ResolutionProblem.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim hDimLe17 rfl rfl hE hbc

theorem boundary_residual_compat_over_field (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T : ResolutionProblem.{u}) (hT : T.Valid3) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.pullbackOverField Y k' q g).withBoundary E').Valid3)
    (hDimLe17 : ((T.pullbackOverField Y k' q g).withBoundary E').dim ≤ n)
    (hbc : FlatBaseChangeCompat hinv A n T g k' q) :
    isPullbackAfterOmittingEmptyCenters g
      (boundaryResidualResolution hinv ((T.pullbackOverField Y k' q g).withBoundary E')
        (restrictAlgorithmToDimension ((T.pullbackOverField Y k' q g).withBoundary E') A)).toBlowupSequence2
      (boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)).toBlowupSequence2 := by
  have hStandardPulled : (ResolutionProblem.mk k' Y q (T.ideal.comap g) T.mult E').Valid3 := hT'
  have hDimLe : (ResolutionProblem.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := hDimLe17
  exact boundary_residual_compat_mk hG hinv n A B hspec T hT hdim k' q g E' hE hStandardPulled hDimLe hbc

end SchemeGeometry

end
