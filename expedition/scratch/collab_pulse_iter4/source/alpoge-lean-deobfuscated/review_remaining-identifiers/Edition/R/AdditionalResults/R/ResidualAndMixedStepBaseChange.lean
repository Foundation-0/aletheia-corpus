/- Reading edition
Combines residual order bounds, ideal pullback identities, and avoidance of appended
centers to establish reindexed pullback compatibility for residual and mixed resolution
steps.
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
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.M.MixedResolutionResidualOrderDescent
import R.AdditionalResults.R.ReindexedBlowupPullbacksAndAvoidedCenters
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.R.ReindexedPullbackDataRoundTrip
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

private def identityBaseChangeSquare {T : ResolutionProblem.{u}} {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (hT : T.Valid3) : BaseChangeSquare T g where
  sourceModel := T.scheme
  targetModel := Y
  proj7 := 𝟙 T.scheme
  structureMap2 := T.structureMap2
  ideal := T.ideal
  mult := T.mult
  boundary := T.boundary
  left := g
  top := 𝟙 Y
  proj_comp := Category.id_comp T.structureMap2
  dim_le := le_rfl
  isPullback := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  valid := hT

theorem order_at_comap_of_flat_base_change (hinv : IsoTransportAxioms.{u}) (F : ResolutionAlgorithm.{u}) (n : ℕ)
    (T : ResolutionProblem.{u}) (hT : T.Valid3) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (hbc : FlatBaseChangeCompat hinv F n T g k' q)
    (A : T.scheme.IdealSheafData) (y : ↥Y) :
    orderAt (A.comap g) y = orderAt A (g.base y) :=
  BaseChangeSquare.orderAt_comap_left (identityBaseChangeSquare g hT) hT hbc.order A y

theorem order_locus_comap_empty_of_empty (hinv : IsoTransportAxioms.{u})
    (F : ResolutionAlgorithm.{u}) (n : ℕ) (T : ResolutionProblem.{u}) (hT : T.Valid3)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (hbc : FlatBaseChangeCompat hinv F n T g k' q)
    (h : orderLocus T.ideal T.mult = ∅) :
    orderLocus (T.ideal.comap g) T.mult = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (mem_order_locus_iff (T.ideal.comap g) T.mult y).1 hy
  rw [order_at_comap_of_flat_base_change hinv F n T hT g k' q hbc T.ideal y] at hy'
  have hmem := (mem_order_locus_iff T.ideal T.mult _).2 hy'
  rw [h] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

private theorem resolution_stage_problem_eq (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ) :
    T.stageProblem s i =
      ResolutionProblem.mk T.base (s.obj2 i) (s.structureMap2 i ≫ T.structureMap2) (s.ideal i) T.mult
        (s.boundary i) := rfl

theorem BoundaryIntersectionHypotheses.terminal_dim_le (hBasic5 : BoundaryIntersectionHypotheses.{u})
    (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    schemeDimNat (s.obj s.length) ≤ T.dim :=
  hBasic5.stageProperty2 T hT s.toPrincipalization2 s.length le_rfl

theorem BoundaryIntersectionHypotheses.terminal_problem_is_standard2 (hBasic5 : BoundaryIntersectionHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary) :
    (ResolutionProblem.mk T.base (s.obj s.length) (s.proj s.length ≫ T.structureMap2)
      (s.ideal s.length) T.mult (s.boundary s.length)).Valid3 := by
  have h := hBasic5.stageStandard T hT s.toPrincipalization2 s.length le_rfl
  rw [resolution_stage_problem_eq T s.toPrincipalization2 s.length,
    marked_toPrincipalization_structureMap s s.length] at h
  exact h

private theorem is_standard_of_ideal_mult_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E : List X.IdealSheafData} (hI : I₁ = I₂) (hm : m₁ = m₂)
    (h : (ResolutionProblem.mk k X p I₁ m₁ E).Valid3) : (ResolutionProblem.mk k X p I₂ m₂ E).Valid3 := by
  subst hI
  subst hm
  exact h

def ReindexedPullbackData.terminalBaseChangeSquare {T T' : ResolutionProblem.{u}} (g : T'.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hdim : schemeDimNat (s.obj s.length) ≤ T.dim)
    (hStandard9 : (ResolutionProblem.mk T.base (s.obj s.length) (s.proj s.length ≫ T.structureMap2)
      (s.ideal s.length) T.mult (s.boundary s.length)).Valid3) :
    BaseChangeSquare T g where
  sourceModel := s.obj s.length
  targetModel := s'.obj s'.length
  proj7 := s.proj s.length
  structureMap2 := s.proj s.length ≫ T.structureMap2
  ideal := s.ideal s.length
  mult := T.mult
  boundary := s.boundary s.length
  left := c.finalMap
  top := s'.proj s'.length
  proj_comp := rfl
  dim_le := hdim
  isPullback := by
    have h := c.is_pullback_final_map
    rwa [marked_toPrincipalization_structureMap, marked_toPrincipalization_structureMap] at h
  valid := hStandard9

theorem terminal_residual_ideal_comap (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A : ResolutionAlgorithm.{u}) (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hDimLe18 : T.dim ≤ n) (hDimLePrime : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealComap : T'.ideal = T.ideal.comap g)
    (hBoundaryPullback : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap)) :
    terminalResidualIdeal T' s' = (terminalResidualIdeal T s).comap c.finalMap := by
  have hBasic5 := hG.monomialData
  have hDimMono2 := BoundaryIntersectionHypotheses.terminal_dim_le hBasic5 T hT s
  have hProduct9 := BoundaryIntersectionHypotheses.terminal_problem_is_standard2 hBasic5 T hT s
  have hTargetValid := BoundaryIntersectionHypotheses.terminal_problem_is_standard2 hBasic5 T' hT' s'
  have hTargetStandard := is_standard_of_ideal_mult_eq hFinalIdealEq hMult hTargetValid
  have hOrderLe6 := hbc.descent2 (ReindexedPullbackData.terminalBaseChangeSquare g s s' c hDimMono2 hProduct9)
    (s'.boundary s'.length) hFinalBoundaryEq.symm hTargetStandard
  have h0 : terminalResidualIdeal T' s' = residualPart (s'.boundary s'.length) (s'.ideal s'.length) :=
    rfl
  have h1 : terminalResidualIdeal T s = residualPart (s.boundary s.length) (s.ideal s.length) := rfl
  rw [h0, h1, hFinalIdealEq]
  exact hOrderLe6

theorem terminal_residual_order_le2 (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A : ResolutionAlgorithm.{u}) (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap)) :
    terminalResidualOrder T' s' ≤ terminalResidualOrder T s := by
  have key : terminalResidualIdeal T' s' = (terminalResidualIdeal T s).comap c.finalMap :=
    terminal_residual_ideal_comap hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq
  have hvalid : (ResolutionProblem.mk T.base (s.obj s.length) (s.toPrincipalization2.stageStructureMap s.length)
      (s.ideal s.length) T.mult (s.boundary s.length)).Valid3 :=
    hG.monomialData.stageStandard T hT s.toPrincipalization2 s.length le_rfl
  have hSplit23 : ∀ (J : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      orderAt (J.comap c.finalMap) y = orderAt J (c.finalMap.base y) :=
    hbc.order (s.obj s.length) (s.toPrincipalization2.toBlowupSequence2.structureMap2 s.length)
      (s.toPrincipalization2.stageStructureMap s.length) (s.ideal s.length) (s.boundary s.length) hvalid
      (MarkedBlowupSequence.stageStructureMap_eq s.toPrincipalization2 s.length).symm
      (s'.obj s'.length) c.finalMap (s'.toPrincipalization2.toBlowupSequence2.structureMap2 s'.length)
      c.is_pullback_final_map
  have hOrderLe6 : ∀ y : ↥(s'.obj s'.length),
      orderAt (terminalResidualIdeal T' s') y ≤ (terminalResidualOrder T s : ℕ∞) := by
    intro y
    have h1 : orderAt (terminalResidualIdeal T' s') y
        = orderAt (terminalResidualIdeal T s) (c.finalMap.base y) :=
      (congrArg (fun I : (s'.obj s'.length).IdealSheafData => orderAt I y) key).trans
        (hSplit23 (terminalResidualIdeal T s) y)
    exact le_of_eq_of_le h1
      (order_at_le_terminal_residual_order hG hT s (c.finalMap.base y))
  show sSup {m : ℕ | ∃ x : ↥(s'.obj s'.length), (m : ℕ∞) ≤ orderAt (terminalResidualIdeal T' s') x}
      ≤ terminalResidualOrder T s
  refine csSup_le' ?_
  intro m hm
  obtain ⟨y, hy⟩ := hm
  have hcast : (m : ℕ∞) ≤ (terminalResidualOrder T s : ℕ∞) := hy.trans (hOrderLe6 y)
  exact_mod_cast hcast

private theorem order_sup_on_le_of_pointwise_bound {X : Scheme.{u}} (N : X.IdealSheafData) (S : Set ↥X)
    (K : ℕ) (h : ∀ m : ℕ, ∀ x ∈ S, (m : ℕ∞) ≤ orderAt N x → m ≤ K) :
    orderSupOn N S ≤ K := by
  unfold orderSupOn
  refine csSup_le' ?_
  intro m hmem
  obtain ⟨x, hx, hxProp⟩ := hmem
  exact h m x hx hxProp

theorem residual_order_on_marked_locus_le (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A : ResolutionAlgorithm.{u}) (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap)) :
    residualOrderOnMarkedLocus T' s' ≤ residualOrderOnMarkedLocus T s := by
  have hBasic5 := hG.monomialData
  have hDimMono2 := BoundaryIntersectionHypotheses.terminal_dim_le hBasic5 T hT s
  have hProduct9 := BoundaryIntersectionHypotheses.terminal_problem_is_standard2 hBasic5 T hT s
  have hIdealPullbackAt : ∀ (idealData : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      orderAt (idealData.comap c.finalMap) y = orderAt idealData (c.finalMap.base y) :=
    fun idealData y =>
      BaseChangeSquare.orderAt_comap_left (ReindexedPullbackData.terminalBaseChangeSquare g s s' c hDimMono2 hProduct9) hT
        hbc.order idealData y
  have hNM : terminalResidualIdeal T' s' = (terminalResidualIdeal T s).comap c.finalMap :=
    terminal_residual_ideal_comap hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq
  have hOrderLe6 : residualOrderOnMarkedLocus T' s' =
      orderSupOn (terminalResidualIdeal T' s') (orderLocus (s'.ideal s'.length) T'.mult) := rfl
  rw [hOrderLe6]
  refine order_sup_on_le_of_pointwise_bound _ _ _ ?_
  intro m x' hx' hm
  have hEq1 : orderAt (s'.ideal s'.length) x' = orderAt (s.ideal s.length) (c.finalMap.base x') :=
    (congrArg (fun I => orderAt I x') hFinalIdealEq).trans (hIdealPullbackAt (s.ideal s.length) x')
  have hOrderEq : orderAt (terminalResidualIdeal T' s') x'
      = orderAt (terminalResidualIdeal T s) (c.finalMap.base x') :=
    (congrArg (fun I => orderAt I x') hNM).trans (hIdealPullbackAt (terminalResidualIdeal T s) x')
  have h1 : ((T'.mult : ℕ) : ℕ∞) ≤ orderAt (s'.ideal s'.length) x' :=
    (mem_order_locus_iff _ _ _).1 hx'
  have hMultEq : ((T.mult : ℕ) : ℕ∞) = ((T'.mult : ℕ) : ℕ∞) := by rw [hMult]
  have h3 : ((T.mult : ℕ) : ℕ∞) ≤ orderAt (s.ideal s.length) (c.finalMap.base x') :=
    hMultEq.trans_le (h1.trans_eq hEq1)
  have hMemLocus : c.finalMap.base x' ∈ orderLocus (s.ideal s.length) T.mult :=
    (mem_order_locus_iff _ _ _).2 h3
  have hle := terminal_residual_order_le hG hT s (c.finalMap.base x') hMemLocus
  have hfin : ((m : ℕ) : ℕ∞) ≤ ((residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) := (hm.trans_eq hOrderEq).trans hle
  exact_mod_cast hfin

private theorem order_locus_sup_nonempty_of_bound {X : Scheme.{u}} (N : X.IdealSheafData)
    (x₀ : ↥X)
    (hbound : ∀ x : ↥X,
      orderAt N x ≤ ((sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y} : ℕ) : ℕ∞)) :
    (orderLocus N (sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y})).Nonempty := by
  have hNonempty : {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y}.Nonempty := by
    refine ⟨0, x₀, ?_⟩
    simp
  have hbdd : BddAbove {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y} := by
    refine ⟨sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ orderAt N y}, ?_⟩
    intro m hm
    obtain ⟨y, hy⟩ := hm
    have h := hy.trans (hbound y)
    exact_mod_cast h
  obtain ⟨y, hy⟩ := Nat.sSup_mem hNonempty hbdd
  exact ⟨y, (mem_order_locus_iff N _ y).2 hy⟩

theorem residual_step_enabled_of_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A : ResolutionAlgorithm.{u}) (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (hcont : ResidualStepEnabled T' s') : ResidualStepEnabled T s := by
  have hle : terminalResidualOrder T' s' ≤ terminalResidualOrder T s :=
    terminal_residual_order_le2 hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc s s'
      c hFinalIdealEq hFinalBoundaryEq
  unfold ResidualStepEnabled at hcont ⊢
  obtain ⟨h1, h2⟩ := hcont
  obtain ⟨x', -⟩ := h2
  rw [hMult] at h1
  refine ⟨le_trans h1 hle, ?_⟩
  have hbound : ∀ x : ↥(s.obj s.length),
      orderAt (terminalResidualIdeal T s) x ≤ ((terminalResidualOrder T s : ℕ) : ℕ∞) :=
    fun x => order_at_le_terminal_residual_order hG hT s x
  exact order_locus_sup_nonempty_of_bound (terminalResidualIdeal T s) (c.finalMap.base x') hbound

theorem mixed_step_enabled_of_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A : ResolutionAlgorithm.{u}) (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (hcont : MixedStepEnabled T' s') : MixedStepEnabled T s := by
  have hle : residualOrderOnMarkedLocus T' s' ≤ residualOrderOnMarkedLocus T s :=
    residual_order_on_marked_locus_le hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc
      s s' c hFinalIdealEq hFinalBoundaryEq
  unfold MixedStepEnabled at hcont ⊢
  omega

private theorem comap_sup_powers {A B : Scheme.{u}} (f : A ⟶ B) (N J : B.IdealSheafData)
    (a b : ℕ) : (N ^ a ⊔ J ^ b).comap f = (N.comap f) ^ a ⊔ (J.comap f) ^ b := by
  simp only [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow]

private theorem sup_powers_eq_comap_of_eq {A B : Scheme.{u}} (f : A ⟶ B)
    (N₁ N₂ : B.IdealSheafData) (M₁ M₂ : A.IdealSheafData) (a a' b b' : ℕ)
    (h₁ : M₁ = N₁.comap f) (h₂ : M₂ = N₂.comap f) (ha : a = a') (hb : b = b') :
    M₁ ^ a ⊔ M₂ ^ b = (N₁ ^ a' ⊔ N₂ ^ b').comap f := by
  subst h₁
  subst h₂
  subst ha
  subst hb
  exact (comap_sup_powers f N₁ N₂ _ _).symm

theorem mixed_power_ideal_comap_of_order_eq (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A : ResolutionAlgorithm.{u}) (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (hOrderEq4 : residualOrderOnMarkedLocus T' s' = residualOrderOnMarkedLocus T s) :
    mixedPowerIdeal T' s' = (mixedPowerIdeal T s).comap c.finalMap := by
  have hNM := terminal_residual_ideal_comap hG hinv n A T T' g hT hT' hdim hDimLe17
    hMult hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq
  unfold mixedPowerIdeal
  exact sup_powers_eq_comap_of_eq _ _ _ _ _ T'.mult T.mult (residualOrderOnMarkedLocus T' s') (residualOrderOnMarkedLocus T s)
    hNM hFinalIdealEq hMult hOrderEq4

private theorem append_recursive_eq_self_of_none (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim)
    (h : tryRemarkSequence s J μ (rc (terminalResolutionProblem T s J μ) hd) = none) :
    appendRecursiveResolution hinv T rc s J μ = s := by
  have h1 : appendRecursiveResolution hinv T rc s J μ = appendIfRemarkable hinv s J μ (rc (terminalResolutionProblem T s J μ) hd) := by
    unfold appendRecursiveResolution
    exact dif_pos hd
  rw [h1]
  unfold appendIfRemarkable
  rw [h]

private theorem append_recursive_eq_append_of_some (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim)
    (d : MarkedBlowupSequenceData (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (h : tryRemarkSequence s J μ (rc (terminalResolutionProblem T s J μ) hd) = some d) :
    appendRecursiveResolution hinv T rc s J μ = s.append4 d hinv := by
  have h1 : appendRecursiveResolution hinv T rc s J μ = appendIfRemarkable hinv s J μ (rc (terminalResolutionProblem T s J μ) hd) := by
    unfold appendRecursiveResolution
    exact dif_pos hd
  rw [h1]
  unfold appendIfRemarkable
  rw [h]

private def auxiliaryTerminalBaseChangeSquare (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hdim : schemeDimNat (s.obj s.length) ≤ T.dim)
    (hIndexJ : (terminalResolutionProblem T s J μ).Valid3) :
    BaseChangeSquare T g where
  sourceModel := s.obj s.length
  targetModel := s'.obj s'.length
  proj7 := s.proj s.length
  structureMap2 := s.proj s.length ≫ T.structureMap2
  ideal := J
  mult := μ
  boundary := s.boundary s.length
  left := c.finalMap
  top := s'.proj s'.length
  proj_comp := rfl
  dim_le := hdim
  isPullback := by
    have h := c.is_pullback_final_map
    rwa [marked_toPrincipalization_structureMap, marked_toPrincipalization_structureMap] at h
  valid := hIndexJ

private theorem reindexed_pullback_of_remark_some {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k₁)} {q : Y ⟶ Spec (CommRingCat.of k₂)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m' E')
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (K : (s'.obj s'.length).IdealSheafData) (ν : ℕ)
    (f : s'.obj s'.length ⟶ s.obj s.length)
    (σ : MarkedBlowupSequence (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (σ' : MarkedBlowupSequence (s'.proj s'.length ≫ q) K ν (s'.boundary s'.length))
    (d : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (d' : MarkedBlowupSequenceData (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length))
    (hRunEq : tryRemarkSequence s J μ σ = some d) (hSomeEq : tryRemarkSequence s' K ν σ' = some d')
    (cc : ReindexedPullbackData f σ'.toBlowupSequence2 σ.toBlowupSequence2) :
    Nonempty (ReindexedPullbackData f d'.toBlowupSequence d.toBlowupSequence) := by
  classical
  by_cases hm : (MarkedBlowupSequenceData.ofMarkedSequence σ).MarkedAdmissible (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length)
  · by_cases hm' : (MarkedBlowupSequenceData.ofMarkedSequence σ').MarkedAdmissible (s'.proj s'.length ≫ q)
        (s'.ideal s'.length) m' (s'.boundary s'.length)
    · have he : tryRemarkSequence s J μ σ = some ((MarkedBlowupSequenceData.ofMarkedSequence σ).toMarked
          (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
        unfold tryRemarkSequence
        exact dif_pos hm
      have hSome : tryRemarkSequence s' K ν σ' = some ((MarkedBlowupSequenceData.ofMarkedSequence σ').toMarked
          (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length) hm') := by
        unfold tryRemarkSequence
        exact dif_pos hm'
      have hInjEq := Option.some.inj (hRunEq.symm.trans he)
      have hdd' := Option.some.inj (hSomeEq.symm.trans hSome)
      subst hInjEq
      subst hdd'
      exact ⟨ReindexedPullbackData.toData2 cc⟩
    · have hnone : tryRemarkSequence s' K ν σ' = none := by
        unfold tryRemarkSequence
        exact dif_neg hm'
      exact absurd (hSomeEq.symm.trans hnone) (Option.some_ne_none d')
  · have hnone : tryRemarkSequence s J μ σ = none := by
      unfold tryRemarkSequence
      exact dif_neg hm
    exact absurd (hRunEq.symm.trans hnone) (Option.some_ne_none d)

theorem append_recursive_reindexed_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hRel8 : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hDimLe18 : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMultEq2 : T'.mult = T.mult) (hIdealComap : T'.ideal = T.ideal.comap g)
    (hBoundaryPullback : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealComap : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hIndexJ : (terminalResolutionProblem T s J μ).Valid3)
    (hJ' : (terminalResolutionProblem T' s' (J.comap c.finalMap) μ).Valid3)
    (hSplit23 : ∀ x : ↥(s.obj s.length), orderAt J x ≤ (μ : ℕ∞))
    (hDimCompat : ∀ (h : (terminalResolutionProblem T s J μ).dim ≤ T.dim)
      (h' : (terminalResolutionProblem T' s' (J.comap c.finalMap) μ).dim ≤ T'.dim),
      tryRemarkSequence s J μ (restrictAlgorithmToDimension T A (terminalResolutionProblem T s J μ) h) = none ↔
        tryRemarkSequence s' (J.comap c.finalMap) μ
          (restrictAlgorithmToDimension T' A (terminalResolutionProblem T' s' (J.comap c.finalMap) μ) h') = none) :
    Nonempty (ReindexedPullbackData g
      (appendRecursiveResolution hinv T' (restrictAlgorithmToDimension T' A) s' (J.comap c.finalMap) μ).toPrincipalization2.toBlowupSequence2
      (appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ).toPrincipalization2.toBlowupSequence2) := by
  classical
  have hBasic5 := hG.monomialData
  have hDimMono2 : schemeDimNat (s.obj s.length) ≤ T.dim :=
    BoundaryIntersectionHypotheses.terminal_dim_le hBasic5 T hT s
  have hTargetDim : schemeDimNat (s'.obj s'.length) ≤ T'.dim :=
    BoundaryIntersectionHypotheses.terminal_dim_le hBasic5 T' hT' s'
  have hFinalDimLe : schemeDimNat (s'.obj s'.length) ≤ n := le_trans hTargetDim hDimLe17
  have hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim := hDimMono2
  have hd' : (terminalResolutionProblem T' s' (J.comap c.finalMap) μ).dim ≤ T'.dim := hTargetDim
  have hiff := hDimCompat hd hd'
  cases hq : tryRemarkSequence s J μ (restrictAlgorithmToDimension T A (terminalResolutionProblem T s J μ) hd) with
  | none =>
      have hNone : tryRemarkSequence s' (J.comap c.finalMap) μ
          (restrictAlgorithmToDimension T' A (terminalResolutionProblem T' s' (J.comap c.finalMap) μ) hd') = none := hiff.mp hq
      rw [append_recursive_eq_self_of_none hinv T (restrictAlgorithmToDimension T A) s J μ hd hq,
        append_recursive_eq_self_of_none hinv T' (restrictAlgorithmToDimension T' A) s' (J.comap c.finalMap) μ hd' hNone]
      exact ⟨c⟩
  | some d =>
      cases hq' : tryRemarkSequence s' (J.comap c.finalMap) μ
          (restrictAlgorithmToDimension T' A (terminalResolutionProblem T' s' (J.comap c.finalMap) μ) hd') with
      | none => exact absurd (hq.symm.trans (hiff.mpr hq')) (Option.some_ne_none d)
      | some d' =>
          have hCompat : isPullbackAfterOmittingEmptyCenters c.finalMap
              (restrictAlgorithmToDimension T' A (terminalResolutionProblem T' s' (J.comap c.finalMap) μ) hd').toBlowupSequence2
              (restrictAlgorithmToDimension T A (terminalResolutionProblem T s J μ) hd).toBlowupSequence2 :=
            hbc.rule (auxiliaryTerminalBaseChangeSquare T T' g s s' c J μ hDimMono2 hIndexJ) hSplit23 (s'.boundary s'.length)
              hFinalBoundaryEq.symm hJ' hFinalDimLe
          obtain ⟨cc⟩ := hCompat.nonempty_reindexed_pullback_data
          obtain ⟨e⟩ := reindexed_pullback_of_remark_some s s' J μ (J.comap c.finalMap) μ
            c.finalMap (restrictAlgorithmToDimension T A (terminalResolutionProblem T s J μ) hd)
            (restrictAlgorithmToDimension T' A (terminalResolutionProblem T' s' (J.comap c.finalMap) μ) hd') d d' hq hq' cc
          rw [append_recursive_eq_append_of_some hinv T (restrictAlgorithmToDimension T A) s J μ hd d hq,
            append_recursive_eq_append_of_some hinv T' (restrictAlgorithmToDimension T' A) s' (J.comap c.finalMap) μ
              hd' d' hq']
          exact (append_principalization_pullback_fields g s d s' d' hinv c e).nonempty_reindexed_pullback_data

private theorem triple_comp_base_apply {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : ↥A) : (f ≫ g ≫ h).base a = h.base (g.base (f.base a)) := rfl

private noncomputable def remarkAdmissibleSequence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : MarkedBlowupSequence (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (MarkedBlowupSequenceData.ofMarkedSequence σ).MarkedAdmissible (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  (MarkedBlowupSequenceData.ofMarkedSequence σ).toMarked (s.proj s.length ≫ p) (s.ideal s.length) m
    (s.boundary s.length) hm

private theorem stage_order_locus_maps_to_initial (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (hIndexJ : (terminalResolutionProblem T s J μ).Valid3)
    (σ : MarkedBlowupSequence (s.proj s.length ≫ T.structureMap2) J μ (s.boundary s.length))
    (j : ℕ) (hj : j ≤ σ.toBlowupSequence2.length) (z : ↥(σ.toBlowupSequence2.obj2 j))
    (hz : z ∈ orderLocus (σ.ideal j) μ) :
    (σ.toBlowupSequence2.structureMap2 j).base z ∈ orderLocus J μ := by
  have hStandard9 : ∀ l ≤ σ.toBlowupSequence2.length, ((terminalResolutionProblem T s J μ).stageProblem σ l).Valid3 := by
    intro l hl
    exact hG.monomialData.stageStandard (terminalResolutionProblem T s J μ) hIndexJ σ l hl
  have hsub := MarkedBlowupSequence.order_locus_subset_preimage_stage
    (order_preserved_of_boundary_hypotheses hG.monomialData)
    (terminalResolutionProblem T s J μ) σ hStandard9 μ le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toBlowupSequence2.dropUnit (Nat.zero_le j)).base z ∈ orderLocus (σ.ideal 0) μ := hsub hz
  rw [σ.boundary5, hinv.order_locus_comap_smooth σ.toBlowupSequence2.isoZero J μ] at h0
  have hcomp : (σ.toBlowupSequence2.structureMap2 j).base z
      = (σ.toBlowupSequence2.isoZero.hom).base ((σ.toBlowupSequence2.dropUnit (Nat.zero_le j)).base z) := by
    rw [BlowupSequence2.stage_map_eq_transition_comp_iso]
    simp
  rw [hcomp]
  exact h0

private theorem appended_center_projects_to_locus (hG : ResolutionBlowupHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (hIndexJ : (terminalResolutionProblem T s J μ).Valid3)
    (σ : MarkedBlowupSequence (s.proj s.length ≫ T.structureMap2) J μ (s.boundary s.length))
    (hm : (MarkedBlowupSequenceData.ofMarkedSequence σ).MarkedAdmissible (s.proj s.length ≫ T.structureMap2)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (i : ℕ) (hi₀ : s.length ≤ i)
    (hi : i < (s.append4 (remarkAdmissibleSequence s J μ σ hm) hinv).length)
    (z : ↥((s.append4 (remarkAdmissibleSequence s J μ σ hm) hinv).obj i))
    (hz : z ∈ ((s.append4 (remarkAdmissibleSequence s J μ σ hm) hinv).center i).support) :
    ∃ x : ↥(s.obj s.length), x ∈ orderLocus J μ ∧
      ((s.append4 (remarkAdmissibleSequence s J μ σ hm) hinv).proj i).base z = (s.proj s.length).base x := by
  have hdl : (remarkAdmissibleSequence s J μ σ hm).length = σ.toBlowupSequence2.length := rfl
  rw [MarkedBlowupSequenceData.append_length, hdl] at hi
  have hProjEq3 : ∀ j : ℕ, (remarkAdmissibleSequence s J μ σ hm).proj j = σ.toBlowupSequence2.structureMap2 j := by
    intro j
    refine Eq.trans (MarkedBlowupSequenceData.proj_eq_sequence_proj (remarkAdmissibleSequence s J μ σ hm) j) ?_
    exact BlowupSequenceData.roundtrip_structureMap σ.toBlowupSequence2 j
  rcases Nat.eq_or_lt_of_le hi₀ with heq | hlt
  · subst heq
    have hLenPos : 0 < σ.toBlowupSequence2.length := by omega
    have hSupportMem : z ∈ ((s.appendedSequence (remarkAdmissibleSequence s J μ σ hm)).center s.length).support := hz
    rw [MarkedBlowupSequenceData.appendedSequence_center_at_length s (remarkAdmissibleSequence s J μ σ hm)] at hSupportMem
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.1 hSupportMem
    have hz3 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.1 hz2
    have hBaseEq : (σ.toBlowupSequence2.isoZero.inv).base
        ((eqToHom (MarkedBlowupSequenceData.appendedSequence_obj_of_le s (remarkAdmissibleSequence s J μ σ hm)
          (le_refl s.length))).base z) ∈ orderLocus (σ.ideal 0) μ :=
      σ.stepValid 0 hLenPos hz3
    have hx0 := stage_order_locus_maps_to_initial hG hinv T s J μ hIndexJ σ 0 (Nat.zero_le _) _ hBaseEq
    refine ⟨(eqToHom (MarkedBlowupSequenceData.appendedSequence_obj_of_le s (remarkAdmissibleSequence s J μ σ hm)
      (le_refl s.length))).base z, ?_, ?_⟩
    · rw [BlowupSequence2.stage_map_zero] at hx0
      have hcan : ∀ u : ↥(s.obj s.length),
          (σ.toBlowupSequence2.isoZero.hom).base ((σ.toBlowupSequence2.isoZero.inv).base u) = u := by
        intro u
        simp
      rwa [hcan] at hx0
    · rw [MarkedBlowupSequenceData.append_proj,
        MarkedBlowupSequenceData.appendProj_of_le s (remarkAdmissibleSequence s J μ σ hm) (le_refl s.length)]
      exact AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
  · have hIdxLt : i - s.length < σ.toBlowupSequence2.length := by omega
    have hSupportMem : z ∈ ((s.appendedSequence (remarkAdmissibleSequence s J μ σ         hm)).center i).support := hz
    rw [MarkedBlowupSequenceData.appendedSequence_center_of_gt s (remarkAdmissibleSequence                          s J μ σ hm) hlt] at hSupportMem
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.1 hSupportMem
    have hz3 : ((eqToHom (MarkedBlowupSequenceData.appendedSequence_obj_of_gt                   s (remarkAdmissibleSequence s J μ σ hm)
        hlt)).base z) ∈ orderLocus (σ.ideal (i - s.length))    μ :=
      σ.stepValid (i - s.length) hIdxLt hz2
    have hx0 := stage_order_locus_maps_to_initial hG hinv T s J                       μ hIndexJ σ (i - s.length)
      (le_of_lt hIdxLt) _ hz3
    refine ⟨_, hx0, ?_⟩
    rw [MarkedBlowupSequenceData.append_proj,
      MarkedBlowupSequenceData.appendProj_of_gt s (remarkAdmissibleSequence s J                        μ σ hm) hlt, hProjEq3]
    exact triple_comp_base_apply _ _ _ z

private theorem appended_center_avoids_base_image (hG : ResolutionBlowupHypotheses.{u})
    (hinv : IsoTransportAxioms.{u})
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme) (hT : T.Valid3)
    (n : ℕ) (A : ResolutionAlgorithm.{u})
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (hIndexJ : (terminalResolutionProblem T s J μ).Valid3)
    (hempty : orderLocus (J.comap c.finalMap) μ = ∅)
    (σ : MarkedBlowupSequence (s.proj s.length ≫ T.structureMap2) J μ (s.boundary s.length))
    (hm : (MarkedBlowupSequenceData.ofMarkedSequence σ).MarkedAdmissible (s.proj s.length ≫ T.structureMap2)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (D : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (hD : D = s.append4 (remarkAdmissibleSequence s J μ σ hm) hinv)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < D.length)
    (z : ↥(D.obj i)) (hz : z ∈ (D.center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((D.proj i).base z) := by
  subst hD
  obtain ⟨x, hx, hProjEq9⟩ :=
    appended_center_projects_to_locus hG hinv T s J μ hIndexJ σ hm i hi₀ hi z hz
  intro hcon
  rw [hProjEq9] at hcon
  have hsq : IsPullback c.finalMap (s'.proj s'.length) (s.proj s.length) g := by
    have h := c.is_pullback_final_map
    rwa [marked_toPrincipalization_structureMap, marked_toPrincipalization_structureMap] at h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq x y hcon.symm
  have hDimMono2 := BoundaryIntersectionHypotheses.terminal_dim_le hG.monomialData T hT s
  have hProduct9 := BoundaryIntersectionHypotheses.terminal_problem_is_standard2 hG.monomialData T hT s
  have hSplit23 : orderAt (J.comap c.finalMap) w = orderAt J (c.finalMap.base w) :=
    BaseChangeSquare.orderAt_comap_left (ReindexedPullbackData.terminalBaseChangeSquare g s s' c hDimMono2 hProduct9) hT
      hbc.order J w
  have hmem : w ∈ orderLocus (J.comap c.finalMap) μ := by
    rw [mem_order_locus_iff, hSplit23, hw]
    exact (mem_order_locus_iff J μ x).1 hx
  rw [hempty] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

theorem recursive_centers_avoid_base_image (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hRel8 : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hStandard11 : T'.Valid3) (hDimLe18 : T.dim ≤ n) (hDimLePrime : T'.dim ≤ n)
    (hMultEq2 : T'.mult = T.mult) (hIdealComap : T'.ideal = T.ideal.comap g)
    (hBoundaryPullback : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealComap : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryPullback : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hIndexJ : (terminalResolutionProblem T s J μ).Valid3)
    (hempty : orderLocus (J.comap c.finalMap) μ = ∅)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < (appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ).length)
    (z : ↥((appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ).obj i))
    (hz : z ∈ ((appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ).center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ).proj i).base z := by
  classical
  by_cases hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim
  · by_cases hm : (MarkedBlowupSequenceData.ofMarkedSequence (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s J μ hd)).MarkedAdmissible
        (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult (s.boundary s.length)
    · exact appended_center_avoids_base_image hG hinv T T' g hT n A hbc s s' c J μ hIndexJ hempty
        (recursiveTerminalResolution T (restrictAlgorithmToDimension T A) s J μ hd) hm (appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ)
        (append_recursive_of_compatible hinv T (restrictAlgorithmToDimension T A) s J μ hd hm) i hi₀ hi z hz y
    · exfalso
      have hrs : tryRemarkSequence s J μ (restrictAlgorithmToDimension T A (terminalResolutionProblem T s J μ) hd) = none := by
        unfold tryRemarkSequence
        exact dif_neg hm
      have h1 : appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ
          = appendIfRemarkable hinv s J μ (restrictAlgorithmToDimension T A (terminalResolutionProblem T s J μ) hd) := by
        unfold appendRecursiveResolution
        exact dif_pos hd
      have he : appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ = s := by
        rw [h1]
        unfold appendIfRemarkable
        rw [hrs]
      rw [he] at hi
      omega
  · exfalso
    have he : appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ = s := by
      unfold appendRecursiveResolution
      exact dif_neg hd
    rw [he] at hi
    omega

private theorem append_recursive_eq_self_or_append (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    appendRecursiveResolution hinv T rc s J μ = s ∨
      ∃ t : MarkedBlowupSequenceData (s.proj s.length ≫ T.structureMap2) (s.ideal s.length) T.mult
        (s.boundary s.length), appendRecursiveResolution hinv T rc s J μ = s.append4 t hinv := by
  unfold appendRecursiveResolution
  by_cases hd : (terminalResolutionProblem T s J μ).dim ≤ T.dim
  · rw [dif_pos hd]
    unfold appendIfRemarkable
    cases hRunEq : tryRemarkSequence s J μ (rc (terminalResolutionProblem T s J μ) hd) with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · rw [dif_neg hd]
    exact Or.inl rfl

theorem pullback_append_of_empty_order_locus (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hIndexJ : (terminalResolutionProblem T s J μ).Valid3)
    (hempty : orderLocus (J.comap c.finalMap) μ = ∅) :
    Nonempty (ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2
      (appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s J μ).toPrincipalization2.toBlowupSequence2) := by
  rcases append_recursive_eq_self_or_append hinv T (restrictAlgorithmToDimension T A) s J μ with heq | ⟨t, heq⟩
  · rw [heq]
    exact ⟨c⟩
  · have hStepResult := recursive_centers_avoid_base_image hG hinv n A B hspec T T' g hT hT' hdim
      hDimLe17 hMult hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq J μ hIndexJ hempty
    have hCompEq : (s.append4 t hinv).toBlowupSequenceData
        = s.toBlowupSequenceData.append4 t.toBlowupSequenceData := by
      rw [MarkedBlowupSequenceData.append_toBlowupSequenceData]
      rfl
    have hseq : (s.append4 t hinv).toPrincipalization2.toBlowupSequence2
        = (s.toBlowupSequenceData.append4 t.toBlowupSequenceData).toBlowupSequence :=
      congrArg (fun D : BlowupSequenceData T.scheme => D.toBlowupSequence) hCompEq
    have h0 : ∀ i : ℕ, s.length ≤ i → i < (s.append4 t hinv).length →
        ∀ z : ↥((s.append4 t hinv).obj i), z ∈ ((s.append4 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.append4 t hinv).proj i).base z := by
      rw [← heq]
      exact hStepResult
    have hRange : ∀ i : ℕ, s.length ≤ i → i < s.length + t.length →
        ∀ z : ↥((s.append4 t hinv).obj i), z ∈ ((s.append4 t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.append4 t hinv).proj i).base z := by
      intro i hIndexZero2 hi
      refine h0 i hIndexZero2 ?_
      rw [MarkedBlowupSequenceData.append_length]
      exact hi
    have hProjEq9 : ∀ i : ℕ,
        (s.append4 t hinv).toBlowupSequenceData.proj i = (s.append4 t hinv).proj i := by
      intro i
      rw [MarkedBlowupSequenceData.proj_eq_sequence_proj]
      exact (BlowupSequenceData.toBlowupSequence_proj (s.append4 t hinv).toBlowupSequenceData i).symm
    have key : ∀ i : ℕ, s.toBlowupSequenceData.length ≤ i →
        i < s.toBlowupSequenceData.length + t.toBlowupSequenceData.length →
        ∀ z : ↥((s.toBlowupSequenceData.append4 t.toBlowupSequenceData).obj i),
          z ∈ ((s.toBlowupSequenceData.append4 t.toBlowupSequenceData).center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((s.toBlowupSequenceData.append4 t.toBlowupSequenceData).proj i).base z := by
      rw [← hCompEq]
      intro i hIndexZero2 hi z hz y
      rw [hProjEq9 i]
      exact hRange i hIndexZero2 hi z hz y
    rw [heq, hseq]
    exact ReindexedPullbackData.nonempty_append_of_avoids_tail g s'.toBlowupSequenceData s.toBlowupSequenceData
      t.toBlowupSequenceData c key

theorem residual_step_reindexed_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (hcont : ResidualStepEnabled T s) (hcont' : ResidualStepEnabled T' s')
    (hOrderEq4 : terminalResidualOrder T' s' = terminalResidualOrder T s)
    (hDimCompat : ∀ (h : (terminalResolutionProblem T s (terminalResidualIdeal T s) (terminalResidualOrder T s)).dim ≤ T.dim)
      (h' : (terminalResolutionProblem T' s' ((terminalResidualIdeal T s).comap c.finalMap)
        (terminalResidualOrder T s)).dim ≤ T'.dim),
      tryRemarkSequence s (terminalResidualIdeal T s) (terminalResidualOrder T s)
          (restrictAlgorithmToDimension T A (terminalResolutionProblem T s (terminalResidualIdeal T s) (terminalResidualOrder T s)) h) = none ↔
        tryRemarkSequence s' ((terminalResidualIdeal T s).comap c.finalMap) (terminalResidualOrder T s)
          (restrictAlgorithmToDimension T' A
            (terminalResolutionProblem T' s' ((terminalResidualIdeal T s).comap c.finalMap) (terminalResidualOrder T s)) h')
          = none) :
    Nonempty (ReindexedPullbackData g
      (residualResolutionStep hinv T' (restrictAlgorithmToDimension T' A) s').toPrincipalization2.toBlowupSequence2
      (residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s).toPrincipalization2.toBlowupSequence2) := by
  have hNM : terminalResidualIdeal T' s' = (terminalResidualIdeal T s).comap c.finalMap :=
    terminal_residual_ideal_comap hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq
  have hIndexJ : (terminalResolutionProblem T s (terminalResidualIdeal T s) (terminalResidualOrder T s)).Valid3 :=
    terminal_residual_problem_standard hG hT s hcont
  have hJ' : (terminalResolutionProblem T' s' (terminalResidualIdeal T' s') (terminalResidualOrder T' s')).Valid3 :=
    terminal_residual_problem_standard hG hT' s' hcont'
  rw [hNM, hOrderEq4] at hJ'
  have hSplit23 : ∀ x : ↥(s.obj s.length),
      orderAt (terminalResidualIdeal T s) x ≤ ((terminalResidualOrder T s : ℕ) : ℕ∞) :=
    fun x => order_at_le_terminal_residual_order hG hT s x
  have key := append_recursive_reindexed_pullback hG hinv n A B hspec T T' g hT hT' hdim hDimLe17
    hMult hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq (terminalResidualIdeal T s) (terminalResidualOrder T s)
    hIndexJ hJ' hSplit23 hDimCompat
  have hL : residualResolutionStep hinv T (restrictAlgorithmToDimension T A) s
      = appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s (terminalResidualIdeal T s) (terminalResidualOrder T s) := rfl
  have hU : residualResolutionStep hinv T' (restrictAlgorithmToDimension T' A) s'
      = appendRecursiveResolution hinv T' (restrictAlgorithmToDimension T' A) s' (terminalResidualIdeal T' s') (terminalResidualOrder T' s') := rfl
  rw [hNM, hOrderEq4] at hU
  rw [hL, hU]
  exact key

private theorem append_recursive_congr (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (rc : (S : ResolutionProblem.{u}) → S.dim ≤ T.dim → S.Resolution3)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν) :
    appendRecursiveResolution hinv T rc s J μ = appendRecursiveResolution hinv T rc s K ν := by
  subst hJK
  subst hμν
  rfl

private theorem terminal_standard_of_ideal_mult_eq (T : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : (terminalResolutionProblem T s J μ).Valid3) : (terminalResolutionProblem T s K ν).Valid3 := by
  subst hJK
  subst hμν
  exact h

theorem mixed_step_reindexed_pullback (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (n : ℕ) (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B)
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (hcont : MixedStepEnabled T s) (hcont' : MixedStepEnabled T' s')
    (hOrderEq4 : residualOrderOnMarkedLocus T' s' = residualOrderOnMarkedLocus T s)
    (hDimCompat : ∀ (h : (terminalResolutionProblem T s (mixedPowerIdeal T s)
        (T.mult * residualOrderOnMarkedLocus T s)).dim ≤ T.dim)
      (h' : (terminalResolutionProblem T' s' ((mixedPowerIdeal T s).comap c.finalMap)
        (T.mult * residualOrderOnMarkedLocus T s)).dim ≤ T'.dim),
      tryRemarkSequence s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
          (restrictAlgorithmToDimension T A
            (terminalResolutionProblem T s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)) h) = none ↔
        tryRemarkSequence s' ((mixedPowerIdeal T s).comap c.finalMap) (T.mult * residualOrderOnMarkedLocus T s)
          (restrictAlgorithmToDimension T' A
            (terminalResolutionProblem T' s' ((mixedPowerIdeal T s).comap c.finalMap)
              (T.mult * residualOrderOnMarkedLocus T s)) h') = none) :
    Nonempty (ReindexedPullbackData g
      (mixedResolutionStep hinv T' (restrictAlgorithmToDimension T' A) s').toPrincipalization2.toBlowupSequence2
      (mixedResolutionStep hinv T (restrictAlgorithmToDimension T A) s).toPrincipalization2.toBlowupSequence2) := by
  have hIdealEq6 : mixedPowerIdeal T' s' = (mixedPowerIdeal T s).comap c.finalMap :=
    mixed_power_ideal_comap_of_order_eq hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq hOrderEq4
  have hMultEq3 : T'.mult * residualOrderOnMarkedLocus T' s' = T.mult * residualOrderOnMarkedLocus T s := by
    rw [hOrderEq4, hMult]
  have hIndexJ : (terminalResolutionProblem T s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)).Valid3 :=
    mixed_power_problem_standard hG hT s hcont
  have hStandard : (terminalResolutionProblem T' s' (mixedPowerIdeal T' s') (T'.mult * residualOrderOnMarkedLocus T' s')).Valid3 :=
    mixed_power_problem_standard hG hT' s' hcont'
  have hJ' : (terminalResolutionProblem T' s' ((mixedPowerIdeal T s).comap c.finalMap)
      (T.mult * residualOrderOnMarkedLocus T s)).Valid3 :=
    terminal_standard_of_ideal_mult_eq T' s' (mixedPowerIdeal T' s')
      ((mixedPowerIdeal T s).comap c.finalMap) (T'.mult * residualOrderOnMarkedLocus T' s')
      (T.mult * residualOrderOnMarkedLocus T s) hIdealEq6 hMultEq3 hStandard
  have hSplit23 := mixed_power_order_le hG hT s hcont
  have hA : mixedResolutionStep hinv T (restrictAlgorithmToDimension T A) s
      = appendRecursiveResolution hinv T (restrictAlgorithmToDimension T A) s (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s) := rfl
  have hB0 : mixedResolutionStep hinv T' (restrictAlgorithmToDimension T' A) s'
      = appendRecursiveResolution hinv T' (restrictAlgorithmToDimension T' A) s' (mixedPowerIdeal T' s')
        (T'.mult * residualOrderOnMarkedLocus T' s') := rfl
  have hB : mixedResolutionStep hinv T' (restrictAlgorithmToDimension T' A) s'
      = appendRecursiveResolution hinv T' (restrictAlgorithmToDimension T' A) s' ((mixedPowerIdeal T s).comap c.finalMap)
        (T.mult * residualOrderOnMarkedLocus T s) :=
    hB0.trans
      (append_recursive_congr hinv T' (restrictAlgorithmToDimension T' A) s' (mixedPowerIdeal T' s')
        ((mixedPowerIdeal T s).comap c.finalMap) (T'.mult * residualOrderOnMarkedLocus T' s')
        (T.mult * residualOrderOnMarkedLocus T s) hIdealEq6 hMultEq3)
  rw [hA, hB]
  exact append_recursive_reindexed_pullback hG hinv n A B hspec T T' g hT hT' hdim hDimLe17 hMult
    hIdealEq hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq (mixedPowerIdeal T s) (T.mult * residualOrderOnMarkedLocus T s)
    hIndexJ hJ' hSplit23 hDimCompat

theorem residual_locus_empty_of_order_drop (hG : ResolutionBlowupHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (n : ℕ) (A : ResolutionAlgorithm.{u})
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (hlt : terminalResidualOrder T' s' < terminalResidualOrder T s) :
    orderLocus ((terminalResidualIdeal T s).comap c.finalMap) (terminalResidualOrder T s) = ∅ := by
  have hNM : terminalResidualIdeal T' s' = (terminalResidualIdeal T s).comap c.finalMap :=
    terminal_residual_ideal_comap hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (mem_order_locus_iff ((terminalResidualIdeal T s).comap c.finalMap) (terminalResidualOrder T s) y).1 hy
  rw [← hNM] at hy'
  have hle : orderAt (terminalResidualIdeal T' s') y ≤ ((terminalResidualOrder T' s' : ℕ) : ℕ∞) :=
    order_at_le_terminal_residual_order hG hT' s' y
  have hcast : ((terminalResidualOrder T s : ℕ) : ℕ∞) ≤ ((terminalResidualOrder T' s' : ℕ) : ℕ∞) := hy'.trans hle
  have hSuccLe6 : terminalResidualOrder T s ≤ terminalResidualOrder T' s' := by exact_mod_cast hcast
  exact absurd hSuccLe6 (not_le.mpr hlt)

private theorem enat_le_of_mul_le_mul_pos (m p : ℕ) (hp : 1 ≤ p) (a : ℕ∞)
    (h : ((m * p : ℕ) : ℕ∞) ≤ ((p : ℕ) : ℕ∞) * a) : ((m : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact le_top
  · obtain ⟨a₀, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have h' : m * p ≤ p * a₀ := by exact_mod_cast h
    have h'' : p * m ≤ p * a₀ := by
      rw [Nat.mul_comm p m]
      exact h'
    have hle : m ≤ a₀ := Nat.le_of_mul_le_mul_left h'' (by omega)
    exact_mod_cast hle

theorem mixed_locus_empty_of_order_drop (hG : ResolutionBlowupHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) (n : ℕ) (A : ResolutionAlgorithm.{u})
    (T T' : ResolutionProblem.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.Valid3) (hT' : T'.Valid3) (hdim : T.dim ≤ n) (hDimLe17 : T'.dim ≤ n)
    (hMult : T'.mult = T.mult) (hIdealEq : T'.ideal = T.ideal.comap g)
    (hBoundaryEquiv2 : ResolutionProblem.BoundaryEquiv T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : FlatBaseChangeCompat hinv A n T g T'.base T'.structureMap2)
    (s : MarkedBlowupSequenceData T.structureMap2 T.ideal T.mult T.boundary)
    (s' : MarkedBlowupSequenceData T'.structureMap2 T'.ideal T'.mult T'.boundary)
    (c : ReindexedPullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFinalIdealEq : s'.ideal s'.length = (s.ideal s.length).comap c.finalMap)
    (hFinalBoundaryEq : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.finalMap))
    (hlt : residualOrderOnMarkedLocus T' s' < residualOrderOnMarkedLocus T s) :
    orderLocus ((mixedPowerIdeal T s).comap c.finalMap) (T.mult * residualOrderOnMarkedLocus T s) = ∅ := by
  have hBasic5 := hG.monomialData
  have hTargetStandard := BoundaryIntersectionHypotheses.terminal_problem_is_standard2 hBasic5 T' hT' s'
  have hchar : CharZero T'.base := hTargetStandard.charZero
  have hsmooth : AlgebraicGeometry.Smooth (s'.proj s'.length ≫ T'.structureMap2) := hTargetStandard.smooth
  have hm1 : 1 ≤ T.mult := hT.one_le_mult
  have hp1 : 1 ≤ residualOrderOnMarkedLocus T s := by omega
  have hNM : terminalResidualIdeal T' s' = (terminalResidualIdeal T s).comap c.finalMap :=
    terminal_residual_ideal_comap hG hinv n A T T' g hT hT' hdim hDimLe17 hMult hIdealEq
      hBoundaryEquiv2 hbc s s' c hFinalIdealEq hFinalBoundaryEq
  have hComapEq : (mixedPowerIdeal T s).comap c.finalMap
      = terminalResidualIdeal T' s' ^ T.mult ⊔ s'.ideal s'.length ^ residualOrderOnMarkedLocus T s := by
    unfold mixedPowerIdeal
    rw [hNM, hFinalIdealEq]
    exact comap_sup_powers c.finalMap (terminalResidualIdeal T s) (s.ideal s.length) T.mult
      (residualOrderOnMarkedLocus T s)
  rw [hComapEq]
  refine Set.eq_empty_of_subset_empty ?_
  intro x hx
  exfalso
  have hx0 : ((T.mult * residualOrderOnMarkedLocus T s : ℕ) : ℕ∞)
      ≤ orderAt (terminalResidualIdeal T' s' ^ T.mult ⊔ s'.ideal s'.length ^ residualOrderOnMarkedLocus T s) x :=
    (mem_order_locus_iff _ _ _).1 hx
  have hsup : orderAt (terminalResidualIdeal T' s' ^ T.mult ⊔ s'.ideal s'.length ^ residualOrderOnMarkedLocus T s) x
      = min (orderAt (terminalResidualIdeal T' s' ^ T.mult) x)
        (orderAt (s'.ideal s'.length ^ residualOrderOnMarkedLocus T s) x) :=
    order_at_sup _ _ x
  have hOrderLe := le_trans hx0 (le_of_eq hsup)
  have hLeLeft : ((T.mult * residualOrderOnMarkedLocus T s : ℕ) : ℕ∞)
      ≤ orderAt (terminalResidualIdeal T' s' ^ T.mult) x := le_trans hOrderLe (min_le_left _ _)
  have hxI : ((T.mult * residualOrderOnMarkedLocus T s : ℕ) : ℕ∞)
      ≤ orderAt (s'.ideal s'.length ^ residualOrderOnMarkedLocus T s) x := le_trans hOrderLe (min_le_right _ _)
  have hOrderPowS : orderAt (s'.ideal s'.length ^ residualOrderOnMarkedLocus T s) x
      = ((residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) * orderAt (s'.ideal s'.length) x :=
    order_at_pow T'.base (s'.proj s'.length ≫ T'.structureMap2) (s'.ideal s'.length)
      (residualOrderOnMarkedLocus T s) x
  have hOrderPowMult : orderAt (terminalResidualIdeal T' s' ^ T.mult) x
      = ((T.mult : ℕ) : ℕ∞) * orderAt (terminalResidualIdeal T' s') x :=
    order_at_pow T'.base (s'.proj s'.length ≫ T'.structureMap2) (terminalResidualIdeal T' s') T.mult x
  have hA : ((T.mult : ℕ) : ℕ∞) ≤ orderAt (s'.ideal s'.length) x :=
    enat_le_of_mul_le_mul_pos T.mult (residualOrderOnMarkedLocus T s) hp1 (orderAt (s'.ideal s'.length) x)
      (le_trans hxI (le_of_eq hOrderPowS))
  have hMultCastRev : ((T'.mult : ℕ) : ℕ∞) = ((T.mult : ℕ) : ℕ∞) := by rw [hMult]
  have hmem : x ∈ orderLocus (s'.ideal s'.length) T'.mult :=
    (mem_order_locus_iff _ _ _).2 (hMultCastRev.trans_le hA)
  have hb := terminal_residual_order_le hG hT' s' x hmem
  have hMultOrderLe : ((T.mult * residualOrderOnMarkedLocus T s : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * orderAt (terminalResidualIdeal T' s') x :=
    le_trans hLeLeft (le_of_eq hOrderPowMult)
  have hOrderMultLe : ((residualOrderOnMarkedLocus T s * T.mult : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * orderAt (terminalResidualIdeal T' s') x := by
    rw [Nat.mul_comm (residualOrderOnMarkedLocus T s) T.mult]
    exact hMultOrderLe
  have hC : ((residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) ≤ orderAt (terminalResidualIdeal T' s') x :=
    enat_le_of_mul_le_mul_pos (residualOrderOnMarkedLocus T s) T.mult hm1 (orderAt (terminalResidualIdeal T' s') x) hOrderMultLe
  have hfin : ((residualOrderOnMarkedLocus T s : ℕ) : ℕ∞) ≤ ((residualOrderOnMarkedLocus T' s' : ℕ) : ℕ∞) := le_trans hC hb
  have hSuccLe6 : residualOrderOnMarkedLocus T s ≤ residualOrderOnMarkedLocus T' s' := by exact_mod_cast hfin
  omega

end SchemeGeometry

end
