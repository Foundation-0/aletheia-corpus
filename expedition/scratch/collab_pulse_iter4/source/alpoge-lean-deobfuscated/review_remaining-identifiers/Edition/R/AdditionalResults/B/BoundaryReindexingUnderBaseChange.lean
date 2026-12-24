/- Reading edition
Tracks surviving boundary entries under flat base change, compares exceptional boundary
tails up to unit ideals, and establishes smooth pullback formulas for coefficient ideals
and auxiliary problems.
-/

import Mathlib
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryResidualResolutionFlatBaseChange
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.R.ReindexedPullbackDataRoundTrip
import R.AdditionalResults.M.MarkedTransformsAlongReindexedPullbacks
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveCoordinateCoverPullback
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.R.ReindexedStrictTransformPullbacks
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.B.BlowupSequenceIsosAndBoundaryPrefixes
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.R.ResolutionDimensionAndBoundaryEquivalence
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryPullbackComparison

section Lists

variable {Y : Scheme.{u}}

theorem boundary_equiv_refl (L : List Y.IdealSheafData) : ResolutionProblem.BoundaryEquiv L L :=
  ResolutionProblem.BoundaryEquiv.refl2 L

theorem boundary_equiv_symm {L L' : List Y.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv L L') : ResolutionProblem.BoundaryEquiv L' L :=
  h.symm

theorem boundary_equiv_remove_unit_ideals (L : List Y.IdealSheafData) :
    ResolutionProblem.BoundaryEquiv (ResolutionProblem.removeUnitIdeals L) L := by
  rw [ResolutionProblem.boundary_equiv_iff]
  induction L with
  | nil => simp [ResolutionProblem.removeUnitIdeals]
  | cons D L ihList =>
    by_cases h : D = ⊤
    · simp [ResolutionProblem.removeUnitIdeals, h]
    · simp [ResolutionProblem.removeUnitIdeals, h]

theorem boundary_equiv_append {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h₁ : ResolutionProblem.BoundaryEquiv L₁ L₁')
    (h₂ : ResolutionProblem.BoundaryEquiv L₂ L₂') :
    ResolutionProblem.BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.append5 h₂

theorem boundary_equiv_cons {D : Y.IdealSheafData} {L L' : List Y.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv L L') :
    ResolutionProblem.BoundaryEquiv (D :: L) (D :: L') :=
  boundary_equiv_append (boundary_equiv_refl [D]) h

theorem boundary_equiv_append_cancel_left {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂'))
    (h₁ : ResolutionProblem.BoundaryEquiv L₁ L₁') :
    ResolutionProblem.BoundaryEquiv L₂ L₂' := by
  rw [ResolutionProblem.boundary_equiv_iff] at h h₁ ⊢
  rw [ResolutionProblem.remove_unit_ideals_append, ResolutionProblem.remove_unit_ideals_append, h₁] at h
  exact List.append_cancel_left h

theorem boundary_equiv_singleton_top_nil :
    ResolutionProblem.BoundaryEquiv [(⊤ : Y.IdealSheafData)] ([] : List Y.IdealSheafData) := by
  rw [ResolutionProblem.boundary_equiv_iff]
  simp [ResolutionProblem.removeUnitIdeals]

private theorem remove_unit_ideals_singleton_top {Z : Scheme.{u}} :
    ResolutionProblem.removeUnitIdeals [(⊤ : Z.IdealSheafData)] = [] := by
  simp [ResolutionProblem.removeUnitIdeals]

theorem boundary_equiv_append_top {L L' : List Y.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv L L') :
    ResolutionProblem.BoundaryEquiv (L ++ [(⊤ : Y.IdealSheafData)]) L' := by
  rw [ResolutionProblem.boundary_equiv_iff] at h ⊢
  rw [ResolutionProblem.remove_unit_ideals_append, h, remove_unit_ideals_singleton_top, List.append_nil]

end Lists

@[reducible] noncomputable def reducedPullbackProblem (S : ResolutionProblem.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) : ResolutionProblem.{u} :=
  @ResolutionProblem.mk S.base S.instField X' (q ≫ S.structureMap2) (S.ideal.comap q) S.mult
    (ResolutionProblem.removeUnitIdeals (S.boundary.map fun D => D.comap q))

section Splitting

theorem final_boundary_eq_map_append (R : ResolutionProblem.{u})
    (t : MarkedBlowupSequenceData R.structureMap2 R.ideal R.mult R.boundary) :
    t.boundary t.length =
      R.boundary.map (t.strictTransformAt t.length) ++
        t.boundaryList2 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [← MarkedBlowupSequenceData.boundary_transform_eq_marked_boundary t t.length le_rfl, ← BlowupSequenceData.boundary_transform_append,
    List.append_nil]

theorem boundary_length_le_final_length (R : ResolutionProblem.{u})
    (t : MarkedBlowupSequenceData R.structureMap2 R.ideal R.mult R.boundary) :
    R.boundary.length ≤ (t.boundary t.length).length := by
  have h : t.boundaryList2 R.boundary t.length = t.boundary t.length :=
    MarkedBlowupSequenceData.boundary_transform_eq_marked_boundary t t.length le_rfl
  have h3 : (t.boundary t.length).length = R.boundary.length + t.length := by
    rw [← h]
    exact BlowupSequenceData.boundaryList_length _ _ _
  omega

theorem final_boundary_get_original (R : ResolutionProblem.{u})
    (t : MarkedBlowupSequenceData R.structureMap2 R.ideal R.mult R.boundary)
    (i : ℕ) (hi : i < R.boundary.length) :
    (t.boundary t.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_final_length R t)) =
      t.strictTransformAt t.length (R.boundary[i]'hi) := by
  have hStepEq13 : i < (R.boundary.map (t.strictTransformAt t.length)).length := by
    simpa using hi
  have h := final_boundary_eq_map_append R t
  rw [List.getElem_of_eq h, List.getElem_append_left hStepEq13, List.getElem_map]

theorem final_boundary_drop_original (R : ResolutionProblem.{u})
    (t : MarkedBlowupSequenceData R.structureMap2 R.ideal R.mult R.boundary) :
    (t.boundary t.length).drop R.boundary.length =
      t.boundaryList2 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [final_boundary_eq_map_append R t]
  exact List.drop_left' (by simp)

theorem final_boundary_take_original (R : ResolutionProblem.{u})
    (t : MarkedBlowupSequenceData R.structureMap2 R.ideal R.mult R.boundary) :
    (t.boundary t.length).take R.boundary.length =
      R.boundary.map (t.strictTransformAt t.length) := by
  rw [final_boundary_eq_map_append R t]
  simp

end Splitting

section Count

noncomputable def survivingPrefixLength (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (n : ℕ) : ℕ :=
  (ResolutionProblem.removeUnitIdeals ((S.boundary.take n).map fun D => D.comap q)).length

@[simp] theorem surviving_prefix_length_zero (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    survivingPrefixLength S q 0 = 0 := by
  simp [survivingPrefixLength, ResolutionProblem.removeUnitIdeals]

theorem surviving_prefix_succ_of_top (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hVanish8 : (S.boundary[i]'hi).comap q = ⊤) :
    survivingPrefixLength S q (i + 1) = survivingPrefixLength S q i := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have hTakeSucc : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold survivingPrefixLength
  rw [hTakeSucc]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [ResolutionProblem.remove_unit_ideals_append, hVanish8, remove_unit_ideals_singleton_top, List.append_nil]

private theorem remove_unit_ideals_singleton_ne_top {Z : Scheme.{u}} (D : Z.IdealSheafData)
    (h : D ≠ ⊤) : ResolutionProblem.removeUnitIdeals [D] = [D] := by
  simp [ResolutionProblem.removeUnitIdeals, h]

theorem surviving_prefix_succ_of_ne_top (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hjValid : (S.boundary[i]'hi).comap q ≠ ⊤) :
    survivingPrefixLength S q (i + 1) = survivingPrefixLength S q i + 1 := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have hTakeSucc : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold survivingPrefixLength
  rw [hTakeSucc]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [ResolutionProblem.remove_unit_ideals_append, remove_unit_ideals_singleton_ne_top _ hjValid,
    List.length_append]
  simp

theorem surviving_prefix_length_full (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    survivingPrefixLength S q S.boundary.length = (reducedPullbackProblem S q).boundary.length := by
  have h : S.boundary.take S.boundary.length = S.boundary := by simp
  show (ResolutionProblem.removeUnitIdeals ((S.boundary.take S.boundary.length).map
      fun D => D.comap q)).length = (reducedPullbackProblem S q).boundary.length
  rw [h]

theorem surviving_prefix_lt_of_ne_top (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hjValid : (S.boundary[i]'hi).comap q ≠ ⊤) :
    survivingPrefixLength S q i < (reducedPullbackProblem S q).boundary.length := by
  have hsucc := surviving_prefix_succ_of_ne_top S q i hi hjValid
  have hStepEq13 : (S.boundary.map fun D => D.comap q) =
      ((S.boundary.take (i + 1)).map fun D => D.comap q) ++
        ((S.boundary.drop (i + 1)).map fun D => D.comap q) := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (reducedPullbackProblem S q).boundary.length =
      (ResolutionProblem.removeUnitIdeals ((S.boundary.take (i + 1)).map fun D => D.comap q)).length +
        (ResolutionProblem.removeUnitIdeals
          ((S.boundary.drop (i + 1)).map fun D => D.comap q)).length := by
    show (ResolutionProblem.removeUnitIdeals (S.boundary.map fun D => D.comap q)).length = _
    rw [hStepEq13, ResolutionProblem.remove_unit_ideals_append, List.length_append]
  have hLengthSucc : survivingPrefixLength S q (i + 1) =
      (ResolutionProblem.removeUnitIdeals ((S.boundary.take (i + 1)).map fun D => D.comap q)).length := rfl
  omega

private theorem get_eq_of_list_eq.{v} {α : Type v} (l l' : List α) (n n' : ℕ)
    (hl : l = l') (hn : n = n') (h : n < l.length) (h' : n' < l'.length) :
    l[n]'h = l'[n']'h' := by
  subst hl
  subst hn
  rfl

private theorem get_append_length.{v} {α : Type v} :
    ∀ (A : List α) (x : α) (B : List α) (h : A.length < (A ++ x :: B).length),
      (A ++ x :: B)[A.length]'h = x := by
  intro A
  induction A with
  | nil => intro x B h; rfl
  | cons a t ih =>
      intro x B h
      have hb : t.length < (t ++ x :: B).length := by
        rw [List.length_append, List.length_cons]
        omega
      exact ih x B hb

private theorem remove_unit_ideals_cons_ne_top {Z : Scheme.{u}} (D : Z.IdealSheafData) (hD : D ≠ ⊤)
    (L : List Z.IdealSheafData) :
    ResolutionProblem.removeUnitIdeals (D :: L) = D :: ResolutionProblem.removeUnitIdeals L := by
  have h : ResolutionProblem.removeUnitIdeals ([D] ++ L)
      = ResolutionProblem.removeUnitIdeals [D] ++ ResolutionProblem.removeUnitIdeals L := by
    rw [ResolutionProblem.remove_unit_ideals_append]
  rw [remove_unit_ideals_singleton_ne_top D hD] at h
  simpa using h

theorem reduced_pullback_boundary_get (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (hjValid : (S.boundary[i]'hi).comap q ≠ ⊤) :
    (reducedPullbackProblem S q).boundary[survivingPrefixLength S q i]'(surviving_prefix_lt_of_ne_top S q i hi hjValid) =
      (S.boundary[i]'hi).comap q := by
  have hDropEq : S.boundary.drop i = (S.boundary[i]'hi) :: S.boundary.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : S.boundary
      = S.boundary.take i ++ ((S.boundary[i]'hi) :: S.boundary.drop (i + 1)) := by
    rw [← hDropEq, List.take_append_drop]
  have hMapSplit : S.boundary.map (fun D => D.comap q)
      = (S.boundary.take i).map (fun D => D.comap q)
        ++ ((S.boundary[i]'hi).comap q :: (S.boundary.drop (i + 1)).map (fun D => D.comap q)) := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  have hBoundaryComap : ResolutionProblem.removeUnitIdeals (S.boundary.map (fun D => D.comap q))
      = ResolutionProblem.removeUnitIdeals ((S.boundary.take i).map (fun D => D.comap q))
        ++ ((S.boundary[i]'hi).comap q ::
            ResolutionProblem.removeUnitIdeals ((S.boundary.drop (i + 1)).map (fun D => D.comap q))) := by
    rw [hMapSplit, ResolutionProblem.remove_unit_ideals_append, remove_unit_ideals_cons_ne_top _ hjValid]
  have hlt : (ResolutionProblem.removeUnitIdeals ((S.boundary.take i).map (fun D => D.comap q))).length
      < (ResolutionProblem.removeUnitIdeals (S.boundary.map (fun D => D.comap q))).length := by
    rw [hBoundaryComap, List.length_append, List.length_cons]
    omega
  have hbound :
      (ResolutionProblem.removeUnitIdeals ((S.boundary.take i).map (fun D => D.comap q))).length
      < (ResolutionProblem.removeUnitIdeals ((S.boundary.take i).map (fun D => D.comap q))
          ++ ((S.boundary[i]'hi).comap q ::
            ResolutionProblem.removeUnitIdeals
              ((S.boundary.drop (i + 1)).map (fun D => D.comap q)))).length := by
    rw [List.length_append, List.length_cons]
    omega
  have hBoundaryEq : (reducedPullbackProblem S q).boundary
      = ResolutionProblem.removeUnitIdeals (S.boundary.map (fun D => D.comap q)) := rfl
  have hPrefixEq2 : survivingPrefixLength S q i
      = (ResolutionProblem.removeUnitIdeals ((S.boundary.take i).map (fun D => D.comap q))).length := rfl
  have main :
      (ResolutionProblem.removeUnitIdeals (S.boundary.map (fun D => D.comap q)))[
        (ResolutionProblem.removeUnitIdeals ((S.boundary.take i).map (fun D => D.comap q))).length]'hlt
        = (S.boundary[i]'hi).comap q :=
    (get_eq_of_list_eq _ _ _ _ hBoundaryComap rfl hlt hbound).trans
      (get_append_length _ _ _ hbound)
  exact (get_eq_of_list_eq _ _ _ _ hBoundaryEq hPrefixEq2 (surviving_prefix_lt_of_ne_top S q i hi hjValid) hlt).trans main

end Count

section Comparison

variable (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
  (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
  (s' : MarkedBlowupSequenceData (reducedPullbackProblem S q).structureMap2 (reducedPullbackProblem S q).ideal
      (reducedPullbackProblem S q).mult (reducedPullbackProblem S q).boundary)
  (D : ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)

theorem final_map_comp_proj :
    D.finalMap ≫ s.proj s.length = s'.proj s'.length ≫ q := by
  have h := D.is_pullback_final_map.w
  have e1 : s.toPrincipalization2.toBlowupSequence2.structureMap2 s.toPrincipalization2.toBlowupSequence2.length
      = s.proj s.length := marked_toPrincipalization_structureMap s _
  have e2 : s'.toPrincipalization2.toBlowupSequence2.structureMap2 s'.toPrincipalization2.toBlowupSequence2.length
      = s'.proj s'.length := marked_toPrincipalization_structureMap s' _
  rw [e1, e2] at h
  exact h

theorem final_map_comp_proj_structure_map :
    D.finalMap ≫ (s.proj s.length ≫ S.structureMap2) =
      s'.proj s'.length ≫ (q ≫ S.structureMap2) := by
  have h := final_map_comp_proj S q s s' D
  have h2 : (D.finalMap ≫ s.proj s.length) ≫ S.structureMap2
      = (s'.proj s'.length ≫ q) ≫ S.structureMap2 :=
    congrArg (fun f => CategoryStruct.comp f S.structureMap2) h
  exact (Category.assoc D.finalMap (s.proj s.length) S.structureMap2).symm.trans
    (h2.trans (Category.assoc (s'.proj s'.length) q S.structureMap2))

theorem final_ideal_and_boundary_pullback [AlgebraicGeometry.Smooth q] (hCoverHyp : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3) :
    s'.ideal s'.length = (s.ideal s.length).comap D.finalMap ∧
      ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
        ((s.boundary s.length).map fun A => A.comap D.finalMap) := by
  have hFlat : AlgebraicGeometry.Flat q := inferInstance
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s.toPrincipalization2 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV' s'.toPrincipalization2 j hj
  exact ReindexedPullbackData.terminal_ideal_and_boundary_pullback s s' D rfl
    (boundary_equiv_remove_unit_ideals (S.boundary.map fun A => A.comap q)) hN hN'

private theorem comap_of_comp_eq {A B C : Scheme.{u}} (e : A ⟶ B) (f : A ⟶ C)
    (g : B ⟶ C) (h : e ≫ g = f) (M : C.IdealSheafData) :
    M.comap f = (M.comap g).comap e := by
  subst h
  simp [Scheme.IdealSheafData.comap_comp]

theorem final_strict_transform_comap [AlgebraicGeometry.Flat q] (hCoverHyp : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3) (M : S.scheme.IdealSheafData) :
    (s.strictTransformAt s.length M).comap D.finalMap = s'.strictTransformAt s'.length (M.comap q) := by
  have hProjZero2 : s.toPrincipalization2.toBlowupSequence2.structureMap2 0 = s.isoZero.hom := by
    rw [marked_toPrincipalization_structureMap s 0, MarkedBlowupSequenceData.proj_eq_toBlowupSequenceData_proj,
      BlowupSequenceData.proj_zero3]
  have hProjPrimeZero : s'.toPrincipalization2.toBlowupSequence2.structureMap2 0 = s'.isoZero.hom := by
    rw [marked_toPrincipalization_structureMap s' 0, MarkedBlowupSequenceData.proj_eq_toBlowupSequenceData_proj,
      BlowupSequenceData.proj_zero3]
  have hsq := ReindexedPullbackData.map_to_stage_comp_proj D 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [hProjZero2, hProjPrimeZero] at hsq
  have hs : s.strictTransformAt 0 M = M.comap s.isoZero.hom := BlowupSequenceData.strict_transform_zero _ M
  have hs' : s'.strictTransformAt 0 (M.comap q) = (M.comap q).comap s'.isoZero.hom :=
    BlowupSequenceData.strict_transform_zero _ (M.comap q)
  have h1 : (M.comap q).comap s'.isoZero.hom = M.comap (s'.isoZero.hom ≫ q) :=
    (comap_of_comp_eq s'.isoZero.hom (s'.isoZero.hom ≫ q) q rfl M).symm
  have h2 : M.comap (s'.isoZero.hom ≫ q)
      = (M.comap s.isoZero.hom).comap (D.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    comap_of_comp_eq (D.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      (s'.isoZero.hom ≫ q) s.isoZero.hom hsq M
  have h3 : (M.comap s.isoZero.hom).comap (D.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      = (s.strictTransformAt 0 M).comap (D.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    congrArg (fun I : (s.obj 0).IdealSheafData =>
      I.comap (D.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _))) hs.symm
  have hIdealZero : s'.strictTransformAt 0 (M.comap q)
      = (s.strictTransformAt 0 M).comap (D.mapToStage 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    hs'.trans (h1.trans (h2.trans h3))
  refine (ReindexedPullbackData.marked_terminal_strict_transform_comap D (fun i => s.strictTransformAt i M)
    (fun j => s'.strictTransformAt j (M.comap q)) ?_ ?_ hIdealZero ?_ ?_).symm
  · intro i hi
    exact MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s.toPrincipalization2 i hi
  · intro j hj
    exact MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV' s'.toPrincipalization2 j hj
  · intro i _
    exact BlowupSequenceData.strict_transform_succ _ i M
  · intro j _
    exact BlowupSequenceData.strict_transform_succ _ j (M.comap q)

theorem final_boundary_comap_of_top [AlgebraicGeometry.Flat q] (hCoverCenter : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3)
    (i : ℕ) (hi : i < S.boundary.length) (hVanish8 : (S.boundary[i]'hi).comap q = ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_final_length S s))).comap D.finalMap =
      ⊤ := by
  have h1 : (s.boundary s.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_final_length S s))
      = s.strictTransformAt s.length (S.boundary[i]'hi) := final_boundary_get_original S s i hi
  have h2 := final_strict_transform_comap S q s s' D hCoverCenter hV hV' (S.boundary[i]'hi)
  rw [h1, h2, hVanish8, BlowupSequenceData.strict_transform_top]
  rfl

theorem final_boundary_comap_of_ne_top [AlgebraicGeometry.Flat q] (hCoverCenter : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3)
    (i : ℕ) (hi : i < S.boundary.length) (hjValid : (S.boundary[i]'hi).comap q ≠ ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (boundary_length_le_final_length S s))).comap D.finalMap =
      (s'.boundary s'.length)[survivingPrefixLength S q i]'(lt_of_lt_of_le
        (surviving_prefix_lt_of_ne_top S q i hi hjValid) (boundary_length_le_final_length (reducedPullbackProblem S q) s')) := by
  have h1 := final_boundary_get_original S s i hi
  have h2 := final_boundary_get_original (reducedPullbackProblem S q) s' (survivingPrefixLength S q i)
    (surviving_prefix_lt_of_ne_top S q i hi hjValid)
  have h3 := reduced_pullback_boundary_get S q i hi hjValid
  rw [h1, h2, h3]
  exact final_strict_transform_comap S q s s' D hCoverCenter hV hV' (S.boundary[i]'hi)

private theorem boundary_equiv_take_succ_of_top {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (hf : f (L[n]'hn) = ⊤) (M : List Z.IdealSheafData)
    (h : ResolutionProblem.BoundaryEquiv ((L.take n).map f) M) :
    ResolutionProblem.BoundaryEquiv ((L.take (n + 1)).map f) M := by
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_cons, List.map_nil, hf]
  exact boundary_equiv_append_top h

private theorem boundary_equiv_take_succ_of_eq {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (M : List Z.IdealSheafData) (m : ℕ) (hm : m < M.length)
    (hf : f (L[n]'hn) = M[m]'hm)
    (h : ResolutionProblem.BoundaryEquiv ((L.take n).map f) (M.take m)) :
    ResolutionProblem.BoundaryEquiv ((L.take (n + 1)).map f) (M.take (m + 1)) := by
  rw [List.take_succ_eq_append_getElem hn, List.take_succ_eq_append_getElem hm, List.map_append,
    List.map_cons, List.map_nil, hf]
  exact boundary_equiv_append h (boundary_equiv_refl _)

theorem final_boundary_prefix_equiv [AlgebraicGeometry.Flat q] (hCoverCenter : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3) :
    ∀ n : ℕ, n ≤ S.boundary.length →
      ResolutionProblem.BoundaryEquiv
        (((s.boundary s.length).take n).map fun A => A.comap D.finalMap)
        ((s'.boundary s'.length).take (survivingPrefixLength S q n)) := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [surviving_prefix_length_zero]
      simp only [List.take_zero, List.map_nil]
      exact boundary_equiv_refl _
  | succ n ih =>
      intro hn
      have hi : n < S.boundary.length := by omega
      have ihn := ih (le_of_lt hi)
      have hnlt : n < (s.boundary s.length).length :=
        lt_of_lt_of_le hi (boundary_length_le_final_length S s)
      by_cases hVanish8 : (S.boundary[n]'hi).comap q = ⊤
      · have hPrefixEq2 : survivingPrefixLength S q (n + 1) = survivingPrefixLength S q n :=
          surviving_prefix_succ_of_top S q n hi hVanish8
        have htop : ((s.boundary s.length)[n]'hnlt).comap D.finalMap = ⊤ :=
          final_boundary_comap_of_top S q s s' D hCoverCenter hV hV' n hi hVanish8
        rw [hPrefixEq2]
        exact boundary_equiv_take_succ_of_top (fun A => A.comap D.finalMap)
          (s.boundary s.length) n hnlt htop _ ihn
      · have hPrefixEq2 : survivingPrefixLength S q (n + 1) = survivingPrefixLength S q n + 1 :=
          surviving_prefix_succ_of_ne_top S q n hi hVanish8
        have hLengthLt : survivingPrefixLength S q n < (s'.boundary s'.length).length :=
          lt_of_lt_of_le (surviving_prefix_lt_of_ne_top S q n hi hVanish8)
            (boundary_length_le_final_length (reducedPullbackProblem S q) s')
        have hgp : ((s.boundary s.length)[n]'hnlt).comap D.finalMap
            = (s'.boundary s'.length)[survivingPrefixLength S q n]'hLengthLt :=
          final_boundary_comap_of_ne_top S q s s' D hCoverCenter hV hV' n hi hVanish8
        rw [hPrefixEq2]
        exact boundary_equiv_take_succ_of_eq (fun A => A.comap D.finalMap)
          (s.boundary s.length) n hnlt (s'.boundary s'.length) (survivingPrefixLength S q n) hLengthLt hgp ihn

private theorem boundary_equiv_congr {Z : Scheme.{u}}
    {L L' M M' : List Z.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv L M) (hL : L' = L) (hM : M' = M) :
    ResolutionProblem.BoundaryEquiv L' M' := by
  subst hL
  subst hM
  exact h

theorem final_exceptional_tail_equiv [AlgebraicGeometry.Flat q] (hCoverCenter : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3) :
    ResolutionProblem.BoundaryEquiv
      ((s'.boundary s'.length).drop (reducedPullbackProblem S q).boundary.length)
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.finalMap) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s.toPrincipalization2 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV' s'.toPrincipalization2 j hj
  have hBoundaryRel : ResolutionProblem.BoundaryEquiv (s'.boundary s'.length)
      ((s.boundary s.length).map fun A => A.comap D.finalMap) :=
    (ReindexedPullbackData.terminal_ideal_and_boundary_pullback s s' D rfl
      (boundary_equiv_remove_unit_ideals (S.boundary.map fun A => A.comap q)) hN hN').2
  have hTakeSucc := final_boundary_prefix_equiv S q s s' D hCoverCenter hV hV' S.boundary.length le_rfl
  rw [surviving_prefix_length_full] at hTakeSucc
  have hTakeAppend : (s'.boundary s'.length).take (reducedPullbackProblem S q).boundary.length ++
      (s'.boundary s'.length).drop (reducedPullbackProblem S q).boundary.length = s'.boundary s'.length :=
    List.take_append_drop _ _
  have hsplit : (((s.boundary s.length).take S.boundary.length).map fun A => A.comap D.finalMap) ++
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.finalMap) =
      (s.boundary s.length).map fun A => A.comap D.finalMap := by
    rw [← List.map_append, List.take_append_drop]
  refine boundary_equiv_append_cancel_left ?_ hTakeSucc.symm
  exact boundary_equiv_congr hBoundaryRel hTakeAppend hsplit

private theorem coefficient_ideal_smooth_comap (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (hMemSpan10 : AlgebraicGeometry.Smooth p) (hfp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hSmooth34 : AlgebraicGeometry.Smooth h)
    (hfc : AlgebraicGeometry.LocallyOfFiniteType (h ≫ p))
    (I : X.IdealSheafData) (m : ℕ) :
    SchemeGeometry.coefficientIdeal k (h ≫ p) (I.comap h) m = (SchemeGeometry.coefficientIdeal k p I m).comap h := by
  have := hMemSpan10
  have := hfp
  have := hSmooth34
  have := hfc
  exact SchemeGeometry.coefficientIdeal_comap_smooth k p h I m

private theorem coefficient_ideal_congr (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p p' : X ⟶ Spec (CommRingCat.of k))
    (hf : AlgebraicGeometry.LocallyOfFiniteType p)
    (hf' : AlgebraicGeometry.LocallyOfFiniteType p')
    (hp : p = p') (I I' : X.IdealSheafData) (hI : I = I') (m : ℕ) :
    SchemeGeometry.coefficientIdeal k p I m = SchemeGeometry.coefficientIdeal k p' I' m := by
  subst hI
  subst hp
  rfl

theorem final_coefficient_ideal_comap [AlgebraicGeometry.Smooth q] (hCoverCenter : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3)
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (reducedPullbackProblem S q).structureMap2))
    (hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2)) :
    (CoordinateCoverRecursion.terminalCoefficientIdeal S s hFiniteType).comap D.finalMap = CoordinateCoverRecursion.terminalCoefficientIdeal (reducedPullbackProblem S q) s' hLocallyFiniteType := by
  have hDSmooth : AlgebraicGeometry.Smooth D.finalMap := ReindexedPullbackData.smooth_final_map D
  have hcomp : D.finalMap ≫ (s.proj s.length ≫ S.structureMap2)
      = s'.proj s'.length ≫ (q ≫ S.structureMap2) := final_map_comp_proj_structure_map S q s s' D
  have hFiniteType2 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (q ≫ S.structureMap2)) := hLocallyFiniteType
  have hLocallyOfFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (D.finalMap ≫ (s.proj s.length ≫ S.structureMap2)) := by
    rw [hcomp]
    exact hFiniteType2
  have hIdealEq : s'.ideal s'.length = (s.ideal s.length).comap D.finalMap :=
    (final_ideal_and_boundary_pullback S q s s' D hCoverCenter hV hV').1
  have e1 := CoordinateCoverRecursion.terminal_coefficient_ideal_eq S s hFiniteType
  have e2 := CoordinateCoverRecursion.terminal_coefficient_ideal_eq (reducedPullbackProblem S q) s' hLocallyFiniteType
  have h1 : (CoordinateCoverRecursion.terminalCoefficientIdeal S s hFiniteType).comap D.finalMap
      = (SchemeGeometry.coefficientIdeal S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length)
          S.mult).comap D.finalMap :=
    congrArg (fun J : (s.obj s.length).IdealSheafData => J.comap D.finalMap) e1
  have h2 := coefficient_ideal_smooth_comap S.base (s.proj s.length ≫ S.structureMap2) D.finalMap
    hSmooth31 hFiniteType hDSmooth hLocallyOfFiniteType (s.ideal s.length) S.mult
  have h3 := coefficient_ideal_congr S.base (D.finalMap ≫ (s.proj s.length ≫ S.structureMap2))
    (s'.proj s'.length ≫ (q ≫ S.structureMap2)) hLocallyOfFiniteType hFiniteType2 hcomp
    ((s.ideal s.length).comap D.finalMap) (s'.ideal s'.length) hIdealEq.symm S.mult
  have h4 : SchemeGeometry.coefficientIdeal S.base (s'.proj s'.length ≫ (q ≫ S.structureMap2))
      (s'.ideal s'.length) S.mult = CoordinateCoverRecursion.terminalCoefficientIdeal (reducedPullbackProblem S q) s' hLocallyFiniteType := e2.symm
  exact h1.trans (h2.symm.trans (h3.trans h4))

private theorem resolution_problem_mk_congr {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    ResolutionProblem.mk k X p I m E = ResolutionProblem.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

theorem auxiliary_problem_pullback_eq [AlgebraicGeometry.Smooth q] (hCoverCenter : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (reducedPullbackProblem S q).Valid3)
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (reducedPullbackProblem S q).structureMap2))
    (hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep hKeepLe : ℕ) :
    ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).pullbackAlong (s'.obj s'.length)
          (D.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
          D.finalMap).withBoundary
        (@List.append (s'.obj s'.length).IdealSheafData
          (extra.map fun A => A.comap D.finalMap)
          ((s'.boundary s'.length).drop hKeepLe)) =
      CoordinateCoverResolutionEquations.auxiliaryProblem (reducedPullbackProblem S q) s' hLocallyFiniteType
        (extra.map fun A => A.comap D.finalMap) hKeepLe := by
  refine resolution_problem_mk_congr (k := S.base) (inst := S.instField) (X := s'.obj s'.length)
    (p := D.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
    (p' := (CoordinateCoverResolutionEquations.auxiliaryProblem (reducedPullbackProblem S q) s' hLocallyFiniteType
      (extra.map fun A => A.comap D.finalMap) hKeepLe).structureMap2)
    (I := (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).ideal.comap D.finalMap)
    (I' := (CoordinateCoverResolutionEquations.auxiliaryProblem (reducedPullbackProblem S q) s' hLocallyFiniteType
      (extra.map fun A => A.comap D.finalMap) hKeepLe).ideal)
    (m := (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).mult)
    (m' := (CoordinateCoverResolutionEquations.auxiliaryProblem (reducedPullbackProblem S q) s' hLocallyFiniteType
      (extra.map fun A => A.comap D.finalMap) hKeepLe).mult)
    (E := @List.append (s'.obj s'.length).IdealSheafData
      (extra.map fun A => A.comap D.finalMap) ((s'.boundary s'.length).drop hKeepLe))
    (E' := (CoordinateCoverResolutionEquations.auxiliaryProblem (reducedPullbackProblem S q) s' hLocallyFiniteType
      (extra.map fun A => A.comap D.finalMap) hKeepLe).boundary)
    (hp := ?_) (hI := ?_) (hm := ?_) (hE := ?_)
  · simp only [CoordinateCoverRecursion.auxiliary_problem_structure_map2]
    exact final_map_comp_proj_structure_map S q s s' D
  · simp only [CoordinateCoverRecursion.auxiliary_problem_ideal]
    exact final_coefficient_ideal_comap S q s s' D hCoverCenter hV hV' hFiniteType hLocallyFiniteType hSmooth31
  · rfl
  · rfl

end Comparison

end BoundaryPullbackComparison

end SchemeGeometry

end
