/- Reading edition
Defines an invariant saying the maximal order locus avoids the first boundary components,
with nontrivial centers and normal crossings, and propagates it inductively through
appended recursive resolutions to build the auxiliary problem.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.A.AdaptedHypersurfacesAlongBlowups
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

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundarySeparation

def OrderLocusAvoidsBoundary (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  ∀ (i : ℕ), i < n → ∀ hi : i < (s.boundary s.length).length,
    orderLocus (s.ideal s.length) S.mult ∩
        ((((s.boundary s.length).get ⟨i, hi⟩).support : Set ↥(s.obj s.length))) = ∅

def SeparationInvariant (S : ResolutionProblem.{u}) (H : S.scheme.IdealSheafData)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  OrderLocusAvoidsBoundary S s n ∧ (∀ i < s.length, s.center i ≠ ⊤) ∧
    IsSimpleNormalCrossings (s.proj 0 ≫ S.structureMap2) [CoordinateCoverResolution.transformAt s H 0]

theorem SeparationInvariant.avoids_boundary {S : ResolutionProblem.{u}} {H : S.scheme.IdealSheafData}
    {s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary} {n : ℕ}
    (h : SeparationInvariant S H s n) : OrderLocusAvoidsBoundary S s n := h.1

theorem SeparationInvariant.center_ne_top {S : ResolutionProblem.{u}} {H : S.scheme.IdealSheafData}
    {s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary} {n : ℕ}
    (h : SeparationInvariant S H s n) : ∀ i < s.length, s.center i ≠ ⊤ := h.2.1

theorem SeparationInvariant.snc_transform {S : ResolutionProblem.{u}}
    {H : S.scheme.IdealSheafData}
    {s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary} {n : ℕ}
    (h : SeparationInvariant S H s n) :
    IsSimpleNormalCrossings (s.proj 0 ≫ S.structureMap2) [CoordinateCoverResolution.transformAt s H 0] := h.2.2

private theorem ne_top_of_support_nonempty {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : ((J.support : Set ↥X)).Nonempty) : J ≠ ⊤ := by
  intro hc
  obtain ⟨x, hx⟩ := h
  rw [hc] at hx
  have h1 : (1 : ℕ∞) ≤ orderAt (⊤ : X.IdealSheafData) x :=
    (one_le_order_at_iff_mem_support (⊤ : X.IdealSheafData) x).2 hx
  rw [order_at_top] at h1
  exact absurd h1 (by simp)

private theorem comap_iso_ne_top {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData)
    (hIndexJ : J ≠ ⊤) : J.comap e.hom ≠ ⊤ := by
  have hs : ((J.support : Set ↥Y)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact hIndexJ ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty J).2 hc)
  obtain ⟨y, hy⟩ := hs
  have h2 : e.hom (e.inv y) = y := by simp
  have h3 : e.hom.base (e.inv.base y) ∈ J.support := by
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy
  have h4 : e.inv.base y ∈ (J.comap e.hom).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.2 h3
  exact ne_top_of_support_nonempty ⟨e.inv.base y, h4⟩

private theorem comap_eq_to_hom_ne_top {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (hIndexJ : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_ne_top (eqToIso h) J hIndexJ

private theorem comap_iso_inv_ne_top {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : X.IdealSheafData) (hIndexJ : J ≠ ⊤) : J.comap e.inv ≠ ⊤ :=
  comap_iso_ne_top e.symm J hIndexJ

private theorem orderLocus_disjoint_congr {X : Scheme.{u}} {I I' D D' : X.IdealSheafData}
    {m : ℕ} (hI : I = I') (hD : D = D')
    (h : orderLocus I' m ∩ (D'.support : Set ↥X) = ∅) :
    orderLocus I m ∩ (D.support : Set ↥X) = ∅ := by
  subst hI
  subst hD
  exact h

private theorem orderLocus_disjoint_comap_iso {X Y : Scheme.{u}} (hinv : IsoTransportAxioms.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : orderLocus I m ∩ (D.support : Set ↥Y) = ∅) :
    orderLocus (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx2⟩
  rw [hinv.order_locus_comap_smooth e I m] at hx1
  have hxSupp : x ∈ (D.comap e.hom).support := hx2
  have hHomXMemSupp : e.hom.base x ∈ D.support :=
    AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.1 hxSupp
  have hmem : e.hom.base x ∈ orderLocus I m ∩ (D.support : Set ↥Y) := ⟨hx1, hHomXMemSupp⟩
  rw [h] at hmem
  exact hmem

private theorem orderLocus_disjoint_comap_eqToHom {X Y : Scheme.{u}} (hinv : IsoTransportAxioms.{u})
    (h : X = Y) (I D : Y.IdealSheafData) (m : ℕ)
    (hsep : orderLocus I m ∩ (D.support : Set ↥Y) = ∅) :
    orderLocus (I.comap (eqToHom h)) m ∩ ((D.comap (eqToHom h)).support : Set ↥X) = ∅ :=
  orderLocus_disjoint_comap_iso hinv (eqToIso h) I D m hsep

private theorem orderLocus_disjoint_of_comap_iso {X Y : Scheme.{u}} (hinv : IsoTransportAxioms.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : orderLocus (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅) :
    orderLocus I m ∩ (D.support : Set ↥Y) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy1, hy2⟩
  have h2 : e.hom (e.inv y) = y := by simp
  have hInvYMemOrder : e.inv.base y ∈ orderLocus (I.comap e.hom) m := by
    rw [hinv.order_locus_comap_smooth e I m]
    show e.hom.base (e.inv.base y) ∈ orderLocus I m
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy1
  have hInvYMemComap : e.inv.base y ∈ ((D.comap e.hom).support : Set ↥X) := by
    have hHomInvYMem : e.hom.base (e.inv.base y) ∈ D.support := by
      rw [show e.hom.base (e.inv.base y) = y from h2]
      exact hy2
    exact AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.2 hHomInvYMem
  have hmem : e.inv.base y ∈
      orderLocus (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) := ⟨hInvYMemOrder, hInvYMemComap⟩
  rw [h] at hmem
  exact hmem

private theorem getElem_congr_list {α : Type*} {L L' : List α} (h : L = L') (n : ℕ)
    (hn : n < L.length) (hn' : n < L'.length) : L[n]'hn = L'[n]'hn' := by
  subst h
  rfl

private theorem getElem_map_eq {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ) (hn : n < L.length) (hn' : n < (L.map f).length),
      (L.map f)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f).length := by
            simp only [List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih r h1 h2

private theorem getElem_map_append_left {α β : Type*} (f : α → β) :
    ∀ (L : List α) (R : List β) (n : ℕ) (hn : n < L.length)
      (hn' : n < (L.map f ++ R).length), (L.map f ++ R)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro R n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro R n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f ++ R).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih R r h1 h2

private theorem boundary_getElem_eq_transform {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i ≤ u.length) (n : ℕ) (hn : n < E.length)
    (hn' : n < (u.boundary i).length) :
    (u.boundary i)[n]'hn' = u.strictTransformAt i (E[n]'hn) := by
  have h1 : u.boundary i = E.map (u.strictTransformAt i) ++ u.boundaryList2 ([] : List X.IdealSheafData) i := by
    rw [← MarkedBlowupSequenceData.boundary_transform_eq_marked_boundary u i hi]
    exact BlowupSequenceData.boundary_list_eq_map_append_nil u.toBlowupSequenceData E i
  have h2 : n < (E.map (u.strictTransformAt i) ++ u.boundaryList2 ([] : List X.IdealSheafData) i).length := by
    rw [← h1]
    exact hn'
  rw [getElem_congr_list h1 n hn' h2]
  exact getElem_map_append_left (u.strictTransformAt i) E
    (u.boundaryList2 ([] : List X.IdealSheafData) i) n hn h2

private theorem append_orderLocus_succ_subset_preimage (hCoverCenter : CoverCenterHypotheses.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoTransportAxioms.{u}) (r : ℕ) (hr : r < (s.append4 t hinv).length) :
    orderLocus ((s.append4 t hinv).ideal (r + 1)) m ⊆
      ⇑((s.append4 t hinv).map r) ⁻¹' orderLocus ((s.append4 t hinv).ideal r) m := by
  have hlen := MarkedBlowupSequenceData.append_length s t hinv
  have hrLtLen : r < (s.appendedSequence t).length := by
    rw [MarkedBlowupSequenceData.appendedSequence_length]
    omega
  have hb : isBlowup ((s.append4 t hinv).map r) ((s.append4 t hinv).center r) :=
    (s.append4 t hinv).stepSpec r hr
  have heq : exceptionalIdeal ((s.append4 t hinv).map r) ((s.append4 t hinv).center r) ^ m *
      (s.append4 t hinv).ideal (r + 1)
        = ((s.append4 t hinv).ideal r).comap ((s.append4 t hinv).map r) :=
    MarkedBlowupSequenceData.append_ideal_step s t hinv r hrLtLen
  have hsupp : (((s.append4 t hinv).center r).support : Set ↥((s.append4 t hinv).obj r)) ⊆
      orderLocus ((s.append4 t hinv).ideal r) m :=
    MarkedBlowupSequenceData.append_center_subset_orderLocus s t hinv r hrLtLen
  exact hCoverCenter.blowupGeometry ((s.append4 t hinv).map r) ((s.append4 t hinv).center r) hb
    ((s.append4 t hinv).ideal r) ((s.append4 t hinv).ideal (r + 1)) m heq hsupp

private theorem separationInvariant_append_succ (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (S : ResolutionProblem.{u}) (H : S.scheme.IdealSheafData) (hH : IsSimpleNormalCrossings S.structureMap2 [H])
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
      (s.boundary s.length))
    (j : ℕ) (hj : j < S.boundary.length) (hbj : j < (s.boundary s.length).length)
    (hPrev6 : SeparationInvariant S H s j)
    (hN : ∀ i, i ≤ t.length → AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (K : ∀ r : ℕ, (t.obj r).IdealSheafData)
    (h0 : K 0 = ((s.boundary s.length)[j]'hbj).comap t.isoZero.hom)
    (hStep17 : ∀ r, r < t.length →
      K (r + 1) = strictTransformIdeal (t.map r) (t.center r) (K r) ∨
        K (r + 1) = (K r).comap (t.map r))
    (hEmptyLocus : ∀ r, r = t.length →
      orderLocus (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅)
    (hCenterNeTop : ∀ r, r < t.length → t.center r ≠ ⊤) :
    SeparationInvariant S H (s.append4 t hinv) (j + 1) := by
  have hsub : ∀ r, r ≤ t.length →
      ((t.strictTransformAt r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) ⊆
        ((K r).support : Set ↥(t.obj r)) := by
    intro r hr
    exact BlowupSequenceData.strict_support_subset_mixed_transform t.toBlowupSequenceData hN
      ((s.boundary s.length)[j]'hbj) K h0 hStep17 r hr
  have hDisjOrderAll : ∀ r, r ≤ t.length →
      orderLocus (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅ →
      orderLocus (t.ideal r) S.mult ∩
        ((t.strictTransformAt r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) = ∅ := by
    intro r hr hsep
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hmem : x ∈ orderLocus (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) :=
      ⟨hx1, hsub r hr hx2⟩
    rw [hsep] at hmem
    exact hmem
  have hLength : (s.append4 t hinv).length = s.length + t.length :=
    MarkedBlowupSequenceData.append_length s t hinv
  have hsle : s.length ≤ (s.append4 t hinv).length := by omega
  have hdesc : ∀ r, r < (s.append4 t hinv).length →
      orderLocus ((s.append4 t hinv).ideal (r + 1)) S.mult ⊆
        ⇑((s.append4 t hinv).map r) ⁻¹' orderLocus ((s.append4 t hinv).ideal r) S.mult :=
    fun r hr => append_orderLocus_succ_subset_preimage hCoverCenter s t hinv r hr
  have hPrefix : ∀ r, r ≤ (s.append4 t hinv).length →
      ((s.append4 t hinv).boundary r).length = S.boundary.length + r :=
    fun r hr => MarkedBlowupSequenceData.boundary_length (s.append4 t hinv) r hr
  have hObjEq : (s.appendedSequence t).obj s.length = s.obj s.length :=
    MarkedBlowupSequenceData.appendedSequence_obj_of_le s t (le_refl s.length)
  have hAppendIdeal : (s.append4 t hinv).ideal s.length = (s.ideal s.length).comap (eqToHom hObjEq) := by
    rw [MarkedBlowupSequenceData.append_ideal s t hinv s.length,
      MarkedBlowupSequenceData.appendIdeal_of_le s t (le_refl s.length)]
  have hAppendBoundary : (s.append4 t hinv).boundary s.length
      = (s.boundary s.length).map (fun D => D.comap (eqToHom hObjEq)) := by
    rw [MarkedBlowupSequenceData.append_boundary s t hinv s.length,
      MarkedBlowupSequenceData.appendBoundary_of_le s t (le_refl s.length)]
  have hBoundaryPrefix : ∀ (i : ℕ) (hiS : i < (s.boundary s.length).length)
      (hiU : i < ((s.append4 t hinv).boundary s.length).length),
      orderLocus (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ →
        orderLocus ((s.append4 t hinv).ideal s.length) S.mult ∩
          ((((s.append4 t hinv).boundary s.length)[i]'hiU).support :
            Set ↥((s.append4 t hinv).obj s.length)) = ∅ := by
    intro i hiS hiU hsep
    have hiMap : i < ((s.boundary s.length).map
        (fun D => D.comap (eqToHom hObjEq))).length := by simpa using hiS
    have hBoundaryEqI : ((s.append4 t hinv).boundary s.length)[i]'hiU
        = ((s.boundary s.length)[i]'hiS).comap (eqToHom hObjEq) :=
      (getElem_congr_list hAppendBoundary i hiU hiMap).trans
        (getElem_map_eq
          (fun D : (s.obj s.length).IdealSheafData => D.comap (eqToHom hObjEq))
          (s.boundary s.length) i hiS hiMap)
    exact orderLocus_disjoint_congr hAppendIdeal hBoundaryEqI
      (orderLocus_disjoint_comap_eqToHom hinv hObjEq (s.ideal s.length)
        ((s.boundary s.length)[i]'hiS) S.mult hsep)
  have hmid : ∀ (hjLt11 : j < ((s.append4 t hinv).boundary (s.length + t.length)).length),
      orderLocus ((s.append4 t hinv).ideal (s.length + t.length)) S.mult ∩
        ((((s.append4 t hinv).boundary (s.length + t.length))[j]'hjLt11).support :
          Set ↥((s.append4 t hinv).obj (s.length + t.length))) = ∅ := by
    intro hjLt11
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hI0 : t.ideal 0 = (s.ideal s.length).comap t.isoZero.hom := t.boundary5
      have hInterEq : orderLocus (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[j]'hbj).support : Set ↥(s.obj s.length)) = ∅ := by
        refine orderLocus_disjoint_of_comap_iso hinv t.isoZero (s.ideal s.length)
          ((s.boundary s.length)[j]'hbj) S.mult ?_
        have h1 := hDisjOrderAll 0 (Nat.zero_le _) (hEmptyLocus 0 hz.symm)
        rw [BlowupSequenceData.strict_transform_zero] at h1
        exact orderLocus_disjoint_congr hI0.symm rfl h1
      have hjLt3 : j < ((s.append4 t hinv).boundary s.length).length := by
        have h := hPrefix s.length hsle
        omega
      exact (s.append4 t hinv).order_locus_separation_persists hdesc hj hsle
        (hBoundaryPrefix j hbj hjLt3 hInterEq) (s.length + t.length) (Nat.le_add_right _ _)
        (le_of_eq hLength.symm)
    · have hObjEqT : (s.appendedSequence t).obj (s.length + t.length) = t.obj t.length :=
        MarkedBlowupSequenceData.appendedSequence_obj_total s t hpos
      have hIdealEq8 : (s.append4 t hinv).ideal (s.length + t.length)
          = (t.ideal t.length).comap (eqToHom hObjEqT) :=
        MarkedBlowupSequenceData.append_ideal_at_end s t hinv hpos
      have hAppendEndBd : (s.append4 t hinv).boundary (s.length + t.length)
          = (t.boundary t.length).map (fun D => D.comap (eqToHom hObjEqT)) :=
        MarkedBlowupSequenceData.append_boundary_at_end s t hinv hpos
      have hjLtT : j < (t.boundary t.length).length := by
        have h := MarkedBlowupSequenceData.boundary_length t t.length (le_refl t.length)
        omega
      have hjMap : j < ((t.boundary t.length).map
          (fun D => D.comap (eqToHom hObjEqT))).length := by simpa using hjLtT
      have hBoundaryEqJ : ((s.append4 t hinv).boundary (s.length + t.length))[j]'hjLt11
          = ((t.boundary t.length)[j]'hjLtT).comap (eqToHom hObjEqT) :=
        (getElem_congr_list hAppendEndBd j hjLt11 hjMap).trans
          (getElem_map_eq
            (fun D : (t.obj t.length).IdealSheafData => D.comap (eqToHom hObjEqT))
            (t.boundary t.length) j hjLtT hjMap)
      have hBoundaryGetEq : (t.boundary t.length)[j]'hjLtT
          = t.strictTransformAt t.length ((s.boundary s.length)[j]'hbj) :=
        boundary_getElem_eq_transform t t.length (le_refl t.length) j hbj hjLtT
      refine orderLocus_disjoint_congr hIdealEq8 hBoundaryEqJ ?_
      refine orderLocus_disjoint_comap_eqToHom hinv hObjEqT (t.ideal t.length)
        ((t.boundary t.length)[j]'hjLtT) S.mult ?_
      exact orderLocus_disjoint_congr rfl hBoundaryGetEq
        (hDisjOrderAll t.length (le_refl t.length) (hEmptyLocus t.length rfl))
  have htop : ∀ (hjLt11 : j < ((s.append4 t hinv).boundary ((s.append4 t hinv).length)).length),
      orderLocus ((s.append4 t hinv).ideal ((s.append4 t hinv).length)) S.mult ∩
        ((((s.append4 t hinv).boundary ((s.append4 t hinv).length))[j]'hjLt11).support :
          Set ↥((s.append4 t hinv).obj ((s.append4 t hinv).length))) = ∅ := by
    intro hjLt11
    have hjLtTotal : j < ((s.append4 t hinv).boundary (s.length + t.length)).length := by
      have h := hPrefix (s.length + t.length) (le_of_eq hLength.symm)
      omega
    exact (s.append4 t hinv).order_locus_separation_persists hdesc hj (le_of_eq hLength.symm)
      (hmid hjLtTotal) ((s.append4 t hinv).length) (le_of_eq hLength.symm) (le_refl _)
  refine ⟨?_, ?_, snc_singleton_transform_at_zero S (s.append4 t hinv) H hH⟩
  · intro i hi hii
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i j with hij | hij
    · have hiLtBdLen : i < S.boundary.length := lt_trans hij hj
      have hiLt : i < ((s.append4 t hinv).boundary s.length).length := by
        have h := hPrefix s.length hsle
        omega
      have hiS : i < (s.boundary s.length).length := by
        have h := MarkedBlowupSequenceData.boundary_length s s.length (le_refl s.length)
        omega
      have hbase : orderLocus (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ := by
        have h := hPrev6.1 i hij hiS
        simp only [List.get_eq_getElem] at h
        exact h
      exact (s.append4 t hinv).order_locus_separation_persists hdesc hiLtBdLen hsle
        (hBoundaryPrefix i hiS hiLt hbase) ((s.append4 t hinv).length) hsle (le_refl _)
    · have hij2 : i = j := by omega
      subst hij2
      exact htop hii
  · intro r hr
    rw [MarkedBlowupSequenceData.append_toBlowupSequenceData]
    rcases lt_trichotomy r s.length with h | h | h
    · rw [MarkedBlowupSequenceData.appendedSequence_center_of_lt s t h]
      exact comap_eq_to_hom_ne_top _ _ (hPrev6.2.1 r h)
    · subst h
      rw [MarkedBlowupSequenceData.appendedSequence_center_at_length s t]
      have hpos : 0 < t.length := by omega
      exact comap_eq_to_hom_ne_top _ _
        (comap_iso_inv_ne_top t.isoZero (t.center 0) (hCenterNeTop 0 hpos))
    · rw [MarkedBlowupSequenceData.appendedSequence_center_of_gt s t h]
      have hlt : r - s.length < t.length := by omega
      exact comap_eq_to_hom_ne_top _ _ (hCenterNeTop (r - s.length) hlt)

theorem separationInvariant_recursive_step (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hDimMono2 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : IsSimpleNormalCrossings S.structureMap2 [H])
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (j : ℕ) (hj : j < S.boundary.length) (hPrev6 : SeparationInvariant S H s j) :
    SeparationInvariant S H
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T) S s [] 0 j) (j + 1) := by
  classical
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2) :=
    locally_of_finite_type_proj_comp hCoverCenter S hV s s.length (le_refl s.length)
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hbj : j < (s.boundary s.length).length := by
    have h := MarkedBlowupSequenceData.boundary_length s s.length (le_refl s.length)
    omega
  have hBoundarySnc : IsSimpleNormalCrossings (s.proj s.length ≫ S.structureMap2) (s.boundary s.length) := by
    have h := (hCoverCenter.stageGeometry S hV s.toPrincipalization2 s.length (le_refl s.length)).hChart8
    simp at h
    with_unfolding_all exact h
  have hDropBoundarySnc : IsSimpleNormalCrossings (s.proj s.length ≫ S.structureMap2)
      (([] : List ((s.obj s.length)).IdealSheafData) ++ (s.boundary s.length).drop 0) := by
    simpa using hBoundarySnc
  have hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).Valid3 :=
    auxiliary_problem_standard hCoverCenter S hV s hft [] 0 hDropBoundarySnc
  have hAuxDimLe : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim ≤ T.dim := by
    have h1 := hCoverCenter.sequenceGeometry S hV s.toPrincipalization2 s.length (le_refl s.length)
    have h2 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim ≤ S.dim := by
      with_unfolding_all exact h1
    exact le_trans h2 hDimMono2
  have hPAuxDim : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim := hmono _ _ hAuxDimLe hBase73
  have hAuxOrderBound := CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hft [] 0 hVc
  have hAuxSpec := CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hm hO s hft [] 0 hVc
  have hAuxBoundaryEq : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary = s.boundary s.length := by
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_boundary]
    simp
  have hjLtAuxLen : j < (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary.length := by
    rw [hAuxBoundaryEq]
    exact hbj
  have hjLtDropLen : j < (([] : List ((s.obj s.length)).IdealSheafData)
      ++ (s.boundary s.length).drop 0).length := by simpa using hbj
  have hTakeZero : ∀ D ∈ (s.boundary s.length).take 0,
      orderLocus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
    intro D hD
    simp at hD
  obtain ⟨hMarkedAdmissible, hStepSpec, hcos⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A B j (hspec j)
    (CoordinateCoverStage.indexedRecursiveResolutions A T) (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hAuxDimLe hPAuxDim hVc
    hjLtDropLen hTakeZero
  obtain ⟨idealSeq, bv, _, hSeqZero, _, hSeqStep, hSeqIdeal, hSeqEnd, _⟩ :=
    (hspec j).shape (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0) hVc hPAuxDim hAuxOrderBound hAuxSpec hjLtAuxLen
  have hAuxBoundaryGet : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary.get ⟨j, hjLtAuxLen⟩)
      = (s.boundary s.length)[j]'hbj := by
    simp only [List.get_eq_getElem]
    exact getElem_congr_list hAuxBoundaryEq j hjLtAuxLen hbj
  rw [hStepSpec]
  refine separationInvariant_append_succ hCoverCenter hinv S H hH s _ j hj hbj hPrev6 ?_ idealSeq ?_ ?_ ?_ ?_
  · intro i hi
    exact auxiliary_stage_locally_noetherian hCoverCenter S hV s hft [] 0 hVc
      (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)) i hi
  · rw [hSeqZero, hAuxBoundaryGet]
    with_unfolding_all rfl
  · intro r hr
    by_cases hb : bv = true ∧ r = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (hSeqStep hb1).2.2
    · exact Or.inl (hSeqIdeal r hr hb)
  · intro r hrEqLen
    have hrr' : r = (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length := hrEqLen
    subst hrr'
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hc := hcos ((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length) (le_refl _)
    have hxMemOrder : x ∈ orderLocus
        ((BlowupSequenceData.ofBlowupSequence (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).toBlowupSequence2).controlledIdeal
          (s.ideal s.length) S.mult ((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length))
        S.mult := hx1
    rw [hc] at hxMemOrder
    have hmem : x ∈ orderLocus
        (MarkedBlowupSequence.finalIdeal (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)))
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).mult ∩
        (((idealSeq ((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length)).support) :
          Set ↥((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).obj2
            ((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length))) := ⟨hxMemOrder, hx2⟩
    rw [hSeqEnd] at hmem
    exact hmem
  · intro r hr htop
    exact ((hspec j).center_nonempty (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0) hVc hPAuxDim hAuxOrderBound hAuxSpec
      hjLtAuxLen r hr).ne_empty
      ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).1 htop)

abbrev partialBoundaryResolution (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) (j : ℕ) :
    MarkedBlowupSequenceData (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).mult
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).boundary :=
  CoordinateCoverResolution.iterateBoundaryResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness) j

abbrev fullBoundaryResolution (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) :
    MarkedBlowupSequenceData (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).ideal (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).mult
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).boundary :=
  partialBoundaryResolution T hWitness hinv A (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).boundary.length

abbrev auxiliaryAfterBoundary (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hinv : IsoTransportAxioms.{u})
    (A : ℕ → ResolutionAlgorithm.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((fullBoundaryResolution T hWitness hinv A).proj (fullBoundaryResolution T hWitness hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).structureMap2)) : ResolutionProblem.{u} :=
  CoordinateCoverResolutionEquations.auxiliaryProblem (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness) (fullBoundaryResolution T hWitness hinv A) hft
    [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T hWitness hinv A) (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T hWitness)]
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T hWitness).boundary.length

theorem separationInvariant_iterate (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T)
    (j : ℕ) (hj : j ≤ (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length) :
    SeparationInvariant (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) (partialBoundaryResolution T h.valid hinv A j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      have h0 : partialBoundaryResolution T h.valid hinv A 0
          = trivialMarkedData (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2
              (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).ideal
              (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult
              (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary :=
        CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · rw [h0]
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · exact snc_singleton_transform_at_zero (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
          (partialBoundaryResolution T h.valid hinv A 0) (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
          (coefficient_cover_coordinate_snc hCoverCenter P T h)
  | succ n ih =>
      intro hj
      have hn : n < (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length := hj
      have hPrev6 := ih (Nat.le_of_succ_le hj)
      have hsucc : partialBoundaryResolution T h.valid hinv A (n + 1)
          = CoordinateCoverResolution.appendRecursiveResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
              (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) (partialBoundaryResolution T h.valid hinv A n) [] 0 n :=
        CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) n
      rw [hsucc]
      exact separationInvariant_recursive_step hCoverCenter hinv P hmono A B hspec T h.dimProp
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) (coefficient_cover_problem_standard hCoverCenter P T h)
        (coefficient_cover_order_bound2 hCoverCenter P T h) (hCoverCenter.coefficient_cover_dim_le T h.valid)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) (coefficient_cover_coordinate_snc hCoverCenter P T h)
        (partialBoundaryResolution T h.valid hinv A n) n hn hPrev6

private theorem forall_mem_take_of_forall_get {α : Type*} (Q : α → Prop) :
    ∀ (L : List α) (n : ℕ),
      (∀ i : ℕ, i < n → ∀ hi : i < L.length, Q (L.get ⟨i, hi⟩)) → ∀ a ∈ L.take n, Q a := by
  intro L
  induction L with
  | nil =>
      intro n _ a ha
      simp at ha
  | cons b L ih =>
      intro n hQ a ha
      cases n with
      | zero => simp at ha
      | succ m =>
          have ha' : a ∈ b :: L.take m := ha
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hQ 0 (Nat.succ_pos m) (by simp)
          · exact ih m
              (fun i hiLt2 hi => hQ (i + 1) (Nat.succ_lt_succ hiLt2) (Nat.succ_lt_succ hi)) a ha''

theorem auxiliary_problem_properties (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) :
    ∃ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2),
      ∃ _hV : (auxiliaryAfterBoundary T h.valid hinv A hft).Valid3,
        P (auxiliaryAfterBoundary T h.valid hinv A hft).dim ∧
        ∃ hMarkedAdmissible : (BlowupSequenceData.ofBlowupSequence
            (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).MarkedAdmissible
            ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
              (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
            ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
            (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult
            ((fullBoundaryResolution T h.valid hinv A).boundary
              (fullBoundaryResolution T h.valid hinv A).length),
          CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T) =
              (fullBoundaryResolution T h.valid hinv A).append4
                (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
                  (fullBoundaryResolution T h.valid hinv A)
                  hft
                  [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
                    (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
                  (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
                  (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hMarkedAdmissible) hinv ∧
            ∀ i ≤ (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2.length,
              orderLocus
                  ((BlowupSequenceData.ofBlowupSequence
                      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).controlledIdeal
                    ((fullBoundaryResolution T h.valid hinv A).ideal
                      (fullBoundaryResolution T h.valid hinv A).length)
                    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult i)
                  (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult =
                orderLocus ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).ideal i)
                  (coefficientWeight2 (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult) := by
  have hV : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).Valid3 := coefficient_cover_problem_standard hCoverCenter P T h
  have hO : ∀ x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).scheme,
      orderAt (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).ideal x ≤
        ((CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult : ℕ∞) :=
    coefficient_cover_order_bound2 hCoverCenter P T h
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2) :=
    locally_of_finite_type_proj_comp hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hV
      (fullBoundaryResolution T h.valid hinv A) (fullBoundaryResolution T h.valid hinv A).length (le_refl _)
  have hadm := coefficient_cover_coordinate_adapted hCoverCenter P T h
  have hFullResProp := snc_singleton_transform_at_zero (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
    (fullBoundaryResolution T h.valid hinv A) (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
    (coefficient_cover_coordinate_snc hCoverCenter P T h)
  have hFullResSpec := snc_transform_with_new_boundary hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
    hV hO (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) hadm (fullBoundaryResolution T h.valid hinv A) hFullResProp
    (fullBoundaryResolution T h.valid hinv A).length (le_refl _)
  have hFullResSnc : IsSimpleNormalCrossings
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      ([CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)] ++
        ((fullBoundaryResolution T h.valid hinv A).boundary
          (fullBoundaryResolution T h.valid hinv A).length).drop
            (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length) := by
    exact hFullResSpec
  have hVc : (auxiliaryAfterBoundary T h.valid hinv A hft).Valid3 :=
    auxiliary_problem_standard hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hV
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hFullResSnc
  have hdim : (auxiliaryAfterBoundary T h.valid hinv A hft).dim ≤ T.dim := by
    have h1 := hCoverCenter.sequenceGeometry (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hV
      (fullBoundaryResolution T h.valid hinv A).toPrincipalization2 (fullBoundaryResolution T h.valid hinv A).length
      (le_refl _)
    have h2 := hCoverCenter.coefficient_cover_dim_le T h.valid
    have h3 : (auxiliaryAfterBoundary T h.valid hinv A hft).dim ≤
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).dim := by
      with_unfolding_all exact h1
    exact le_trans h3 h2
  have hP : P (auxiliaryAfterBoundary T h.valid hinv A hft).dim := hmono _ _ hdim h.dimProp
  have hj : 0 < ([CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)] ++
      ((fullBoundaryResolution T h.valid hinv A).boundary
        (fullBoundaryResolution T h.valid hinv A).length).drop
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length).length := by
    rw [List.singleton_append, List.length_cons]
    omega
  have hPrev6 := separationInvariant_iterate hCoverCenter hinv P hmono A B hspec T h
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length (le_refl _)
  have htop : OrderLocusAvoidsBoundary (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) (fullBoundaryResolution T h.valid hinv A)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length := And.left hPrev6
  have hsep : ∀ D ∈ ((fullBoundaryResolution T h.valid hinv A).boundary
        (fullBoundaryResolution T h.valid hinv A).length).take
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length,
      orderLocus ((fullBoundaryResolution T h.valid hinv A).ideal
            (fullBoundaryResolution T h.valid hinv A).length)
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult ∩
        ((D.support : Set ↥((fullBoundaryResolution T h.valid hinv A).obj
          (fullBoundaryResolution T h.valid hinv A).length))) = ∅ :=
    forall_mem_take_of_forall_get _ _ _ htop
  obtain ⟨hMarkedAdmissible, heq, hcos⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A B 0 (hspec 0)
    (CoordinateCoverStage.indexedRecursiveResolutions A T) (fun _ _ _ => rfl)
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hV hV.one_le_mult hO
    (fullBoundaryResolution T h.valid hinv A)
    [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hft hdim hP hVc hj hsep
  have hcover : CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T) =
      CoordinateCoverResolution.appendRecursiveResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) (fullBoundaryResolution T h.valid hinv A)
        [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length 0 :=
    CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
  refine ⟨hft, hVc, hP, hMarkedAdmissible, ?_, hcos⟩
  rw [hcover]
  exact heq

end BoundarySeparation

end SchemeGeometry

end
