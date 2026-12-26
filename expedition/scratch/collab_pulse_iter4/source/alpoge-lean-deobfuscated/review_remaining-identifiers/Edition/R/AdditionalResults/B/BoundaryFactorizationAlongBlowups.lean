/- Reading edition
Defines monomial and controlled transforms of ideal sheaves along a marked blowup sequence
and combines order, support and local monomiality estimates to show boundary
factorizations, admissibility and centre conditions persist after each blowup.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundedOrderSupremaAndMixedPowers
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.C.CoordinateIdealsAndBoundarySmoothness
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.S.SmoothSchemeComponentsDisjoint
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

section HeightEstimates11

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def MarkedBlowupSequence.monomialTransform (s : MarkedBlowupSequence p N μ E) (M : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.obj2 i).IdealSheafData
  | 0 => M.comap s.isoZero.hom
  | i + 1 =>
      (MarkedBlowupSequence.monomialTransform s M m i).comap (s.stepMap2 i) * s.exceptionalIdeal2 i ^ (μ - m)

@[simp]
theorem MarkedBlowupSequence.monomialTransform_zero (s : MarkedBlowupSequence p N μ E) (M : X.IdealSheafData)
    (m : ℕ) : MarkedBlowupSequence.monomialTransform s M m 0 = M.comap s.isoZero.hom :=
  rfl

@[simp]
theorem MarkedBlowupSequence.monomialTransform_succ (s : MarkedBlowupSequence p N μ E) (M : X.IdealSheafData)
    (m i : ℕ) :
    MarkedBlowupSequence.monomialTransform s M m (i + 1) =
      (MarkedBlowupSequence.monomialTransform s M m i).comap (s.stepMap2 i) * s.exceptionalIdeal2 i ^ (μ - m) :=
  rfl

def MarkedBlowupSequence.controlledTransform (s : MarkedBlowupSequence p N μ E) (I : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.obj2 i).IdealSheafData
  | 0 => I.comap s.isoZero.hom
  | i + 1 =>
      divideByIdealPower ((MarkedBlowupSequence.controlledTransform s I m i).comap (s.stepMap2 i)) (s.exceptionalIdeal2 i) m

@[simp]
theorem MarkedBlowupSequence.controlledTransform_zero (s : MarkedBlowupSequence p N μ E) (I : X.IdealSheafData)
    (m : ℕ) : MarkedBlowupSequence.controlledTransform s I m 0 = I.comap s.isoZero.hom :=
  rfl

@[simp]
theorem MarkedBlowupSequence.controlledTransform_succ (s : MarkedBlowupSequence p N μ E) (I : X.IdealSheafData)
    (m i : ℕ) :
    MarkedBlowupSequence.controlledTransform s I m (i + 1) =
      divideByIdealPower ((MarkedBlowupSequence.controlledTransform s I m i).comap (s.stepMap2 i)) (s.exceptionalIdeal2 i) m :=
  rfl

end HeightEstimates11

section Transport

variable {A B : Scheme.{u}}

private theorem comap_support_eq_preimage {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl

private theorem comap_one2 {A' B' : Scheme.{u}} (f : A' ⟶ B') :
    (1 : B'.IdealSheafData).comap f = 1 := by
  simp

private theorem support_mul_subset_union {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl

private theorem support_pow_subset {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : stalkIdeal (P ^ 0) x = ⊤ := by
      rw [stalk_ideal_pow, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((mem_support_iff_stalk_ne_top (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn

private theorem support_right_subset_support_mul {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

private theorem isIrreducibleComponentOf_of_maximal {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    IsIrreducibleComponentOf C S := by
  unfold IsIrreducibleComponentOf
  exact ⟨h1, h2, fun C' hC' hCoefLe hMoveSpec => Set.Subset.antisymm (h3 C' hC' hMoveSpec hCoefLe) hCoefLe⟩

private theorem isIrreducibleComponentOf_elim {Y : Scheme.{u}} {C S : Set ↥Y} (h : IsIrreducibleComponentOf C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold IsIrreducibleComponentOf at h
  exact ⟨h.1, h.2.1, fun C' hC' hMoveSpec hCoefLe => (h.2.2 C' hC' hCoefLe hMoveSpec).subset⟩

private theorem comap_opens_restrict {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem closure_comap_restrict_mem {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, hD0Mem2, rfl⟩ := hD
      rw [comap_opens_restrict]
      exact Submonoid.subset_closure ⟨D₀, hD0Mem2, rfl⟩
  | one =>
      rw [comap_one2]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul]
      exact mul_mem iha ihb

private theorem isLocallyMonomial_of_mem {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : isLocallyMonomial E D := by
  rw [boundary_monomial_iff_local_closure]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩

private theorem isLocallyMonomial_mul {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : isLocallyMonomial E P) (hQ : isLocallyMonomial E Q) :
    isLocallyMonomial E (P * Q) := by
  rw [boundary_monomial_iff_local_closure] at hP hQ ⊢
  intro x
  obtain ⟨placeLeft, hx1, h1⟩ := hP x
  obtain ⟨placeRight, hx2, h2⟩ := hQ x
  refine ⟨placeLeft ⊓ placeRight, ⟨hx1, hx2⟩, ?_⟩
  have hLeft := closure_comap_restrict_mem (E := E) (inf_le_left : placeLeft ⊓ placeRight ≤ placeLeft) _ h1
  have hRight := closure_comap_restrict_mem (E := E) (inf_le_right : placeLeft ⊓ placeRight ≤ placeRight) _ h2
  rw [comap_opens_restrict] at hLeft hRight
  rw [Scheme.IdealSheafData.comap_mul]
  exact mul_mem hLeft hRight

private theorem isLocallyMonomial_pow {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : isLocallyMonomial E P) (n : ℕ) : isLocallyMonomial E (P ^ n) := by
  rw [boundary_monomial_iff_local_closure] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.comap_pow]
  exact pow_mem h n

private theorem exists_common_monomial_nbhd {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, isLocallyMonomial L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons D_one_pos L ih =>
      intro hEnabled x
      obtain ⟨nbhdOne, hVOneMem, hV1⟩ := ih (fun D hD => hEnabled D (by simp [hD])) x
      obtain ⟨nbhdTwo, hVTwoMem, hV2⟩ :=
        (boundary_monomial_iff_local_closure L2 D_one_pos).1 (hEnabled D_one_pos (by simp)) x
      refine ⟨nbhdOne ⊓ nbhdTwo, ⟨hVOneMem, hVTwoMem⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := closure_comap_restrict_mem (E := L2) (inf_le_right : nbhdOne ⊓ nbhdTwo ≤ nbhdTwo) _ hV2
        rwa [comap_opens_restrict] at hk
      · have hk := closure_comap_restrict_mem (E := L2) (inf_le_left : nbhdOne ⊓ nbhdTwo ≤ nbhdOne) _ (hV1 D hD')
        rwa [comap_opens_restrict] at hk

private theorem isLocallyMonomial_trans {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, isLocallyMonomial L2 D) {P : Y.IdealSheafData} (hP : isLocallyMonomial L1 P) :
    isLocallyMonomial L2 P := by
  rw [boundary_monomial_iff_local_closure] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨nbhdZero, hVZeroMem, hV0⟩ := exists_common_monomial_nbhd L2 L1 h x
  refine ⟨U ⊓ nbhdZero, ⟨hxU, hVZeroMem⟩, ?_⟩
  have h1 := closure_comap_restrict_mem (E := L1) (inf_le_left : U ⊓ nbhdZero ≤ U) _ hU
  rw [comap_opens_restrict] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := closure_comap_restrict_mem (E := L2) (inf_le_right : U ⊓ nbhdZero ≤ nbhdZero) _ (hV0 D hD)
  rwa [comap_opens_restrict] at h2

private theorem support_subset_of_local_factorization {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have hA0 : orderAt A' x = 0 := (order_at_eq_zero_iff A' x).2 hA
  have hB0 : orderAt B' x = 0 := (order_at_eq_zero_iff B' x).2 hB
  have hA0Restrict : orderAt (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [order_at_comap_open_immersion U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact hA0
  have hB0Restrict : orderAt (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [order_at_comap_open_immersion U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (order_at_eq_zero_iff (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 hA0Restrict
  have hnB := (order_at_eq_zero_iff (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 hB0Restrict
  have hD0Restrict : orderAt (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (order_at_eq_zero_iff (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases support_mul_subset_union (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (support_pow_subset (B'.comap U.ι) ε h2)
  rw [order_at_comap_open_immersion U.ι D' (⟨x, hxU⟩ : ↥U)] at hD0Restrict
  exact (order_at_eq_zero_iff D' x).1 hD0Restrict hx

private theorem isLocallyMonomial_of_local_factorization {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    isLocallyMonomial L D' := by
  rw [boundary_monomial_iff_local_closure]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun D_one_pos : Y.IdealSheafData => D_one_pos.comap U.ι) '' {D_one_pos | D_one_pos ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have hBMemClosure : B'.comap U.ι ∈
      Submonoid.closure ((fun D_one_pos : Y.IdealSheafData => D_one_pos.comap U.ι) '' {D_one_pos | D_one_pos ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem hBMemClosure ε)

theorem isLocallyMonomial.comap5 (f : A ⟶ B) {E : List B.IdealSheafData} {M : B.IdealSheafData}
    (h : isLocallyMonomial E M) :
    isLocallyMonomial (List.map (fun D : B.IdealSheafData => D.comap f) E) (M.comap f) := by
  rw [boundary_monomial_iff_local_closure] at h ⊢
  intro x
  obtain ⟨U, hxU, hmem⟩ := h (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f le_rfl
  have key : ∀ J : B.IdealSheafData,
      (J.comap f).comap (f ⁻¹ᵁ U).ι = (J.comap U.ι).comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have main : ∀ y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}),
      y.comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∈
        Submonoid.closure ((fun D : A.IdealSheafData => D.comap (f ⁻¹ᵁ U).ι) ''
          {D | D ∈ List.map (fun D : B.IdealSheafData => D.comap f) E}) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem D hD =>
        obtain ⟨D₀, hD0Mem2, rfl⟩ := hD
        rw [← key D₀]
        exact Submonoid.subset_closure ⟨D₀.comap f, List.mem_map.2 ⟨D₀, hD0Mem2, rfl⟩, rfl⟩
    | one =>
        rw [comap_one2]
        exact one_mem _
    | mul a b _ _ iha ihb =>
        rw [Scheme.IdealSheafData.comap_mul]
        exact mul_mem iha ihb
  rw [key M]
  exact main _ hmem

theorem BoundaryFactorization.comap_iso2 (e : A ≅ B) {E : List B.IdealSheafData}
    {I M N : B.IdealSheafData} (h : BoundaryFactorization E I M N) :
    BoundaryFactorization (List.map (fun D : B.IdealSheafData => D.comap e.hom) E) (I.comap e.hom)
      (M.comap e.hom) (N.comap e.hom) := by
  have hAB : ∀ x : ↥A, (e.inv).base ((e.hom).base x) = x := by
    intro x
    simp
  have hBA : ∀ y : ↥B, (e.hom).base ((e.inv).base y) = y := by
    intro y
    simp
  have hcont : Continuous (⇑e.hom.base) := (Scheme.homeoOfIso e).continuous
  have hcont' : Continuous (⇑e.inv.base) := (Scheme.homeoOfIso e).symm.continuous
  refine ⟨?_, ?_, h.monomial.comap5 e.hom, ?_⟩
  · rw [h.eq_mul, Scheme.IdealSheafData.comap_mul]
  · intro x hx
    rw [comap_support_eq_preimage] at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (h.supportSubset hx)
    refine Set.mem_iUnion₂.2 ⟨D.comap e.hom, List.mem_map.2 ⟨D, hD, rfl⟩, ?_⟩
    rw [comap_support_eq_preimage]
    exact hxD
  · rintro D hD C hIrred15 hCD hMaximal16 hCA2
    obtain ⟨D₀, hD0Mem2, rfl⟩ := List.mem_map.1 hD
    rw [comap_support_eq_preimage] at hCD
    rw [comap_support_eq_preimage] at hCA2
    refine h.minor2 D₀ hD0Mem2 (⇑e.hom.base '' C) (hIrred15.image _ hcont.continuousOn)
      (Set.image_subset_iff.2 hCD) ?_ (Set.image_subset_iff.2 hCA2)
    intro C' hCMem hCPrimeSub hCoefLe
    have hsub : ⇑e.inv.base '' C' ⊆ (↑((D₀.comap e.hom)).support : Set ↥A) := by
      rw [comap_support_eq_preimage]
      rintro x ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, hBA]
      exact hCPrimeSub hy
    have hCSub5 : C ⊆ ⇑e.inv.base '' C' := by
      intro x hx
      exact ⟨(e.hom).base x, hCoefLe ⟨x, hx, rfl⟩, hAB x⟩
    have hfin := hMaximal16 (⇑e.inv.base '' C') (hCMem.image _ hcont'.continuousOn) hsub hCSub5
    intro y hy
    exact ⟨(e.inv).base y, hfin ⟨y, hy, rfl⟩, hBA y⟩

end Transport

section BoundaryTransform

def ResolutionProblem.withIdealMult (T : ResolutionProblem.{u}) (N : T.scheme.IdealSheafData) (μ : ℕ) :
    ResolutionProblem.{u} :=
  { base := T.base
    instField := T.instField
    scheme := T.scheme
    structureMap2 := T.structureMap2
    ideal := N
    mult := μ
    boundary := T.boundary }

@[simp]
theorem ResolutionProblem.withIdealMult_base (T : ResolutionProblem.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealMult N μ).base = T.base :=
  rfl

@[simp]
theorem ResolutionProblem.withIdealMult_scheme (T : ResolutionProblem.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealMult N μ).scheme = T.scheme :=
  rfl

@[simp]
theorem ResolutionProblem.withIdealMult_structureMap (T : ResolutionProblem.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealMult N μ).structureMap2 = T.structureMap2 :=
  rfl

@[simp]
theorem ResolutionProblem.withIdealMult_ideal (T : ResolutionProblem.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealMult N μ).ideal = N :=
  rfl

@[simp]
theorem ResolutionProblem.withIdealMult_mult (T : ResolutionProblem.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealMult N μ).mult = μ :=
  rfl

@[simp]
theorem ResolutionProblem.withIdealMult_boundary (T : ResolutionProblem.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealMult N μ).boundary = T.boundary :=
  rfl

theorem ResolutionProblem.Valid3.withIdealMult {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {M N : T.scheme.IdealSheafData} (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) :
    (T.withIdealMult N μ).Valid3 :=
  { charZero := hT.charZero
    locallyOfFiniteType := hT.locallyOfFiniteType
    ideal_ne_zero := hsplit.residual_contains_no_component hT.ideal_ne_zero
    one_le_mult := le_trans hT.one_le_mult hμ
    valid6 := hT.valid6
    smooth := hT.smooth
    hChart8 := hT.hChart8 }

end BoundaryTransform

section Helpers

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

private theorem exceptional_eq_exceptionalIdeal (s : MarkedBlowupSequence p N μ E) (i : ℕ) :
    s.exceptionalIdeal2 i = exceptionalIdeal (s.stepMap2 i) (s.center i) := by
  rw [MarkedBlowupSequence.exceptional_eq_comap, exceptional_ideal_eq_comap]

private theorem exceptional_isLocallyPrincipal (s : MarkedBlowupSequence p N μ E) (i : ℕ)
    (hi : i < s.length) : isEffectiveCartierIdeal (s.exceptionalIdeal2 i) := by
  rw [exceptional_eq_exceptionalIdeal]
  exact exceptionalIdeal_isLocallyPrincipal (s.step_center_spec i hi)

private theorem orderLocus_subset_of_eq_mul {Y : Scheme.{u}} (Mi otherIdeal totalIdeal : Y.IdealSheafData)
    (h : totalIdeal = Mi * otherIdeal) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ orderLocus otherIdeal m) :
    S ⊆ orderLocus totalIdeal m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ orderAt otherIdeal x := (mem_order_locus_iff _ _ _).1 (hS hx)
  have h2 := add_order_at_le_order_at_mul Mi otherIdeal x
  rw [← h] at h2
  exact (mem_order_locus_iff _ _ _).2 (le_trans h1 (le_trans le_add_self h2))

private theorem exceptional_pow_mul_transform_eq_comap (s : MarkedBlowupSequence p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (totalIdeal Mi : (s.obj2 i).IdealSheafData)
    (h : totalIdeal = Mi * s.ideal i) :
    s.exceptionalIdeal2 i ^ m *
        (Mi.comap (s.stepMap2 i) * s.exceptionalIdeal2 i ^ (μ - m) * s.ideal (i + 1))
      = totalIdeal.comap (s.stepMap2 i) := by
  have hIdealComap : s.exceptionalIdeal2 i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.stepMap2 i) := by
    rw [exceptional_eq_exceptionalIdeal]
    exact s.idealStep i hi
  have hF : s.exceptionalIdeal2 i ^ m * s.exceptionalIdeal2 i ^ (μ - m) = s.exceptionalIdeal2 i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.exceptionalIdeal2 i ^ m *
          (Mi.comap (s.stepMap2 i) * s.exceptionalIdeal2 i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.stepMap2 i) *
          ((s.exceptionalIdeal2 i ^ m * s.exceptionalIdeal2 i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.stepMap2 i) * ((s.ideal i).comap (s.stepMap2 i)) := by rw [hF, hIdealComap]
    _ = totalIdeal.comap (s.stepMap2 i) := by rw [h, Scheme.IdealSheafData.comap_mul]

private theorem controlledTransform_eq_data (s : MarkedBlowupSequence p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    MarkedBlowupSequence.controlledTransform s I m i
      = ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledIdeal I m i := by
  induction i with
  | zero =>
      exact (BlowupSequenceData.controlledIdeal_zero ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m).symm
  | succ n ih =>
      have h2 := BlowupSequenceData.controlledIdeal_succ ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.obj2 n).IdealSheafData =>
          divideByIdealPower (J.comap (s.stepMap2 n)) (s.exceptionalIdeal2 n) m) ih

private theorem comap_controlledTransform_eq_data (s : MarkedBlowupSequence p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (MarkedBlowupSequence.controlledTransform s I m i).comap (s.stepMap2 i)
      = (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledIdeal I m i).comap
          (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).map i) :=
  congrArg (fun J : (s.obj2 i).IdealSheafData => J.comap (s.stepMap2 i))
    (controlledTransform_eq_data s I m i)

private theorem exceptional_pow_mul_controlledTransform_succ (s : MarkedBlowupSequence p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ orderBound5, s.exceptionalIdeal2 i ^ m * orderBound5
        = (MarkedBlowupSequence.controlledTransform s I m i).comap (s.stepMap2 i)) :
    s.exceptionalIdeal2 i ^ m * MarkedBlowupSequence.controlledTransform s I m (i + 1)
      = (MarkedBlowupSequence.controlledTransform s I m i).comap (s.stepMap2 i) := by
  obtain ⟨orderBound5, hOrderBound10⟩ := h
  have hd := BlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData)
    I m i ⟨orderBound5, hOrderBound10.trans (comap_controlledTransform_eq_data s I m i)⟩
  exact (congrArg (fun J : (s.obj2 (i + 1)).IdealSheafData => s.exceptionalIdeal2 i ^ m * J)
      (controlledTransform_eq_data s I m (i + 1))).trans
    (hd.trans (comap_controlledTransform_eq_data s I m i).symm)

private theorem boundaryList_eq_boundary (s : MarkedBlowupSequence p N μ E) (i : ℕ) (hi : i ≤ s.length) :
    ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).boundaryList2 E i = s.boundary i :=
  (MarkedBlowupSequenceData.boundary_of_marked_sequence_eq (MarkedBlowupSequenceData.ofMarkedSequence s) i hi).trans
    (MarkedBlowupSequenceData.ofMarkedSequence_boundary s i)

private theorem orderAt_eq_mult_on_center (s : MarkedBlowupSequence p N μ E)
    (hSplit23 : ∀ i ≤ s.length, ∀ x : ↥(s.obj2 i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.obj2 i)) (hx : x ∈ (s.center i).support) :
    orderAt (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (hSplit23 i (le_of_lt hi) x) ((mem_order_locus_iff _ _ _).1 (s.stepValid i hi hx))

end Helpers

section ControlledTransform

theorem boundaryFactorization_along_sequence (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {M N : T.scheme.IdealSheafData} (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedBlowupSequence T.structureMap2 N μ T.boundary)
    (hSplit23 : ∀ i ≤ s.length, ∀ x : ↥(s.obj2 i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    BoundaryFactorization (s.boundary i) (MarkedBlowupSequence.controlledTransform s T.ideal T.mult i)
        (MarkedBlowupSequence.monomialTransform s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, orderAt (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.obj2 i)) ⊆
          orderLocus (MarkedBlowupSequence.controlledTransform s T.ideal T.mult i) T.mult ∧
        ∃ orderBound5 : (s.obj2 (i + 1)).IdealSheafData,
          s.exceptionalIdeal2 i ^ T.mult * orderBound5 =
            (MarkedBlowupSequence.controlledTransform s T.ideal T.mult i).comap (s.stepMap2 i)) := by
  have hTransformRule : DivisorSupportAvoidsComponents.{u} := divisor_support_avoids_components
  have hStandard : (T.withIdealMult N μ).Valid3 := hT.withIdealMult hsplit hμ
  have hBoundaryStages : ∀ j, j ≤ s.length →
      BoundaryFactorization (s.boundary j) (MarkedBlowupSequence.controlledTransform s T.ideal T.mult j)
        (MarkedBlowupSequence.monomialTransform s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.boundary5]
        exact hsplit.comap_iso2 s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have hMemSpan10 := ih (le_of_lt hn')
        have hIdealStep : s.exceptionalIdeal2 n ^ T.mult *
            ((MarkedBlowupSequence.monomialTransform s M T.mult n).comap (s.stepMap2 n)
              * s.exceptionalIdeal2 n ^ (μ - T.mult) * s.ideal (n + 1))
            = (MarkedBlowupSequence.controlledTransform s T.ideal T.mult n).comap (s.stepMap2 n) :=
          exceptional_pow_mul_transform_eq_comap s T.mult hμ n hn' _ _ hMemSpan10.eq_mul
        have hStepSpec := exceptional_pow_mul_controlledTransform_succ s T.ideal T.mult n ⟨_, hIdealStep⟩
        have heq : MarkedBlowupSequence.controlledTransform s T.ideal T.mult (n + 1)
            = MarkedBlowupSequence.monomialTransform s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine pow_mul_left_cancel_of_principal (exceptional_isLocallyPrincipal s n hn')
            T.mult ?_
          rw [hStepSpec, ← hIdealStep]
          simp only [MarkedBlowupSequence.monomialTransform_succ, mul_comm, mul_left_comm]
        have hLevelBound := ResolutionProblem.Valid3.stageProblem_valid hTransformRule hStandard s n (le_of_lt hn')
        have hSmooth31 : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.stageStructureMap n) := by
          rw [MarkedBlowupSequence.stageStructureMap_eq]
          exact s.smooth_component_union_center n hn'
        have hNormalCrossings2 : CenterHasNormalCrossings (s.stageStructureMap n) (s.center n) (s.boundary n) := by
          rw [MarkedBlowupSequence.stageStructureMap_eq]
          exact s.component_union_has_normal_crossings n hn'
        have hbl : isBlowup (s.stepMap2 n) (s.center n) := s.step_center_spec n hn'
        have hBoundarySucc : s.boundary (n + 1) =
            List.map (strictTransformIdeal (s.stepMap2 n) (s.center n)) (s.boundary n) ++
              [exceptionalIdeal (s.stepMap2 n) (s.center n)] := s.boundaryStep n hn'
        have hExceptionalMemBoundary : exceptionalIdeal (s.stepMap2 n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [hBoundarySucc]
          simp
        have hExceptionalMem : s.exceptionalIdeal2 n ∈ s.boundary (n + 1) := by
          rw [exceptional_eq_exceptionalIdeal]
          exact hExceptionalMemBoundary
        have hStrictTransformMem : ∀ D₀ ∈ s.boundary n,
            strictTransformIdeal (s.stepMap2 n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ hD0Mem2
          rw [hBoundarySucc]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hD0Mem2, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.obj2 (n + 1)),
            ∃ (U : (s.obj2 (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.stepMap2 n)).comap U.ι =
                (strictTransformIdeal (s.stepMap2 n) (s.center n) D₀).comap U.ι *
                  (exceptionalIdeal (s.stepMap2 n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ hD0Mem2 x'
          obtain ⟨U, ε, hxU, _, _, hIndexEq22⟩ :=
            hG.monomialData.geometrySpec _ hLevelBound (s.center n) hSmooth31 hNormalCrossings2 _
              (s.stepMap2 n) hbl D₀ hD0Mem2 x'
          exact ⟨U, ε, hxU, hIndexEq22⟩
        have hExtDeg : ∀ D₀ ∈ s.boundary n,
            isLocallyMonomial (s.boundary (n + 1)) (D₀.comap (s.stepMap2 n)) := by
          intro D₀ hD0Mem2
          exact isLocallyMonomial_of_local_factorization _ _ _ _ (hStrictTransformMem D₀ hD0Mem2) hExceptionalMemBoundary (hfac D₀ hD0Mem2)
        have hComapMonomial : isLocallyMonomial (s.boundary (n + 1))
            ((MarkedBlowupSequence.monomialTransform s M T.mult n).comap (s.stepMap2 n)) := by
          refine isLocallyMonomial_trans ?_ (hMemSpan10.monomial.comap5 (s.stepMap2 n))
          intro D hD
          obtain ⟨D₀, hD0Mem2, rfl⟩ := List.mem_map.1 hD
          exact hExtDeg D₀ hD0Mem2
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [MarkedBlowupSequence.monomialTransform_succ] at hx
          rcases support_mul_subset_union _ _ hx with hx1 | hx2
          · rw [comap_support_eq_preimage] at hx1
            obtain ⟨D₀, hD0Mem2, hxD⟩ := Set.mem_iUnion₂.1 (hMemSpan10.supportSubset hx1)
            have hx' : x ∈ (↑((D₀.comap (s.stepMap2 n))).support : Set ↥(s.obj2 (n + 1))) := by
              rw [comap_support_eq_preimage]
              exact hxD
            rcases support_subset_of_local_factorization _ _ _ (hfac D₀ hD0Mem2) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, hStrictTransformMem D₀ hD0Mem2, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, hExceptionalMemBoundary, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, hExceptionalMem, support_pow_subset _ _ hx2⟩
        · rw [MarkedBlowupSequence.monomialTransform_succ]
          exact isLocallyMonomial_mul _ hComapMonomial (isLocallyMonomial_pow _ (isLocallyMonomial_of_mem hExceptionalMem) _)
        · intro D hD C hIrred15 hCD hMaximal16 hCSub5
          rw [hBoundarySucc] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, hD0Mem2, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, hFormulaEq, _, hComponentAux3, _, hComponentFinal⟩ :=
              hG.boundary4 _ hLevelBound (s.center n) hSmooth31 hNormalCrossings2 _ (s.stepMap2 n) hbl
                D₀ hD0Mem2 C (isIrreducibleComponentOf_of_maximal hIrred15 hCD hMaximal16)
            obtain ⟨hc1, hSubset58, hc3⟩ := isIrreducibleComponentOf_elim hComponentAux3
            have hEtaMem11 : η' ∈ C := by
              rw [hFormulaEq]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.stepMap2 n)).support : Set ↥(s.obj2 (n + 1))) := by
              rw [← s.idealStep n hn']
              exact support_right_subset_support_mul _ _ (hCSub5 hEtaMem11)
            rw [comap_support_eq_preimage] at h2
            have hComponentSupport2 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.obj2 n)) := by
              rw [hComponentFinal]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact hMemSpan10.minor2 D₀ hD0Mem2 C0 hc1 hSubset58 hc3 hComponentSupport2
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.blowupComponent _ hLevelBound (s.center n) hSmooth31 hNormalCrossings2 _
              (s.stepMap2 n) hbl (s.ideal n) μ (orderAt_eq_mult_on_center s hSplit23 n hn')
              (s.ideal (n + 1)) (s.idealStep n hn') C (isIrreducibleComponentOf_of_maximal hIrred15 hCD hMaximal16) hCSub5
  refine ⟨hBoundaryStages i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => orderAt_eq_mult_on_center s hSplit23 i hilt x hx, ?_, ?_⟩
  · refine orderLocus_subset_of_eq_mul _ _ _ (hBoundaryStages i hi).eq_mul T.mult _ ?_
    intro x hx
    exact order_locus_antitone_threshold (s.ideal i) hμ (s.stepValid i hilt hx)
  · exact ⟨_, exceptional_pow_mul_transform_eq_comap s T.mult hμ i hilt _ _ (hBoundaryStages i hi).eq_mul⟩

theorem markedAdmissible_of_bounded_order (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) {M N : T.scheme.IdealSheafData}
    (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedBlowupSequence T.structureMap2 N μ T.boundary)
    (hSplit23 : ∀ i ≤ s.length, ∀ x : ↥(s.obj2 i), orderAt (s.ideal i) x ≤ (μ : ℕ∞)) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.MarkedAdmissible T.structureMap2 T.ideal T.mult
      T.boundary := by
  have hMarked := (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData_admissible
  refine ⟨?_, ?_, hMarked.smooth_component_union_center, hMarked.component_union_has_normal_crossings⟩
  · intro i hi
    have hi' : i < s.length := hi
    obtain ⟨orderBound5, hOrderBound10⟩ := ((boundaryFactorization_along_sequence hG hT hsplit hμ s hSplit23 i (le_of_lt hi')).2 hi').2.2
    exact ⟨orderBound5, hOrderBound10.trans (comap_controlledTransform_eq_data s T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < s.length := hi
    have hsub := ((boundaryFactorization_along_sequence hG hT hsplit hμ s hSplit23 i (le_of_lt hi')).2 hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ orderAt (MarkedBlowupSequence.controlledTransform s T.ideal T.mult i) x :=
      (mem_order_locus_iff _ _ _).1 (hsub hx)
    have he : orderAt (MarkedBlowupSequence.controlledTransform s T.ideal T.mult i) x
        = orderAt (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledIdeal T.ideal T.mult i) x :=
      congrArg (fun J : (s.obj2 i).IdealSheafData => orderAt J x)
        (controlledTransform_eq_data s T.ideal T.mult i)
    exact (mem_order_locus_iff _ _ _).2 (he ▸ h1)

theorem centerCondition_of_auxiliary (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {M N : T.scheme.IdealSheafData} (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedBlowupSequence T.structureMap2 N μ T.boundary)
    (hSplit23 : ∀ i ≤ s.length, ∀ x : ↥(s.obj2 i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (hStageHyp2 : ∀ i < s.length,
      AuxiliaryCenterCondition (s.obj2 i) (s.stageStructureMap i) (s.ideal i) μ (s.boundarySupport i) (s.center i))
    (i : ℕ) (hi : i < s.length) :
    CenterCondition (s.obj2 i) (s.stageStructureMap i) (MarkedBlowupSequence.controlledTransform s T.ideal T.mult i) T.mult
      (s.boundarySupport i) (s.center i) := by
  have hMemSpan10 := (boundaryFactorization_along_sequence hG hT hsplit hμ s hSplit23 i (le_of_lt hi)).1
  have hSupportSub : (↑(MarkedBlowupSequence.monomialTransform s M T.mult i).support : Set ↥(s.obj2 i)) ⊆
      s.boundarySupport i := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hMemSpan10.supportSubset hx)
    exact (MarkedBlowupSequence.mem_boundary_support_iff s i x).2 ⟨D, hD, hxD⟩
  exact CenterCondition.decompose2 (MarkedBlowupSequence.monomialTransform s M T.mult i) (s.ideal i) μ hMemSpan10.eq_mul
    hSupportSub hμ (s.stepValid i hi) (hStageHyp2 i hi)

theorem residual_monomial_parts_at_top (hG : ResolutionBlowupHypotheses.{u})
    {T : ResolutionProblem.{u}} (hT : T.Valid3) {M N : T.scheme.IdealSheafData}
    (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedBlowupSequence T.structureMap2 N μ T.boundary)
    (hSplit23 : ∀ i ≤ s.length, ∀ x : ↥(s.obj2 i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (hTop : (T.subst (s.obj2 s.length) (s.stageStructureMap s.length)
      (MarkedBlowupSequence.controlledTransform s T.ideal T.mult s.length) (s.boundary s.length)).Valid3) :
    residualPart (s.boundary s.length)
        (MarkedBlowupSequence.controlledTransform s T.ideal T.mult s.length) = s.ideal s.length ∧
      boundaryMonomialPart (s.boundary s.length)
        (MarkedBlowupSequence.controlledTransform s T.ideal T.mult s.length) =
          MarkedBlowupSequence.monomialTransform s M T.mult s.length := by
  have hResult := (boundaryFactorization_along_sequence hG hT hsplit hμ s hSplit23 s.length le_rfl).1
  exact ⟨hG.residual_part_eq_of_boundary_factorization _ hTop _ _ hResult, hG.monomial_part_eq_of_unique _ hTop _ _ hResult⟩

theorem orderSup_lt_of_orderLocus_empty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p N μ E)
    (hSplit23 : ∀ i ≤ s.length, ∀ x : ↥(s.obj2 i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (hempty : orderLocus (s.ideal s.length) μ = ∅) (hμ : 1 ≤ μ) :
    orderSup (s.ideal s.length) < μ :=
  order_sup_lt_of_order_locus_empty (s.ideal s.length) (hSplit23 s.length le_rfl) hμ hempty

end ControlledTransform

section MonomialTransform

private theorem natSub_le_of_le_add {a : ℕ∞} {m s : ℕ}
    (h : (m : ℕ∞) ≤ a + (s : ℕ∞)) : ((m - s : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | hNonzero
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hNonzero
    have h' : m ≤ n + s := by exact_mod_cast h
    have h'' : m - s ≤ n := by omega
    exact_mod_cast h''

theorem exists_monomial_transform_factor (hBlowupHyp : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Z : T.scheme.IdealSheafData)
    (hSmooth33 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : isBlowup π Z)
    (orderBound5 Mon targetIdeal2 : T.scheme.IdealSheafData) (m orderVal : ℕ)
    (hsplit : BoundaryFactorization T.boundary orderBound5 Mon targetIdeal2)
    (hSuppSub3 : (↑Z.support : Set ↥T.scheme) ⊆ orderLocus orderBound5 m)
    (hOrderLe : ∀ x ∈ Z.support, orderAt targetIdeal2 x = (orderVal : ℕ∞))
    (B' : X'.IdealSheafData) (hBTransform : exceptionalIdeal π Z ^ m * B' = orderBound5.comap π)
    (A' : X'.IdealSheafData) (hATransform : exceptionalIdeal π Z ^ orderVal * A' = targetIdeal2.comap π) :
    ∃ C : X'.IdealSheafData,
      exceptionalIdeal π Z ^ m * C = Mon.comap π * exceptionalIdeal π Z ^ orderVal := by
  rcases Nat.lt_or_ge orderVal m with hms | hms
  · have := hT.charZero
    have := hT.smooth
    have : AlgebraicGeometry.IsNoetherian T.scheme := hT.is_noetherian
    have : AlgebraicGeometry.IsNoetherian X' := noetherian_of_blowup hbl
    have hsub : (↑Z.support : Set ↥T.scheme) ⊆ orderLocus Mon (m - orderVal) := by
      intro x hx
      refine (mem_order_locus_iff Mon (m - orderVal) x).2 ?_
      have h1 : (m : ℕ∞) ≤ orderAt orderBound5 x := (mem_order_locus_iff orderBound5 m x).1 (hSuppSub3 hx)
      rw [hsplit.order_at_eq_add T.structureMap2 x, hOrderLe x hx] at h1
      exact natSub_le_of_le_add h1
    have hle : Mon ≤ Z ^ (m - orderVal) :=
      le_center_pow_of_order_locus T.structureMap2 Z Mon T.boundary hNormalCrossings2 (m - orderVal) hsub
    obtain ⟨C, hC, -⟩ := blowup_exists_unique_pow_quotient π Z Mon (m - orderVal) hbl hle
    refine ⟨C, ?_⟩
    have hSubAdd : m - orderVal + orderVal = m := Nat.sub_add_cancel hms.le
    calc exceptionalIdeal π Z ^ m * C
        = exceptionalIdeal π Z ^ (m - orderVal) * exceptionalIdeal π Z ^ orderVal * C := by
          rw [← pow_add, hSubAdd]
      _ = exceptionalIdeal π Z ^ (m - orderVal) * C * exceptionalIdeal π Z ^ orderVal := by
          simp only [mul_comm, mul_left_comm]
      _ = Mon.comap π * exceptionalIdeal π Z ^ orderVal := by rw [hC]
  · refine ⟨Mon.comap π * exceptionalIdeal π Z ^ (orderVal - m), ?_⟩
    have hPowMul : exceptionalIdeal π Z ^ m * exceptionalIdeal π Z ^ (orderVal - m)
        = exceptionalIdeal π Z ^ orderVal := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    calc exceptionalIdeal π Z ^ m * (Mon.comap π * exceptionalIdeal π Z ^ (orderVal - m))
        = Mon.comap π * (exceptionalIdeal π Z ^ m * exceptionalIdeal π Z ^ (orderVal - m)) := by
          simp only [mul_assoc, mul_comm]
      _ = Mon.comap π * exceptionalIdeal π Z ^ orderVal := by rw [hPowMul]

private theorem mem_compl_closeds_iff {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem comap_eq_one_of_disjoint_support {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact comap_eq_top_of_avoids_support U.ι I (fun y => h y.1 y.2)

private theorem orderAt_comap_opens {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : orderAt (I.comap U.ι) ⟨x, hx⟩ = orderAt I x := by
  have h := order_at_comap_open_immersion U.ι I ⟨x, hx⟩
  simpa using h

private theorem comap_list_prod2 {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact comap_one2 f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, ih, List.map_cons, List.prod_cons]

private theorem exists_list_of_mem_closure_comap {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]

private theorem isIrreducible_inter_open {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (hNonzero : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨hNonzero, ?_⟩
  intro u v hu hv hUMeets hVMeets
  obtain ⟨a, ha, hau⟩ := hUMeets
  obtain ⟨b, hb, hbv⟩ := hVMeets
  obtain ⟨c, hcSpec, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (hv.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨hcSpec, hc.1.2⟩, hc.1.1, hc.2.1⟩

private theorem exists_generic_point3 (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩

private theorem genericPoint_mem_open {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (hNonzero : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, haNotMem⟩ := hNonzero
  exact (h1 (subset_closure haS)) haNotMem

private theorem subset_closed_of_genericPoint_mem {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)

private theorem spec_field_isNoetherian (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance

private theorem center_subscheme_isNoetherian (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (Z : T.scheme.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := hSmooth31
  have := hT.valid6
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    spec_field_isNoetherian T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.structureMap2) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.structureMap2) := inferInstance
  exact noetherian_of_finite_type (Z.subschemeι ≫ T.structureMap2)

private theorem exists_nbhd_center_inter_irreducible (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (Z : T.scheme.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := center_subscheme_isNoetherian T hT Z hSmooth31
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have hClosedEmb : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have hMemComp : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have hUnionClosed : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact hClosedEmb.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, hcMem⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, hcMem2, hcEq⟩ := hcMem
    have hcEq2 : c = y' := hClosedEmb.injective (by rw [hcEq, hy'])
    have hdisj := smooth_components_disjoint T.base Z.subscheme (Z.subschemeι ≫ T.structureMap2) hSmooth31
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (hcEq2 ▸ hcMem2)) hMemComp
  have hSupportInter : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, haNotT⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, haNotT⟩
      by_contra hcc
      have hNonzero : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro hIndexEq22
        exact hcc (hIndexEq22 ▸ mem_irreducibleComponent)
      exact haNotT (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, hNonzero⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨hInvMem6, haNotT⟩
      refine ⟨?_, haNotT⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ hInvMem6
  have hIrred : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [hSupportInter]
    exact isIrreducible_inter_open
      (isIrreducible_irreducibleComponent.image _ hClosedEmb.continuous.continuousOn)
      hUnionClosed.isOpen_compl ⟨y, ⟨y', hMemComp, hy'⟩, hyR⟩
  exact ⟨⟨_, hUnionClosed.isOpen_compl⟩, hyR, hIrred⟩

private theorem isLocallyMonomial_comap_blowup (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Z : T.scheme.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : isBlowup π Z)
    (Mon : T.scheme.IdealSheafData) (hCoeffAux7 : isLocallyMonomial T.boundary Mon) :
    isLocallyMonomial (List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z])
      (Mon.comap π) := by
  have hExceptionalMemBoundary : exceptionalIdeal π Z ∈
      List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z] := by simp
  have hStrictTransformMem : ∀ D₀ ∈ T.boundary, strictTransformIdeal π Z D₀ ∈
      List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z] := by
    intro D₀ hD0Mem2
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hD0Mem2, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (strictTransformIdeal π Z D₀).comap U.ι * (exceptionalIdeal π Z).comap U.ι ^ ε := by
    intro D₀ hD0Mem2 x'
    obtain ⟨U, ε, hxU, _, _, hIndexEq22⟩ :=
      hG.monomialData.geometrySpec T hT Z hSmooth31 hNormalCrossings2 X' π hbl D₀ hD0Mem2 x'
    exact ⟨U, ε, hxU, hIndexEq22⟩
  have hExtDeg : ∀ D₀ ∈ T.boundary,
      isLocallyMonomial (List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z])
        (D₀.comap π) := fun D₀ hD0Mem2 =>
    isLocallyMonomial_of_local_factorization _ _ _ _ (hStrictTransformMem D₀ hD0Mem2) hExceptionalMemBoundary (hfac D₀ hD0Mem2)
  refine isLocallyMonomial_trans ?_ (hCoeffAux7.comap5 π)
  intro D hD
  obtain ⟨D₀, hD0Mem2, rfl⟩ := List.mem_map.1 hD
  exact hExtDeg D₀ hD0Mem2

private theorem exists_local_monomial_decomposition (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Z : T.scheme.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : isBlowup π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (hSupportMem : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (hNoContain : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (strictTransformIdeal π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((exceptionalIdeal π Z).comap U.ι) ^ s ∧
        orderAt (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, comap_one2, comap_one2, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, order_at_top]
        simp
  | cons D L ih =>
      intro hEnabled
      have hD : D ∈ T.boundary := hEnabled D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, hEq1⟩ :=
        ih (fun D' hD' => hEnabled D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, hEpsBound9, hEpsSpec, heq2⟩ :=
        hG.monomialData.geometrySpec T hT Z hSmooth31 hNormalCrossings2 X' π hbl D hD x'
      have hComapEq : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (strictTransformIdeal π Z D).comap (U₁ ⊓ U₂).ι
            * ((exceptionalIdeal π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((strictTransformIdeal π Z D).comap U₂.ι
              * ((exceptionalIdeal π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_opens_restrict] at h
        exact h
      have hLogRatio : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((exceptionalIdeal π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((exceptionalIdeal π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_opens_restrict] at h
        exact h
      have hOrderEq : orderAt D z = (ε : ℕ∞) := by
        rcases hEpsBound9 with h0 | h1
        · have hNoNeighborhood : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have hEpsOne : ε = 1 := hEpsSpec.2 hex
            rw [h0] at hEpsOne
            simp at hEpsOne
          have hOrderZero := hNoContain D hD hNoNeighborhood
          rw [h0, (order_at_eq_zero_iff D z).2 hOrderZero]
          simp
        · have hBound := hSupportMem D hD (hEpsSpec.1 h1)
          rw [h1, StandardBoundaryProperties.boundary_order_eq_one T hT D hD z hBound]
          simp
      refine ⟨U₁ ⊓ U₂, (strictTransformIdeal π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨strictTransformIdeal π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact closure_comap_restrict_mem
            (E := List.map (strictTransformIdeal π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul,
          hComapEq, hLogRatio, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, order_at_mul T.base T.structureMap2 D L.prod z, hOrderEq, hEq1,
          Nat.cast_add]

theorem isLocallyMonomial_of_divided_pullback (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Z : T.scheme.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : isBlowup π Z)
    (Mon : T.scheme.IdealSheafData) (hCoeffAux7 : isLocallyMonomial T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : exceptionalIdeal π Z ^ d * C = Mon.comap π) :
    isLocallyMonomial (List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have hCartier3 : isEffectiveCartierIdeal (exceptionalIdeal π Z) := exceptionalIdeal_isLocallyPrincipal hbl
  have hExceptionalMemBoundary : exceptionalIdeal π Z ∈
      List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z] := by simp
  have hMonTransform := isLocallyMonomial_comap_blowup hG T hT Z hSmooth31 hNormalCrossings2 X' π hbl Mon hCoeffAux7
  have hRestrictBoundary : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (strictTransformIdeal π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [boundary_monomial_iff_local_closure]
  intro x'
  by_cases hSupport9 : x' ∈ (exceptionalIdeal π Z).support
  · have hImageMem : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(exceptionalIdeal π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [exceptional_ideal_eq_comap, comap_support_eq_preimage]
      have h1 : x' ∈ (↑(exceptionalIdeal π Z).support : Set ↥X') := hSupport9
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, hV0Mem, hV0Spec⟩ :=
      exists_nbhd_center_inter_irreducible T hT Z hSmooth31 (π.base x') hImageMem
    obtain ⟨W, hWMem, hWSpec⟩ :=
      (boundary_monomial_iff_local_closure T.boundary Mon).1 hCoeffAux7 (π.base x')
    obtain ⟨L, hLMem, hLogRatio⟩ := exists_list_of_mem_closure_comap W.ι T.boundary hWSpec
    have hMonComap : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [comap_list_prod2 W.ι L]
      exact hLogRatio
    have hImageInter : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨hImageMem, hV0Mem⟩, hWMem⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := isIrreducible_inter_open hV0Spec W.2 ⟨_, hImageInter⟩
    obtain ⟨η, hη⟩ := exists_generic_point3 T.scheme hirr
    have hEtaMem : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have hEtaMemW : η ∈ W := genericPoint_mem_open hη W.2 ⟨_, hImageInter, hWMem⟩
    have hSupportMem : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have hEtaMemV : η ∈ V := genericPoint_mem_open hη V.2 ⟨_, hImageInter, hyV⟩
      exact hsub ⟨hEtaMem, hEtaMemV⟩
    have hNoContain : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨hV0Mem, hWMem⟩, ?_⟩
      have hsub := subset_closed_of_genericPoint_mem hη (D.support).2 hmem
      intro a ha
      have haMem : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have haMemInter : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at haMemInter
      exact hsub ⟨⟨haMem, haMemInter.1⟩, haMemInter.2⟩
    obtain ⟨U₂, m, s, hx2, hLocalSection2, hEq2, hSpec2⟩ :=
      exists_local_monomial_decomposition hG T hT Z hSmooth31 hNormalCrossings2 X' π hbl x' η hSupportMem hNoContain L hLMem
    have hDLeOrder : ((d : ℕ) : ℕ∞) ≤ orderAt Mon η := by
      have h1 : η ∈ orderLocus Z 1 := (mem_order_locus_one_iff Z η).2 hEtaMem
      have h2 : η ∈ orderLocus (Z ^ d) (d * 1) := order_locus_subset_pow Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ orderAt (Z ^ d) η := (mem_order_locus_iff _ _ _).1 h2
      exact le_trans h3 (order_at_antitone hd η)
    have hOrderProd : orderAt Mon η = orderAt (L.prod) η := by
      rw [← orderAt_comap_opens W Mon η hEtaMemW, ← orderAt_comap_opens W (L.prod) η hEtaMemW, hMonComap]
    have hds : d ≤ s := by
      rw [hOrderProd, hSpec2] at hDLeOrder
      exact_mod_cast hDLeOrder
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, hWMem⟩, ?_⟩
    have hComapProd : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have hMonRestrict : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [hComapProd Mon, hComapProd (L.prod), hMonComap]
    have hLComap : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((exceptionalIdeal π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [hEq2]
      simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
        comap_opens_restrict] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (strictTransformIdeal π Z) T.boundary}) :=
      closure_comap_restrict_mem (E := List.map (strictTransformIdeal π Z) T.boundary)
        inf_le_left m hLocalSection2
    have hAddSub : d + (s - d) = s := Nat.add_sub_cancel' hds
    have hPowComap : ((exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((exceptionalIdeal π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.comap_mul]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := hMonRestrict
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := hLComap
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [hAddSub]
        _ = ((exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((exceptionalIdeal π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.comap_pow]
    have hFormulaEq := (hCartier3.pow d).restrict_mul_left_cancel (U₂ ⊓ π ⁻¹ᵁ W) hPowComap
    rw [hFormulaEq]
    have hExcMem : (exceptionalIdeal π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z]}) :=
      ⟨exceptionalIdeal π Z, hExceptionalMemBoundary, rfl⟩
    refine mul_mem (Submonoid.closure_mono (hRestrictBoundary (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure hExcMem) (s - d)
  · obtain ⟨U₀, hx0, hU0Spec⟩ :=
      (boundary_monomial_iff_local_closure _ _).1 hMonTransform x'
    have hxOffExceptional : x' ∈ (exceptionalIdeal π Z).support.compl :=
      (mem_compl_closeds_iff _ _).2 hSupport9
    refine ⟨U₀ ⊓ (exceptionalIdeal π Z).support.compl, ⟨hx0, hxOffExceptional⟩, ?_⟩
    have hExcOne : (exceptionalIdeal π Z).comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι = 1 := by
      refine comap_eq_one_of_disjoint_support _ _ ?_
      intro x hx
      exact (mem_compl_closeds_iff _ _).1 hx.2
    have hCRestrict : C.comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι
          = (1 : (U₀ ⊓ (exceptionalIdeal π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((exceptionalIdeal π Z).comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι := by rw [hExcOne]
        _ = (((exceptionalIdeal π Z) ^ d) * C).comap
              (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow]
        _ = (Mon.comap π).comap (U₀ ⊓ (exceptionalIdeal π Z).support.compl).ι := by rw [hC]
    rw [hCRestrict]
    have hfin := closure_comap_restrict_mem
      (E := List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z])
      (inf_le_left : U₀ ⊓ (exceptionalIdeal π Z).support.compl ≤ U₀) _ hU0Spec
    rwa [comap_opens_restrict] at hfin

theorem boundaryFactorization_after_blowup (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (hT : T.Valid3) (Z : T.scheme.IdealSheafData)
    (hSmooth31 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2))
    (hNormalCrossings2 : CenterHasNormalCrossings T.structureMap2 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : isBlowup π Z)
    (orderBound5 Mon targetIdeal2 : T.scheme.IdealSheafData) (m orderVal : ℕ)
    (hsplit : BoundaryFactorization T.boundary orderBound5 Mon targetIdeal2)
    (hSuppSub3 : (↑Z.support : Set ↥T.scheme) ⊆ orderLocus orderBound5 m)
    (hOrderLe : ∀ x ∈ Z.support, orderAt targetIdeal2 x = (orderVal : ℕ∞))
    (B' : X'.IdealSheafData) (hB' : exceptionalIdeal π Z ^ m * B' = orderBound5.comap π)
    (A' : X'.IdealSheafData) (hA' : exceptionalIdeal π Z ^ orderVal * A' = targetIdeal2.comap π)
    (C : X'.IdealSheafData)
    (hC : exceptionalIdeal π Z ^ m * C = Mon.comap π * exceptionalIdeal π Z ^ orderVal) :
    BoundaryFactorization
      (List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z]) B' C A' := by
  have := hT.charZero
  have := hT.smooth
  have hCartier3 : isEffectiveCartierIdeal (exceptionalIdeal π Z) := exceptionalIdeal_isLocallyPrincipal hbl
  have hExceptionalMemBoundary : exceptionalIdeal π Z ∈
      List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z] := by
    simp
  have hStrictTransformMem : ∀ D₀ ∈ T.boundary, strictTransformIdeal π Z D₀ ∈
      List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z] := by
    intro D₀ hD0Mem2
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hD0Mem2, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (strictTransformIdeal π Z D₀).comap U.ι * (exceptionalIdeal π Z).comap U.ι ^ ε := by
    intro D₀ hD0Mem2 x'
    obtain ⟨U, ε, hxU, _, _, hIndexEq22⟩ :=
      hG.monomialData.geometrySpec T hT Z hSmooth31 hNormalCrossings2 X' π hbl D₀ hD0Mem2 x'
    exact ⟨U, ε, hxU, hIndexEq22⟩
  have hExtDeg : ∀ D₀ ∈ T.boundary,
      isLocallyMonomial (List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z])
        (D₀.comap π) := by
    intro D₀ hD0Mem2
    exact isLocallyMonomial_of_local_factorization _ _ _ _ (hStrictTransformMem D₀ hD0Mem2) hExceptionalMemBoundary (hfac D₀ hD0Mem2)
  have hTransformedMonomial : isLocallyMonomial (List.map (strictTransformIdeal π Z) T.boundary ++ [exceptionalIdeal π Z])
      (Mon.comap π) := by
    refine isLocallyMonomial_trans ?_ (hsplit.monomial.comap5 π)
    intro D hD
    obtain ⟨D₀, hD0Mem2, rfl⟩ := List.mem_map.1 hD
    exact hExtDeg D₀ hD0Mem2
  have key : exceptionalIdeal π Z ^ m * B' = exceptionalIdeal π Z ^ m * (C * A') := by
    rw [← mul_assoc (exceptionalIdeal π Z ^ m) C A', hC, hB', hsplit.eq_mul,
      Scheme.IdealSheafData.comap_mul,
      mul_assoc (Mon.comap π) (exceptionalIdeal π Z ^ orderVal) A', hA']
  refine ⟨(hCartier3.pow m).mul_left_cancel2 key, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ (↑(exceptionalIdeal π Z ^ m * C).support : Set ↥X') :=
      support_right_subset_support_mul _ C hx
    rw [hC] at hx1
    rcases support_mul_subset_union _ _ hx1 with h1 | h2
    · rw [comap_support_eq_preimage] at h1
      obtain ⟨D₀, hD0Mem2, hxD⟩ := Set.mem_iUnion₂.1 (hsplit.supportSubset h1)
      have hx' : x ∈ (↑((D₀.comap π)).support : Set ↥X') := by
        rw [comap_support_eq_preimage]
        exact hxD
      rcases support_subset_of_local_factorization _ _ _ (hfac D₀ hD0Mem2) hx' with h3 | h4
      · exact Set.mem_iUnion₂.2 ⟨_, hStrictTransformMem D₀ hD0Mem2, h3⟩
      · exact Set.mem_iUnion₂.2 ⟨_, hExceptionalMemBoundary, h4⟩
    · exact Set.mem_iUnion₂.2 ⟨_, hExceptionalMemBoundary, support_pow_subset _ _ h2⟩
  · rcases Nat.lt_or_ge orderVal m with hms | hms
    · have hsub : (↑Z.support : Set ↥T.scheme) ⊆ orderLocus Mon (m - orderVal) := by
        intro x hx
        refine (mem_order_locus_iff Mon (m - orderVal) x).2 ?_
        have h1 : (m : ℕ∞) ≤ orderAt orderBound5 x := (mem_order_locus_iff orderBound5 m x).1 (hSuppSub3 hx)
        rw [hsplit.order_at_eq_add T.structureMap2 x, hOrderLe x hx] at h1
        exact natSub_le_of_le_add h1
      have hle : Mon ≤ Z ^ (m - orderVal) :=
        le_center_pow_of_order_locus T.structureMap2 Z Mon T.boundary hNormalCrossings2 (m - orderVal) hsub
      have hPowMulEq : exceptionalIdeal π Z ^ (m - orderVal) * C = Mon.comap π := by
        refine (hCartier3.pow orderVal).mul_left_cancel2 ?_
        rw [← mul_assoc (exceptionalIdeal π Z ^ orderVal) (exceptionalIdeal π Z ^ (m - orderVal)) C,
          ← pow_add, Nat.add_sub_cancel' hms.le, hC,
          mul_comm (Mon.comap π) (exceptionalIdeal π Z ^ orderVal)]
      exact isLocallyMonomial_of_divided_pullback hG T hT Z hSmooth31 hNormalCrossings2 X' π hbl Mon
        hsplit.monomial (m - orderVal) hle C hPowMulEq
    · have hCEq : C = Mon.comap π * exceptionalIdeal π Z ^ (orderVal - m) := by
        refine (hCartier3.pow m).mul_left_cancel2 ?_
        rw [hC,
          ← mul_assoc (exceptionalIdeal π Z ^ m) (Mon.comap π)
            (exceptionalIdeal π Z ^ (orderVal - m)),
          mul_comm (exceptionalIdeal π Z ^ m) (Mon.comap π),
          mul_assoc (Mon.comap π) (exceptionalIdeal π Z ^ m)
            (exceptionalIdeal π Z ^ (orderVal - m)),
          ← pow_add, Nat.add_sub_cancel' hms]
      rw [hCEq]
      exact isLocallyMonomial_mul _ hTransformedMonomial (isLocallyMonomial_pow _ (isLocallyMonomial_of_mem hExceptionalMemBoundary) _)
  · rintro D hD hDMem hIrred15 hCD hMaximal16 hCA
    rcases List.mem_append.1 hD with hD' | hD'
    · obtain ⟨D₀, hD0Mem2, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨η', C0, hFormulaEq, _, hComponentAux3, _, hComponentFinal⟩ :=
        hG.boundary4 T hT Z hSmooth31 hNormalCrossings2 X' π hbl D₀ hD0Mem2 hDMem
          (isIrreducibleComponentOf_of_maximal hIrred15 hCD hMaximal16)
      obtain ⟨hc1, hSubset58, hc3⟩ := isIrreducibleComponentOf_elim hComponentAux3
      have hEtaMem11 : η' ∈ hDMem := by
        rw [hFormulaEq]
        exact subset_closure (Set.mem_singleton η')
      have h2 : η' ∈ (↑(targetIdeal2.comap π).support : Set ↥X') := by
        rw [← hA']
        exact support_right_subset_support_mul _ _ (hCA hEtaMem11)
      rw [comap_support_eq_preimage] at h2
      have hComponentSupport2 : C0 ⊆ (↑targetIdeal2.support : Set ↥T.scheme) := by
        rw [hComponentFinal]
        exact closure_minimal (Set.singleton_subset_iff.2 h2) targetIdeal2.support.2
      exact hsplit.minor2 D₀ hD0Mem2 C0 hc1 hSubset58 hc3 hComponentSupport2
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact hG.blowupComponent T hT Z hSmooth31 hNormalCrossings2 X' π hbl targetIdeal2 orderVal hOrderLe A' hA'
        hDMem (isIrreducibleComponentOf_of_maximal hIrred15 hCD hMaximal16) hCA

end MonomialTransform

end SchemeGeometry

end
