/- Reading edition
Constructs order-preserving matches between boundary lists differing by unit ideals and
proves invariance of the minimum cardinality, maximal generic order, selected locus and
center.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.M.MonomialBoundaryCenterSelection
import R.AdditionalResults.B.BoundaryIndexCodeOrdering
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace MonomialInvariant

structure BoundaryMatching {Y : Scheme.{u}} (L L' : List Y.IdealSheafData) where
  size : ℕ
  leftIndex : Fin size → Fin L.length
  rightIndex : Fin size → Fin L'.length
  leftStrictMono : StrictMono leftIndex
  rightStrictMono : StrictMono rightIndex
  get_eq : ∀ a : Fin size, L.get (leftIndex a) = L'.get (rightIndex a)
  indexCompatibility : ∀ i : Fin L.length, L.get i ≠ ⊤ → ∃ a : Fin size, leftIndex a = i
  indexAgreement : ∀ i : Fin L'.length, L'.get i ≠ ⊤ → ∃ a : Fin size, rightIndex a = i

namespace BoundaryMatching

def symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : BoundaryMatching L L') :
    BoundaryMatching L' L where
  size := h.size
  leftIndex := h.rightIndex
  rightIndex := h.leftIndex
  leftStrictMono := h.rightStrictMono
  rightStrictMono := h.leftStrictMono
  get_eq := fun a => (h.get_eq a).symm
  indexCompatibility := h.indexAgreement
  indexAgreement := h.indexCompatibility

def leftPreimage2 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : BoundaryMatching L L')
    (J : Finset (Fin L.length)) : Finset (Fin h.size) :=
  Finset.filter (fun a => h.leftIndex a ∈ J) Finset.univ

def mapIndices {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : BoundaryMatching L L')
    (J : Finset (Fin L.length)) : Finset (Fin L'.length) :=
  Finset.image h.rightIndex (h.leftPreimage2 J)

theorem mem_left_preimage_iff {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : BoundaryMatching L L')
    (J : Finset (Fin L.length)) (a : Fin h.size) :
    a ∈ h.leftPreimage2 J ↔ h.leftIndex a ∈ J := by
  constructor
  · intro ha
    exact (Finset.mem_filter.1 ha).2
  · intro ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩

theorem mem_transportedIndices_iff {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : BoundaryMatching L L')
    (J : Finset (Fin L.length)) (i : Fin L'.length) :
    i ∈ h.mapIndices J ↔ ∃ a : Fin h.size, h.rightIndex a = i ∧ h.leftIndex a ∈ J := by
  constructor
  · intro hi
    rcases Finset.mem_image.1 hi with ⟨a, ha, hai⟩
    exact ⟨a, hai, (h.mem_left_preimage_iff J a).1 ha⟩
  · rintro ⟨a, hai, haJ⟩
    exact Finset.mem_image.2 ⟨a, (h.mem_left_preimage_iff J a).2 haJ, hai⟩

theorem symm_symm2 {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (h : BoundaryMatching L L') :
    h.symm.symm = h := rfl

end BoundaryMatching

private def identityMatching {Y : Scheme.{u}} (L : List Y.IdealSheafData) : BoundaryMatching L L where
  size := L.length
  leftIndex := id
  rightIndex := id
  leftStrictMono := strictMono_id
  rightStrictMono := strictMono_id
  get_eq := fun _ => rfl
  indexCompatibility := fun i _ => ⟨i, rfl⟩
  indexAgreement := fun i _ => ⟨i, rfl⟩

private def consTopLeft {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') : BoundaryMatching ((⊤ : Y.IdealSheafData) :: L) L' where
  size := rel.size
  leftIndex := fun a => (rel.leftIndex a).succ
  rightIndex := rel.rightIndex
  leftStrictMono := fun a b hab => Fin.succ_lt_succ_iff.2 (rel.leftStrictMono hab)
  rightStrictMono := rel.rightStrictMono
  get_eq := fun a => rel.get_eq a
  indexCompatibility := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      exact absurd rfl h0
    · intro j hj
      obtain ⟨a, ha⟩ := rel.indexCompatibility j hj
      exact ⟨a, by rw [ha]⟩
  indexAgreement := rel.indexAgreement

private def consTopRight {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') : BoundaryMatching L ((⊤ : Y.IdealSheafData) :: L') :=
  (consTopLeft rel.symm).symm

private def consBoth {Y : Scheme.{u}} {L L' : List Y.IdealSheafData} (D : Y.IdealSheafData)
    (rel : BoundaryMatching L L') : BoundaryMatching (D :: L) (D :: L') where
  size := rel.size + 1
  leftIndex := Fin.cases 0 (fun b => (rel.leftIndex b).succ)
  rightIndex := Fin.cases 0 (fun b => (rel.rightIndex b).succ)
  leftStrictMono := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.leftStrictMono (Fin.succ_lt_succ_iff.1 hab))
  rightStrictMono := by
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · exact absurd hab (lt_irrefl _)
      · simp only [Fin.cases_zero, Fin.cases_succ]
        exact Fin.succ_pos _
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp at hab
      · simp only [Fin.cases_succ]
        exact Fin.succ_lt_succ_iff.2 (rel.rightStrictMono (Fin.succ_lt_succ_iff.1 hab))
  get_eq := by
    intro a
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · rfl
    · simp only [Fin.cases_succ]
      exact rel.get_eq a'
  indexCompatibility := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.indexCompatibility j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]
  indexAgreement := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro _
      exact ⟨0, rfl⟩
    · intro j hj
      obtain ⟨a, ha⟩ := rel.indexAgreement j hj
      refine ⟨a.succ, ?_⟩
      simp only [Fin.cases_succ]
      rw [ha]

private theorem matching_of_filter_eq_aux {Y : Scheme.{u}} (n : ℕ) :
    ∀ L L' : List Y.IdealSheafData, L.length + L'.length ≤ n →
      ResolutionProblem.removeUnitIdeals L = ResolutionProblem.removeUnitIdeals L' →
      Nonempty (BoundaryMatching L L') := by
  induction n with
  | zero =>
      intro L L' hlen _
      cases L with
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega
      | nil =>
          cases L' with
          | cons _ _ =>
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          | nil => exact ⟨identityMatching []⟩
  | succ n ih =>
      intro L L' hlen hRel
      cases L with
      | nil =>
          cases L' with
          | nil => exact ⟨identityMatching []⟩
          | cons D' t' =>
              by_cases hD' : D' = ⊤
              · subst hD'
                have hlen' : ([] : List Y.IdealSheafData).length + t'.length ≤ n := by
                  simp only [List.length_nil, List.length_cons] at hlen ⊢
                  omega
                have hListInvariantEq : ResolutionProblem.removeUnitIdeals ([] : List Y.IdealSheafData)
                    = ResolutionProblem.removeUnitIdeals t' := by
                  simpa [ResolutionProblem.removeUnitIdeals] using hRel
                obtain ⟨r⟩ := ih [] t' hlen' hListInvariantEq
                exact ⟨consTopRight r⟩
              · exfalso
                simp [ResolutionProblem.removeUnitIdeals, hD'] at hRel
      | cons D t =>
          by_cases hD : D = ⊤
          · subst hD
            have hlen' : t.length + L'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            have hListInvariantEq : ResolutionProblem.removeUnitIdeals t = ResolutionProblem.removeUnitIdeals L' := by
              simpa [ResolutionProblem.removeUnitIdeals] using hRel
            obtain ⟨r⟩ := ih t L' hlen' hListInvariantEq
            exact ⟨consTopLeft r⟩
          · cases L' with
            | nil =>
                exfalso
                simp [ResolutionProblem.removeUnitIdeals, hD] at hRel
            | cons D' t' =>
                by_cases hD' : D' = ⊤
                · subst hD'
                  have hlen' : (D :: t).length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen ⊢
                    omega
                  have hListInvariantEq : ResolutionProblem.removeUnitIdeals (D :: t)
                      = ResolutionProblem.removeUnitIdeals t' := by
                    simpa [ResolutionProblem.removeUnitIdeals, hD] using hRel
                  obtain ⟨r⟩ := ih (D :: t) t' hlen' hListInvariantEq
                  exact ⟨consTopRight r⟩
                · have hcons : D = D' ∧ ResolutionProblem.removeUnitIdeals t
                      = ResolutionProblem.removeUnitIdeals t' := by
                    simpa [ResolutionProblem.removeUnitIdeals, hD, hD'] using hRel
                  obtain ⟨rfl, hListInvariantEq⟩ := hcons
                  have hlen' : t.length + t'.length ≤ n := by
                    simp only [List.length_cons] at hlen
                    omega
                  obtain ⟨r⟩ := ih t t' hlen' hListInvariantEq
                  exact ⟨consBoth _ r⟩

theorem matching_of_boundary_equiv {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv L L') : Nonempty (BoundaryMatching L L') := by
  rw [ResolutionProblem.boundary_equiv_iff] at h
  exact matching_of_filter_eq_aux (L.length + L'.length) L L' le_rfl h

theorem boundary_equiv_refl {Y : Scheme.{u}} (L : List Y.IdealSheafData) :
    ResolutionProblem.BoundaryEquiv L L :=
  ResolutionProblem.BoundaryEquiv.refl2 L

theorem boundary_equiv_symm {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv L L') : ResolutionProblem.BoundaryEquiv L' L :=
  h.symm

theorem boundary_equiv_trans {Y : Scheme.{u}} {L L' L'' : List Y.IdealSheafData}
    (h : ResolutionProblem.BoundaryEquiv L L') (h' : ResolutionProblem.BoundaryEquiv L' L'') :
    ResolutionProblem.BoundaryEquiv L L'' :=
  h.trans h'

theorem boundary_equiv_append {Y : Scheme.{u}} {L₁ L₁' L₂ L₂' : List Y.IdealSheafData}
    (h₁ : ResolutionProblem.BoundaryEquiv L₁ L₁') (h₂ : ResolutionProblem.BoundaryEquiv L₂ L₂') :
    ResolutionProblem.BoundaryEquiv (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.append5 h₂

private theorem support_top_eq_empty {Y : Scheme.{u}} :
    (↑(⊤ : Y.IdealSheafData).support : Set ↥Y) = ∅ :=
  (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty
    (⊤ : Y.IdealSheafData)).1 rfl

private theorem selectedSup_eq_top_of_mem_top {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) {j : Fin L.length} (hj : j ∈ J) (hg : L.get j = ⊤) :
    boundaryIntersectionIdeal L J = ⊤ := by
  rw [boundary_intersection_ideal_eq]
  refine top_le_iff.mp ?_
  have h2 : L.get j ≤ ⨆ j' ∈ J, L.get j' :=
    le_iSup₂ (f := fun (j' : Fin L.length) (_ : j' ∈ J) => L.get j') j hj
  rw [hg] at h2
  exact h2

private theorem ne_top_of_component_mem {Y : Scheme.{u}} {L : List Y.IdealSheafData}
    {J : Finset (Fin L.length)} {C : Set ↥Y} (hC : C ∈ boundaryIntersectionComponents L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  intro j hj hg
  have h1 : boundaryIntersectionIdeal L J = ⊤ := selectedSup_eq_top_of_mem_top L J hj hg
  have h2 : C ⊆ (↑(boundaryIntersectionIdeal L J).support : Set ↥Y) := by
    simp only [boundaryIntersectionComponents, Set.mem_ofPred_eq] at hC
    exact hC.2.1
  rw [h1, support_top_eq_empty] at h2
  exact (boundary_component_is_irreducible hC).1.ne_empty (Set.subset_empty_iff.1 h2)

private theorem components_eq_of_selectedSup_eq {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (J : Finset (Fin L.length)) (J' : Finset (Fin L'.length))
    (hIndexEq22 : boundaryIntersectionIdeal L J = boundaryIntersectionIdeal L' J') : boundaryIntersectionComponents L J = boundaryIntersectionComponents L' J' := by
  unfold boundaryIntersectionComponents
  rw [hIndexEq22]

private theorem selectedSup_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (J : Finset (Fin L.length)) (hNotTop2 : ∀ j ∈ J, L.get j ≠ ⊤) :
    boundaryIntersectionIdeal L J = boundaryIntersectionIdeal L' (rel.mapIndices J) := by
  rw [boundary_intersection_ideal_eq, boundary_intersection_ideal_eq]
  apply le_antisymm
  · refine iSup₂_le fun j hj => ?_
    obtain ⟨a, ha⟩ := rel.indexCompatibility j (hNotTop2 j hj)
    have hmem : rel.rightIndex a ∈ rel.mapIndices J :=
      (rel.mem_transportedIndices_iff J _).2 ⟨a, rfl, by rw [ha]; exact hj⟩
    have h1 : L.get j = L'.get (rel.rightIndex a) := by
      rw [← ha]; exact rel.get_eq a
    rw [h1]
    exact le_iSup₂ (f := fun (i : Fin L'.length) (_ : i ∈ rel.mapIndices J) => L'.get i)
      (rel.rightIndex a) hmem
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨a, hai, haJ⟩ := (rel.mem_transportedIndices_iff J i).1 hi
    have h1 : L'.get i = L.get (rel.leftIndex a) := by
      rw [← hai]; exact (rel.get_eq a).symm
    rw [h1]
    exact le_iSup₂ (f := fun (j : Fin L.length) (_ : j ∈ J) => L.get j) (rel.leftIndex a) haJ

private theorem left_image_matchedIndices {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (J : Finset (Fin L.length)) (hNotTop2 : ∀ j ∈ J, L.get j ≠ ⊤) :
    Finset.image rel.leftIndex (rel.leftPreimage2 J) = J := by
  ext j
  constructor
  · intro hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
    exact (rel.mem_left_preimage_iff J a).1 ha
  · intro hj
    obtain ⟨a, ha⟩ := rel.indexCompatibility j (hNotTop2 j hj)
    refine Finset.mem_image.2 ⟨a, ?_, ha⟩
    exact (rel.mem_left_preimage_iff J a).2 (by rw [ha]; exact hj)

private theorem card_transportedIndices {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (J : Finset (Fin L.length)) (hNotTop2 : ∀ j ∈ J, L.get j ≠ ⊤) :
    (rel.mapIndices J).card = J.card := by
  have h1 : (rel.mapIndices J).card = (rel.leftPreimage2 J).card :=
    Finset.card_image_of_injective _ rel.rightStrictMono.injective
  have h2 : (Finset.image rel.leftIndex (rel.leftPreimage2 J)).card = (rel.leftPreimage2 J).card :=
    Finset.card_image_of_injective _ rel.leftStrictMono.injective
  rw [left_image_matchedIndices rel J hNotTop2] at h2
  rw [h1, ← h2]

private theorem candidate_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') {I : Y.IdealSheafData} {m r : ℕ} {J : Finset (Fin L.length)}
    {C : Set ↥Y} (hc : IsEligibleBoundaryComponent I m L r J C) : IsEligibleBoundaryComponent I m L' r (rel.mapIndices J) C := by
  unfold IsEligibleBoundaryComponent at hc ⊢
  obtain ⟨hcard, hC, horder⟩ := hc
  have hNotTop2 : ∀ j ∈ J, L.get j ≠ ⊤ := ne_top_of_component_mem hC
  refine ⟨?_, ?_, horder⟩
  · rw [card_transportedIndices rel J hNotTop2]
    exact hcard
  · rw [← components_eq_of_selectedSup_eq J (rel.mapIndices J) (selectedSup_transport rel J hNotTop2)]
    exact hC

private theorem minCard_eq_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    minBoundaryCardinality I m L = minBoundaryCardinality I m L' := by
  have hSetEq2 : {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y),
        IsEligibleBoundaryComponent I m L r J C}
      = {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L'.length)) (C : Set ↥Y),
        IsEligibleBoundaryComponent I m L' r J C} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.mapIndices J, C, candidate_transport rel hc⟩
    · rintro ⟨hr, J, C, hc⟩
      exact ⟨hr, rel.symm.mapIndices J, C, candidate_transport rel.symm hc⟩
  unfold minBoundaryCardinality
  exact congrArg sInf hSetEq2

private theorem genericOrder_sup_le_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (I : Y.IdealSheafData) (m r : ℕ) :
    (⨆ (J : Finset (Fin L.length)) (C : Set ↥Y) (_ : IsEligibleBoundaryComponent I m L r J C), genericOrder I C) ≤
      ⨆ (J : Finset (Fin L'.length)) (C : Set ↥Y) (_ : IsEligibleBoundaryComponent I m L' r J C),
        genericOrder I C := by
  refine iSup_le fun J => iSup_le fun C => iSup_le fun hc => ?_
  exact le_iSup_of_le (rel.mapIndices J)
    (le_iSup_of_le C (le_iSup_of_le (candidate_transport rel hc) le_rfl))

private theorem exponentR_eq_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    maxGenericOrder I m L = maxGenericOrder I m L' := by
  have hBoundaryCard : minBoundaryCardinality I m L = minBoundaryCardinality I m L' := minCard_eq_of_matching rel I m
  unfold maxGenericOrder
  rw [hBoundaryCard]
  exact le_antisymm (genericOrder_sup_le_of_matching rel I m _) (genericOrder_sup_le_of_matching rel.symm I m _)

private theorem ne_top_of_maximizingPair {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (hIndexJ : AttainsMaxGenericOrder I m L J) :
    ∀ j ∈ J, L.get j ≠ ⊤ := by
  unfold AttainsMaxGenericOrder at hIndexJ
  obtain ⟨C, hc, -⟩ := hIndexJ
  unfold IsEligibleBoundaryComponent at hc
  exact ne_top_of_component_mem hc.2.1

private theorem card_of_maximizingPair {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (hIndexJ : AttainsMaxGenericOrder I m L J) :
    J.card = minBoundaryCardinality I m L := by
  unfold AttainsMaxGenericOrder at hIndexJ
  obtain ⟨C, hc, -⟩ := hIndexJ
  unfold IsEligibleBoundaryComponent at hc
  exact hc.1

private theorem maximizingPair_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (I : Y.IdealSheafData) (m : ℕ) {J : Finset (Fin L.length)}
    (hIndexJ : AttainsMaxGenericOrder I m L J) : AttainsMaxGenericOrder I m L' (rel.mapIndices J) := by
  unfold AttainsMaxGenericOrder at hIndexJ ⊢
  obtain ⟨C, hc, hSplit23⟩ := hIndexJ
  refine ⟨C, ?_, ?_⟩
  · rw [← minCard_eq_of_matching rel I m]
    exact candidate_transport rel hc
  · rw [hSplit23]
    exact exponentR_eq_of_matching rel I m

private theorem chosenIndices_maximal_of_exists {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J) :
    AttainsMaxGenericOrder I m L (selectedBoundaryIndices I m L) ∧
      ∀ K : Finset (Fin L.length), AttainsMaxGenericOrder I m L K →
        boundaryIndexCode K ≤ boundaryIndexCode (selectedBoundaryIndices I m L) := by
  have hCardSet : ({c : ℕ | ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J ∧
      boundaryIndexCode J = c}).Nonempty := by
    obtain ⟨J, hIndexJ⟩ := hex
    exact ⟨boundaryIndexCode J, J, hIndexJ, rfl⟩
  have hbdd : BddAbove {c : ℕ | ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J ∧
      boundaryIndexCode J = c} := by
    refine ⟨∑ j : Fin L.length, 2 ^ (L.length - 1 - (j : ℕ)), ?_⟩
    rintro c ⟨J, -, rfl⟩
    unfold boundaryIndexCode
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ J)
  have hmem : maxBoundaryIndexCode I m L ∈ {c : ℕ | ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J ∧
      boundaryIndexCode J = c} := by
    unfold maxBoundaryIndexCode
    exact Nat.sSup_mem hCardSet hbdd
  obtain ⟨J₀, hJ₀, hJZeroEq⟩ := hmem
  have hMaximizerExists : ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J ∧ boundaryIndexCode J = maxBoundaryIndexCode I m L :=
    ⟨J₀, hJ₀, hJZeroEq⟩
  have hch : selectedBoundaryIndices I m L = hMaximizerExists.choose := by
    unfold selectedBoundaryIndices
    exact dif_pos hMaximizerExists
  have hspec := hMaximizerExists.choose_spec
  rw [← hch] at hspec
  refine ⟨hspec.1, fun K hK => ?_⟩
  rw [hspec.2]
  unfold maxBoundaryIndexCode
  exact le_csSup hbdd ⟨K, hK, rfl⟩

private theorem chosenIndices_empty_of_not_exists {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (hex : ¬ ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J) :
    selectedBoundaryIndices I m L = ∅ := by
  have hno : ¬ ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J ∧ boundaryIndexCode J = maxBoundaryIndexCode I m L := by
    rintro ⟨J, hIndexJ, -⟩
    exact hex ⟨J, hIndexJ⟩
  unfold selectedBoundaryIndices
  exact dif_neg hno

private theorem chosenIndices_eq_of_maximal {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) {J : Finset (Fin L.length)} (hIndexJ : AttainsMaxGenericOrder I m L J)
    (hmax : ∀ K : Finset (Fin L.length), AttainsMaxGenericOrder I m L K → boundaryIndexCode K ≤ boundaryIndexCode J) :
    selectedBoundaryIndices I m L = J := by
  obtain ⟨hb, hMaximal17⟩ := chosenIndices_maximal_of_exists I m L ⟨J, hIndexJ⟩
  have h1 : boundaryIndexCode (selectedBoundaryIndices I m L) = boundaryIndexCode J :=
    le_antisymm (hmax _ hb) (hMaximal17 J hIndexJ)
  exact indexCode_injective h1

private theorem chosenIndices_ne_top {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : ∀ j ∈ selectedBoundaryIndices I m L, L.get j ≠ ⊤ := by
  by_cases hex : ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J
  · exact ne_top_of_maximizingPair I m L (chosenIndices_maximal_of_exists I m L hex).1
  · rw [chosenIndices_empty_of_not_exists I m L hex]
    intro j hj
    exact absurd hj (by simp)

private theorem binaryWeight_lt_transport_iff {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (J K : Finset (Fin L.length))
    (hIndexJ : ∀ j ∈ J, L.get j ≠ ⊤) (hK : ∀ j ∈ K, L.get j ≠ ⊤) (hcard : J.card = K.card) :
    boundaryIndexCode (rel.mapIndices K) < boundaryIndexCode (rel.mapIndices J) ↔
      boundaryIndexCode K < boundaryIndexCode J := by
  have hCardEq : (rel.mapIndices J).card = (rel.mapIndices K).card := by
    rw [card_transportedIndices rel J hIndexJ, card_transportedIndices rel K hK]
    exact hcard
  have e1 := indexCode_lt_iff_lex (rel.mapIndices J) (rel.mapIndices K) hCardEq
  have e2 := indexCode_lt_iff_lex J K hcard
  have htJ : rel.mapIndices J = Finset.image rel.rightIndex (rel.leftPreimage2 J) := rfl
  have hImageEq : rel.mapIndices K = Finset.image rel.rightIndex (rel.leftPreimage2 K) := rfl
  have hA := lex_sortedVals_image_iff rel.rightIndex rel.rightStrictMono
    (rel.leftPreimage2 J) (rel.leftPreimage2 K)
  have hB := lex_sortedVals_image_iff rel.leftIndex rel.leftStrictMono
    (rel.leftPreimage2 J) (rel.leftPreimage2 K)
  rw [left_image_matchedIndices rel J hIndexJ, left_image_matchedIndices rel K hK] at hB
  rw [e1, e2, htJ, hImageEq, hA, hB]

private theorem transport_symm_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (K : Finset (Fin L'.length)) (hK : ∀ i ∈ K, L'.get i ≠ ⊤) :
    rel.mapIndices (rel.symm.mapIndices K) = K := by
  ext i
  constructor
  · intro hi
    obtain ⟨a, hai, haK⟩ := (rel.mem_transportedIndices_iff _ i).1 hi
    obtain ⟨b, hb1, hb2⟩ := (BoundaryMatching.mem_transportedIndices_iff rel.symm K (rel.leftIndex a)).1 haK
    have hba : b = a := rel.leftStrictMono.injective hb1
    subst hba
    rw [← hai]
    exact hb2
  · intro hi
    obtain ⟨a, ha⟩ := rel.indexAgreement i (hK i hi)
    refine (rel.mem_transportedIndices_iff _ i).2 ⟨a, ha, ?_⟩
    refine (BoundaryMatching.mem_transportedIndices_iff rel.symm K (rel.leftIndex a)).2 ⟨a, rfl, ?_⟩
    show rel.rightIndex a ∈ K
    rw [ha]
    exact hi

private theorem chosenIndices_transport {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    selectedBoundaryIndices I m L' = rel.mapIndices (selectedBoundaryIndices I m L) := by
  by_cases hex : ∃ J : Finset (Fin L.length), AttainsMaxGenericOrder I m L J
  · obtain ⟨hMaxPair, hMaximal17⟩ := chosenIndices_maximal_of_exists I m L hex
    refine chosenIndices_eq_of_maximal I m L' (maximizingPair_transport rel I m hMaxPair) ?_
    intro K hK
    have hK0 : AttainsMaxGenericOrder I m L (rel.symm.mapIndices K) := maximizingPair_transport rel.symm I m hK
    have hRoundTrip : rel.mapIndices (rel.symm.mapIndices K) = K :=
      transport_symm_transport rel K (ne_top_of_maximizingPair I m L' hK)
    have hcard : (rel.symm.mapIndices K).card = (selectedBoundaryIndices I m L).card := by
      rw [card_of_maximizingPair I m L hK0, card_of_maximizingPair I m L hMaxPair]
    have hlt := binaryWeight_lt_transport_iff rel (rel.symm.mapIndices K) (selectedBoundaryIndices I m L)
      (ne_top_of_maximizingPair I m L hK0) (ne_top_of_maximizingPair I m L hMaxPair) hcard
    have hnot : ¬ (boundaryIndexCode (selectedBoundaryIndices I m L) < boundaryIndexCode (rel.symm.mapIndices K)) :=
      not_lt.2 (hMaximal17 _ hK0)
    have hNotLt : ¬ (boundaryIndexCode (rel.mapIndices (selectedBoundaryIndices I m L)) <
        boundaryIndexCode (rel.mapIndices (rel.symm.mapIndices K))) := fun hc => hnot (hlt.1 hc)
    rw [hRoundTrip] at hNotLt
    exact not_lt.1 hNotLt
  · have hex' : ¬ ∃ J : Finset (Fin L'.length), AttainsMaxGenericOrder I m L' J := by
      rintro ⟨J, hIndexJ⟩
      exact hex ⟨rel.symm.mapIndices J, maximizingPair_transport rel.symm I m hIndexJ⟩
    rw [chosenIndices_empty_of_not_exists I m L' hex', chosenIndices_empty_of_not_exists I m L hex]
    symm
    ext i
    constructor
    · intro hi
      obtain ⟨a, -, ha⟩ := (rel.mem_transportedIndices_iff _ i).1 hi
      exact absurd ha (by simp)
    · intro hi
      exact absurd hi (by simp)

private theorem selectedLocus_eq_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    selectedComponentUnion I m L = selectedComponentUnion I m L' := by
  have hBoundaryCard := minCard_eq_of_matching rel I m
  have hmax := exponentR_eq_of_matching rel I m
  have hch := chosenIndices_transport rel I m
  have hNotTop2 := chosenIndices_ne_top I m L
  have hSymmRoundTrip : rel.symm.mapIndices (rel.mapIndices (selectedBoundaryIndices I m L)) = selectedBoundaryIndices I m L :=
    transport_symm_transport rel.symm (selectedBoundaryIndices I m L) hNotTop2
  have hSetEq2 : {C : Set ↥Y | IsEligibleBoundaryComponent I m L (minBoundaryCardinality I m L) (selectedBoundaryIndices I m L) C ∧
        genericOrder I C = maxGenericOrder I m L}
      = {C : Set ↥Y | IsEligibleBoundaryComponent I m L' (minBoundaryCardinality I m L') (selectedBoundaryIndices I m L') C ∧
        genericOrder I C = maxGenericOrder I m L'} := by
    ext C
    simp only [Set.mem_ofPred_eq]
    rw [hch, ← hBoundaryCard, ← hmax]
    constructor
    · rintro ⟨hc, hSplit23⟩
      exact ⟨candidate_transport rel hc, hSplit23⟩
    · rintro ⟨hc, hSplit23⟩
      refine ⟨?_, hSplit23⟩
      have h2 := candidate_transport rel.symm hc
      rwa [hSymmRoundTrip] at h2
  unfold selectedComponentUnion
  exact congrArg Set.sUnion hSetEq2

private theorem openImageIdeal_congr {Y : Scheme.{u}} {M M' : Y.IdealSheafData} {S S' : Set ↥Y}
    (hM : M = M') (hS : S = S')
    (h : IsOpen (⇑M.subschemeι ⁻¹' S)) (h' : IsOpen (⇑M'.subschemeι ⁻¹' S')) :
    openImageIdeal M.subschemeι (⇑M.subschemeι ⁻¹' S) h
      = openImageIdeal M'.subschemeι (⇑M'.subschemeι ⁻¹' S') h' := by
  subst hM
  subst hS
  rfl

private theorem centerIdeal_eq_of_matching {Y : Scheme.{u}} {L L' : List Y.IdealSheafData}
    (rel : BoundaryMatching L L') (I : Y.IdealSheafData) (m : ℕ) :
    selectedBoundaryCenter I m L = selectedBoundaryCenter I m L' := by
  have hBoundaryCard := minCard_eq_of_matching rel I m
  have hRelSpec := selectedLocus_eq_of_matching rel I m
  have hint : boundaryIntersectionIdeal L (selectedBoundaryIndices I m L) = boundaryIntersectionIdeal L' (selectedBoundaryIndices I m L') := by
    rw [chosenIndices_transport rel I m]
    exact selectedSup_transport rel (selectedBoundaryIndices I m L) (chosenIndices_ne_top I m L)
  have hiff : (minBoundaryCardinality I m L ≠ 0 ∧
        IsOpen (⇑(boundaryIntersectionIdeal L (selectedBoundaryIndices I m L)).subschemeι ⁻¹' selectedComponentUnion I m L))
      ↔ (minBoundaryCardinality I m L' ≠ 0 ∧
        IsOpen (⇑(boundaryIntersectionIdeal L' (selectedBoundaryIndices I m L')).subschemeι ⁻¹' selectedComponentUnion I m L')) := by
    rw [hBoundaryCard, hint, hRelSpec]
  unfold selectedBoundaryCenter
  by_cases hc : minBoundaryCardinality I m L ≠ 0 ∧
      IsOpen (⇑(boundaryIntersectionIdeal L (selectedBoundaryIndices I m L)).subschemeι ⁻¹' selectedComponentUnion I m L)
  · rw [dif_pos hc, dif_pos (hiff.1 hc)]
    exact openImageIdeal_congr hint hRelSpec _ _
  · rw [dif_neg hc, dif_neg (fun hx => hc (hiff.2 hx))]

theorem minCard_eq_of_boundary_equiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : ResolutionProblem.BoundaryEquiv L L') :
    minBoundaryCardinality I m L = minBoundaryCardinality I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_equiv h
  exact minCard_eq_of_matching rel I m

theorem exponentR_eq_of_boundary_equiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : ResolutionProblem.BoundaryEquiv L L') :
    maxGenericOrder I m L = maxGenericOrder I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_equiv h
  exact exponentR_eq_of_matching rel I m

theorem selectedLocus_eq_of_boundary_equiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : ResolutionProblem.BoundaryEquiv L L') :
    selectedComponentUnion I m L = selectedComponentUnion I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_equiv h
  exact selectedLocus_eq_of_matching rel I m

theorem centerIdeal_eq_of_boundary_equiv {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : ResolutionProblem.BoundaryEquiv L L') :
    selectedBoundaryCenter I m L = selectedBoundaryCenter I m L' := by
  obtain ⟨rel⟩ := matching_of_boundary_equiv h
  exact centerIdeal_eq_of_matching rel I m

theorem centerIdeal_eq_of_equiv_of_finite {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    {L L' : List Y.IdealSheafData} (h : ResolutionProblem.BoundaryEquiv L L')
    (hFinite20 : {J : Finset (Fin L.length) | AttainsMaxGenericOrder I m L J}.Finite) :
    selectedBoundaryCenter I m L = selectedBoundaryCenter I m L' :=
  centerIdeal_eq_of_boundary_equiv I m h

end MonomialInvariant

end SchemeGeometry
