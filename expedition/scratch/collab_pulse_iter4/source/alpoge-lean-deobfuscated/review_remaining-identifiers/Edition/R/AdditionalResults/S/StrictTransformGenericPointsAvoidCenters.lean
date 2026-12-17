/- Reading edition
Tracks generic points of irreducible components through successive strict transforms and
proves that their images avoid every earlier blowup center under reducedness and
Noetherian hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupIsomorphismOffCenter
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem component_inter_dense_nonempty
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
    {V : Set X} (hV : Dense V) {C : Set X} (hC : C ∈ irreducibleComponents X) :
    (C ∩ V).Nonempty := by
  classical
  have hfin : (irreducibleComponents X).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hOthersFinite : (irreducibleComponents X \ {C}).Finite := hfin.subset (fun _ h => h.1)
  have hCIrreducible : IsIrreducible C := hC.1
  have hOtherComponentsClosed2 : IsClosed (⋃₀ (irreducibleComponents X \ {C})) := by
    rw [Set.sUnion_eq_biUnion]
    exact hOthersFinite.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents _ hC'.1
  have hNotSubsetOthers : ¬ C ⊆ ⋃₀ (irreducibleComponents X \ {C}) := by
    intro hsub
    have hCSubUnion : C ⊆ ⋃₀ (↑hOthersFinite.toFinset : Set (Set X)) := by
      rwa [Set.Finite.coe_toFinset]
    obtain ⟨z, hz, hzAux4⟩ := isIrreducible_iff_sUnion_isClosed.mp hCIrreducible hOthersFinite.toFinset
      (fun z hz => isClosed_of_mem_irreducibleComponents _ (hOthersFinite.mem_toFinset.mp hz).1) hCSubUnion
    have hz' : z ∈ irreducibleComponents X \ {C} := hOthersFinite.mem_toFinset.mp hz
    have hzIrreducible : IsIrreducible z := hz'.1.1
    have hzC : z ⊆ C := hC.2 hzIrreducible hzAux4
    exact hz'.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm hzC hzAux4))
  obtain ⟨x, hxC, hxF⟩ := Set.not_subset.mp hNotSubsetOthers
  have hComplSubC : (⋃₀ (irreducibleComponents X \ {C}))ᶜ ⊆ C := by
    intro y hy
    by_contra hyNotMem2
    have hCompNeC : irreducibleComponent y ≠ C := by
      intro h
      apply hyNotMem2
      rw [← h]
      exact mem_irreducibleComponent
    have hmem : irreducibleComponent y ∈ irreducibleComponents X \ {C} :=
      ⟨irreducibleComponent_mem_irreducibleComponents y,
        fun hmm => hCompNeC (Set.mem_singleton_iff.mp hmm)⟩
    exact hy (Set.mem_sUnion.mpr ⟨irreducibleComponent y, hmem, mem_irreducibleComponent⟩)
  obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp (hV x) _ hOtherComponentsClosed2.isOpen_compl hxF
  exact ⟨y, hComplSubC hyU, hyV⟩

namespace EmbeddedSequenceData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

variable (S : EmbeddedSequenceData k Y hDimY)

theorem strict_inclusion_closed_embedding (i : ℕ) :
    Topology.IsClosedEmbedding ⇑(S.strictInclusion i).base := by
  have hrange : Set.range ⇑(S.strictInclusion i).base
      = ((S.strictIdeal i).support : Set ↥(S.stageScheme i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  refine ⟨(S.strictInclusion i).isEmbedding, ?_⟩
  rw [hrange]
  exact (S.strictIdeal i).support.2

theorem strict_subscheme_noetherian_space
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (i : ℕ) (hi : i ≤ S.length3) :
    TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) := by
  have := hN i hi
  exact S.noetherianSpace_strictSubscheme i inferInstance

theorem generic_point_avoids_center (i : ℕ) (C : Set ↥(S.strictSubscheme i))
    (hC : C ∈ irreducibleComponents ↥(S.strictSubscheme i)) (hfr : C ∉ S.componentsInCenter i)
    (η : ↥(S.strictSubscheme i)) (hη : IsGenericPoint η C) :
    (S.strictInclusion i).base η ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
  intro hmem
  have hGeneric : closure ({η} : Set ↥(S.strictSubscheme i)) = C := hη
  have hclosed : IsClosed
      (⇑(S.strictInclusion i).base ⁻¹' ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) :=
    IsClosed.preimage (S.strictInclusion i).base.hom.continuous ((S.centerAt2 i).support).2
  have hEtaMemPreimage : η ∈ ⇑(S.strictInclusion i).base ⁻¹' ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) :=
    hmem
  have hsub : C ⊆ ⇑(S.strictInclusion i).base ⁻¹' ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
    rw [← hGeneric]
    exact hclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hEtaMemPreimage)
  exact hfr ((S.mem_componentsInCenter i C).mpr ⟨hC, Set.image_subset_iff.mpr hsub⟩)

theorem strict_range_eq_closure_preimage [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (i : ℕ) (hi : i < S.length3) :
    Set.range ⇑(S.strictInclusion (i + 1)).base =
      closure (⇑(S.stepMap3 i).base ⁻¹'
        (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i)))) := by
  have hNoetherianSucc : AlgebraicGeometry.IsNoetherian (S.stageScheme (i + 1)) := hN (i + 1) hi
  have hns : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (i + 1)) := inferInstance
  have hqc := S.quasiCompact_strictTransform_aux i hns
  have h1 : Set.range ⇑(S.strictInclusion (i + 1)).base
      = ((S.strictIdeal (i + 1)).support : Set ↥(S.stageScheme (i + 1))) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  rw [h1]
  exact strict_support_eq_closure_preimage (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i)

abbrev centerComplement (i : ℕ) : (S.stageScheme i).Opens := (S.centerAt2 i).support.compl

@[simp] theorem mem_center_complement_iff (i : ℕ) (x : ↥(S.stageScheme i)) :
    x ∈ S.centerComplement i ↔ x ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := Iff.rfl

theorem is_iso_step_on_center_complement (i : ℕ) (hi : i < S.length3) :
    CategoryTheory.IsIso (S.stepMap3 i ∣_ S.centerComplement i) := by
  have h : isBlowup (S.stepMap3 i) (S.centerAt2 i) :=
    S.blowupSequence.step_center_spec i hi
  have h1 := h.restrict2 (S.centerAt2 i).support.compl
  rw [comap_support_compl_eq_top (S.centerAt2 i)] at h1
  exact h1.isIso_of_top

def strictCenterComplement (i : ℕ) : (S.strictSubscheme i).Opens :=
  (TopologicalSpace.Opens.map (S.strictInclusion i).base).obj (S.centerComplement i)

@[simp] theorem mem_strict_center_complement_iff (i : ℕ) (x : ↥(S.strictSubscheme i)) :
    x ∈ S.strictCenterComplement i ↔
      (S.strictInclusion i).base x ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := Iff.rfl

theorem lift_generalization_off_center [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (i : ℕ) (hi : i < S.length3)
    (x : ↥(S.strictSubscheme (i + 1)))
    (hx : (S.strictInclusion i).base ((S.strictStep i).base x) ∉
      ((S.centerAt2 i).support : Set ↥(S.stageScheme i)))
    (ξ : ↥(S.strictSubscheme i)) (hξ : ξ ⤳ (S.strictStep i).base x) :
    ∃ z : ↥(S.strictSubscheme (i + 1)), z ⤳ x ∧ (S.strictStep i).base z = ξ := by
  classical
  have hRestrictIso : CategoryTheory.IsIso (S.stepMap3 i ∣_ S.centerComplement i) :=
    S.is_iso_step_on_center_complement i hi
  have hContinuous6 : Continuous ⇑(S.strictInclusion i).base := (S.strictInclusion i).base.hom.continuous
  have hPreimageInclusionContinuous : Continuous ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base :=
    (Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base.hom.continuous
  have hInvContinuous : Continuous ⇑(CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base :=
    (CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base.hom.continuous
  have hcomm : ∀ w : ↥(S.strictSubscheme (i + 1)),
      (S.strictInclusion i).base ((S.strictStep i).base w)
        = (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base w) := by
    intro w
    have h2 : (S.strictStep i ≫ S.strictInclusion i).base w
        = (S.strictInclusion (i + 1) ≫ S.stepMap3 i).base w := by
      rw [S.strictStep_comm i]
    exact h2
  have hRange4 : Set.range ⇑(S.strictInclusion i).base
      = ((S.strictIdeal i).support : Set ↥(S.stageScheme i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have hRangeEqPre : Set.range ⇑(S.strictInclusion (i + 1)).base
      = closure (⇑(S.stepMap3 i).base ⁻¹'
        (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i)))) :=
    S.strict_range_eq_closure_preimage hN i hi
  have hNextClosedEmbedding : Topology.IsClosedEmbedding ⇑(S.strictInclusion (i + 1)).base :=
    S.strict_inclusion_closed_embedding (i + 1)
  have hEmbeddingSpec : Topology.IsClosedEmbedding ⇑(S.strictInclusion i).base := S.strict_inclusion_closed_embedding i
  have hRangeEq : Set.range ⇑(Scheme.Opens.ι (S.centerComplement i)).base
      = ((S.centerComplement i : (S.stageScheme i).Opens) : Set ↥(S.stageScheme i)) := by
    rw [Scheme.Opens.range_ι]
  have hRangeBound5 : Set.range ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base
      = ((S.stepMap3 i ⁻¹ᵁ S.centerComplement i : (S.stageScheme (i + 1)).Opens) :
          Set ↥(S.stageScheme (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have hIotaInj : Function.Injective ⇑(Scheme.Opens.ι (S.centerComplement i)).base :=
    (Scheme.Opens.ι (S.centerComplement i)).isEmbedding.injective
  have hInclusionOpen : IsOpenMap ⇑(Scheme.Opens.ι (S.centerComplement i)).base := by
    refine (Scheme.Opens.ι (S.centerComplement i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [hRangeEq]
    exact (S.centerComplement i).2
  have hPreimagePoint : ∀ w : ↥((S.stepMap3 i ⁻¹ᵁ S.centerComplement i).toScheme),
      (Scheme.Opens.ι (S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base w)
        = (S.stepMap3 i).base
          ((Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base w) := by
    intro w
    have h2 : ((S.stepMap3 i ∣_ S.centerComplement i) ≫
          Scheme.Opens.ι (S.centerComplement i)).base w
        = (Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i) ≫ S.stepMap3 i).base w := by
      rw [morphismRestrict_ι]
    exact h2
  have hInv5 : ∀ y : ↥((S.centerComplement i).toScheme),
      (S.stepMap3 i ∣_ S.centerComplement i).base
          ((CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i) ≫
        (S.stepMap3 i ∣_ S.centerComplement i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have hPreimagePointAux : ∀ w : ↥((S.stepMap3 i ⁻¹ᵁ S.centerComplement i).toScheme),
      (CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base w) = w := by
    intro w
    have h2 : ((S.stepMap3 i ∣_ S.centerComplement i) ≫
        CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base w = w := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.stageScheme i),
      c ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) →
      ∃ c' : ↥(S.stageScheme (i + 1)), (S.stepMap3 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.centerComplement i)).base := by
      rw [hRangeEq]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base
      ((CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base y), ?_⟩
    rw [← hPreimagePoint, hInv5, hy]
  have hK2 : ∀ c' e' : ↥(S.stageScheme (i + 1)),
      (S.stepMap3 i).base c' ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) →
      (S.stepMap3 i).base e' ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) →
      (S.stepMap3 i).base e'
          ∈ closure ({(S.stepMap3 i).base c'} : Set ↥(S.stageScheme i)) →
      e' ∈ closure ({c'} : Set ↥(S.stageScheme (i + 1))) := by
    intro c' e' hc' hcMemPreimage homogeneous_eq_span_variable_pow
    have hMemRange14 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base := by
      rw [hRangeBound5]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base := by
      rw [hRangeBound5]
      exact hcMemPreimage
    obtain ⟨w₁, hw₁⟩ := hMemRange14
    obtain ⟨w₂, hw₂⟩ := he''
    have hBaseEq12 : (Scheme.Opens.ι (S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base w₂)
        ∈ closure ({(Scheme.Opens.ι (S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base w₁)} : Set ↥(S.stageScheme i)) := by
      rw [hPreimagePoint w₂, hPreimagePoint w₁, hw₁, hw₂]
      exact homogeneous_eq_span_variable_pow
    have hMemOpenClosure := IsOpenMap.mem_closure_singleton_of_injective hInclusionOpen hIotaInj hBaseEq12
    have hMemInvClosure := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hMemOpenClosure).map hInvContinuous)
    rw [hPreimagePointAux w₂, hPreimagePointAux w₁] at hMemInvClosure
    have hMemInclusionClosure := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hMemInvClosure).map hPreimageInclusionContinuous)
    rw [hw₁, hw₂] at hMemInclusionClosure
    exact hMemInclusionClosure
  have hMemClosure : (S.strictStep i).base x ∈ closure ({ξ} : Set ↥(S.strictSubscheme i)) :=
    specializes_iff_mem_closure.mp hξ
  have h1 : (S.strictInclusion i).base ((S.strictStep i).base x)
      ∈ closure ({(S.strictInclusion i).base ξ} : Set ↥(S.stageScheme i)) :=
    specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hMemClosure).map hContinuous6)
  have hNotMemSupport4 : (S.strictInclusion i).base ξ ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
    obtain ⟨t, htc, hMemSingleton2⟩ := (mem_closure_iff.mp h1)
      (((S.centerAt2 i).support : Set ↥(S.stageScheme i))ᶜ)
      ((S.centerAt2 i).support.2).isOpen_compl hx
    rw [Set.mem_singleton_iff] at hMemSingleton2
    rwa [hMemSingleton2] at htc
  obtain ⟨c', hc'⟩ := hK1 ((S.strictInclusion i).base ξ) hNotMemSupport4
  have hcPrime2 : c' ∈ ⇑(S.stepMap3 i).base ⁻¹'
      (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
        ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) := by
    have h5 : (S.stepMap3 i).base c' ∈ (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
        ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) := by
      rw [hc']
      refine ⟨?_, hNotMemSupport4⟩
      rw [← hRange4]
      exact Set.mem_range_self ξ
    exact h5
  have hCLe13 : c' ∈ Set.range ⇑(S.strictInclusion (i + 1)).base := by
    rw [hRangeEqPre]
    exact subset_closure hcPrime2
  obtain ⟨z, hz⟩ := hCLe13
  have hfz : (S.strictStep i).base z = ξ := by
    apply hEmbeddingSpec.injective
    rw [hcomm z, hz, hc']
  refine ⟨z, ?_, hfz⟩
  have hspec : (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base x)
      ∈ closure ({(S.stepMap3 i).base c'} : Set ↥(S.stageScheme i)) := by
    rw [hc', ← hcomm x]
    exact h1
  have hImageNotMem2 := hK2 c' ((S.strictInclusion (i + 1)).base x) (by rw [hc']; exact hNotMemSupport4)
    (by rw [← hcomm x]; exact hx) hspec
  rw [← hz] at hImageNotMem2
  exact hNextClosedEmbedding.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hImageNotMem2)

abbrev strictStepComplementPreimage (i : ℕ) : (S.strictSubscheme (i + 1)).Opens :=
  (TopologicalSpace.Opens.map (S.strictStep i).base).obj (S.strictCenterComplement i)

theorem mem_strict_step_complement_preimage (i : ℕ) (x : ↥(S.strictSubscheme (i + 1))) :
    x ∈ S.strictStepComplementPreimage i ↔
      (S.strictInclusion i).base ((S.strictStep i).base x) ∉
        ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := Iff.rfl

theorem strict_step_generic_point_image [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (i : ℕ) (hi : i < S.length3)
    (C : Set ↥(S.strictSubscheme (i + 1))) (hC : C ∈ irreducibleComponents ↥(S.strictSubscheme (i + 1)))
    (η : ↥(S.strictSubscheme (i + 1))) (hη : IsGenericPoint η C) :
    ∃ C' : Set ↥(S.strictSubscheme i), C' ∈ irreducibleComponents ↥(S.strictSubscheme i) ∧
      IsGenericPoint ((S.strictStep i).base η) C' ∧ C' ∉ S.componentsInCenter i := by
  classical
  have hStrictSuccNoeth : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme (i + 1)) :=
    S.strict_subscheme_noetherian_space hN (i + 1) hi
  have hRestrictIso : CategoryTheory.IsIso (S.stepMap3 i ∣_ S.centerComplement i) :=
    S.is_iso_step_on_center_complement i hi
  have hContinuous6 : Continuous ⇑(S.strictInclusion i).base := (S.strictInclusion i).base.hom.continuous
  have hTransitionContinuous : Continuous ⇑(S.strictStep i).base := (S.strictStep i).base.hom.continuous
  have hPreimageInclusionContinuous : Continuous ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base :=
    (Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base.hom.continuous
  have hInvContinuous : Continuous ⇑(CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base :=
    (CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base.hom.continuous
  have hcomm : ∀ x : ↥(S.strictSubscheme (i + 1)),
      (S.strictInclusion i).base ((S.strictStep i).base x)
        = (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base x) := by
    intro x
    have h2 : (S.strictStep i ≫ S.strictInclusion i).base x
        = (S.strictInclusion (i + 1) ≫ S.stepMap3 i).base x := by
      rw [S.strictStep_comm i]
    exact h2
  have hRange4 : Set.range ⇑(S.strictInclusion i).base
      = ((S.strictIdeal i).support : Set ↥(S.stageScheme i)) :=
    AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι ..
  have hRangeEqPre : Set.range ⇑(S.strictInclusion (i + 1)).base
      = closure (⇑(S.stepMap3 i).base ⁻¹'
        (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i)))) :=
    S.strict_range_eq_closure_preimage hN i hi
  have hNextClosedEmbedding : Topology.IsClosedEmbedding ⇑(S.strictInclusion (i + 1)).base :=
    S.strict_inclusion_closed_embedding (i + 1)
  have hEmbeddingSpec : Topology.IsClosedEmbedding ⇑(S.strictInclusion i).base := S.strict_inclusion_closed_embedding i
  have hRangeEq : Set.range ⇑(Scheme.Opens.ι (S.centerComplement i)).base
      = ((S.centerComplement i : (S.stageScheme i).Opens) : Set ↥(S.stageScheme i)) := by
    rw [Scheme.Opens.range_ι]
  have hRangeBound5 : Set.range ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base
      = ((S.stepMap3 i ⁻¹ᵁ S.centerComplement i : (S.stageScheme (i + 1)).Opens) :
          Set ↥(S.stageScheme (i + 1))) := by
    rw [Scheme.Opens.range_ι]
  have hIotaInj : Function.Injective ⇑(Scheme.Opens.ι (S.centerComplement i)).base :=
    (Scheme.Opens.ι (S.centerComplement i)).isEmbedding.injective
  have hInclusionOpen : IsOpenMap ⇑(Scheme.Opens.ι (S.centerComplement i)).base := by
    refine (Scheme.Opens.ι (S.centerComplement i)).isEmbedding.toIsInducing.isOpenMap ?_
    rw [hRangeEq]
    exact (S.centerComplement i).2
  have hPreimagePoint : ∀ x : ↥((S.stepMap3 i ⁻¹ᵁ S.centerComplement i).toScheme),
      (Scheme.Opens.ι (S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base x)
        = (S.stepMap3 i).base
          ((Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base x) := by
    intro x
    have h2 : ((S.stepMap3 i ∣_ S.centerComplement i) ≫
          Scheme.Opens.ι (S.centerComplement i)).base x
        = (Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i) ≫ S.stepMap3 i).base x := by
      rw [morphismRestrict_ι]
    exact h2
  have hInv5 : ∀ y : ↥((S.centerComplement i).toScheme),
      (S.stepMap3 i ∣_ S.centerComplement i).base
          ((CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base y) = y := by
    intro y
    have h2 : (CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i) ≫
        (S.stepMap3 i ∣_ S.centerComplement i)).base y = y := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      simp
    exact h2
  have hPreimagePointAux : ∀ x : ↥((S.stepMap3 i ⁻¹ᵁ S.centerComplement i).toScheme),
      (CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base x) = x := by
    intro x
    have h2 : ((S.stepMap3 i ∣_ S.centerComplement i) ≫
        CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base x = x := by
      rw [CategoryTheory.IsIso.hom_inv_id]
      simp
    exact h2
  have hK1 : ∀ c : ↥(S.stageScheme i),
      c ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) →
      ∃ c' : ↥(S.stageScheme (i + 1)), (S.stepMap3 i).base c' = c := by
    intro c hc
    have hcU : c ∈ Set.range ⇑(Scheme.Opens.ι (S.centerComplement i)).base := by
      rw [hRangeEq]
      exact hc
    obtain ⟨y, hy⟩ := hcU
    refine ⟨(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base
      ((CategoryTheory.inv (S.stepMap3 i ∣_ S.centerComplement i)).base y), ?_⟩
    rw [← hPreimagePoint, hInv5, hy]
  have hK2 : ∀ c' e' : ↥(S.stageScheme (i + 1)),
      (S.stepMap3 i).base c' ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) →
      (S.stepMap3 i).base e' ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) →
      (S.stepMap3 i).base e'
          ∈ closure ({(S.stepMap3 i).base c'} : Set ↥(S.stageScheme i)) →
      e' ∈ closure ({c'} : Set ↥(S.stageScheme (i + 1))) := by
    intro c' e' hc' hcMemPreimage homogeneous_eq_span_variable_pow
    have hMemRange14 : c' ∈ Set.range ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base := by
      rw [hRangeBound5]
      exact hc'
    have he'' : e' ∈ Set.range ⇑(Scheme.Opens.ι (S.stepMap3 i ⁻¹ᵁ S.centerComplement i)).base := by
      rw [hRangeBound5]
      exact hcMemPreimage
    obtain ⟨x, hx⟩ := hMemRange14
    obtain ⟨w, hw⟩ := he''
    have hBaseEq12 : (Scheme.Opens.ι (S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base w)
        ∈ closure ({(Scheme.Opens.ι (S.centerComplement i)).base
          ((S.stepMap3 i ∣_ S.centerComplement i).base x)} : Set ↥(S.stageScheme i)) := by
      rw [hPreimagePoint w, hPreimagePoint x, hx, hw]
      exact homogeneous_eq_span_variable_pow
    have hMemOpenClosure := IsOpenMap.mem_closure_singleton_of_injective hInclusionOpen hIotaInj hBaseEq12
    have hMemInvClosure := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hMemOpenClosure).map hInvContinuous)
    rw [hPreimagePointAux w, hPreimagePointAux x] at hMemInvClosure
    have hMemInclusionClosure := specializes_iff_mem_closure.mp
      ((specializes_iff_mem_closure.mpr hMemInvClosure).map hPreimageInclusionContinuous)
    rw [hx, hw] at hMemInclusionClosure
    exact hMemInclusionClosure
  have hPreimageDiff : (⇑(S.stepMap3 i).base ⁻¹'
        (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i))))
      ⊆ ⇑(S.strictInclusion (i + 1)).base ''
        (↑(S.strictStepComplementPreimage i) : Set ↥(S.strictSubscheme (i + 1))) := by
    intro w hw
    have hwr : w ∈ Set.range ⇑(S.strictInclusion (i + 1)).base := by
      rw [hRangeEqPre]
      exact subset_closure hw
    obtain ⟨a, ha⟩ := hwr
    refine ⟨a, ?_, ha⟩
    refine (S.mem_strict_step_complement_preimage i a).mpr ?_
    rw [hcomm a, ha]
    exact hw.2
  have hOpenDense : Dense (↑(S.strictStepComplementPreimage i) : Set ↥(S.strictSubscheme (i + 1))) := by
    intro x
    have h2 := closure_mono hPreimageDiff
    rw [← hRangeEqPre] at h2
    have h3 := h2 (Set.mem_range_self x)
    rw [hNextClosedEmbedding.closure_image_eq] at h3
    obtain ⟨y, hy, hyx⟩ := h3
    rwa [hNextClosedEmbedding.injective hyx] at hy
  have hNotMemSupport : (S.strictInclusion i).base ((S.strictStep i).base η)
      ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
    obtain ⟨y, hyNotMem2, hyV⟩ :=
      component_inter_dense_nonempty hOpenDense hC
    have hyc : y ∈ closure ({η} : Set ↥(S.strictSubscheme (i + 1))) := by
      rw [hη]
      exact hyNotMem2
    obtain ⟨z, hzV, hzMem4⟩ :=
      (mem_closure_iff.mp hyc) (↑(S.strictStepComplementPreimage i) : Set ↥(S.strictSubscheme (i + 1)))
        (S.strictStepComplementPreimage i).2 hyV
    rw [Set.mem_singleton_iff] at hzMem4
    rw [hzMem4] at hzV
    exact (S.mem_strict_step_complement_preimage i η).mp hzV
  have hGenericMin : ∀ ξ : ↥(S.strictSubscheme i),
      (S.strictStep i).base η ∈ closure ({ξ} : Set ↥(S.strictSubscheme i)) →
      ∃ z : ↥(S.strictSubscheme (i + 1)), (S.strictStep i).base z = ξ ∧
        η ∈ closure ({z} : Set ↥(S.strictSubscheme (i + 1))) := by
    intro ξ hmem
    have h1 : (S.strictInclusion i).base ((S.strictStep i).base η)
        ∈ closure ({(S.strictInclusion i).base ξ} : Set ↥(S.stageScheme i)) :=
      specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr hmem).map hContinuous6)
    have hNotMemSupport4 : (S.strictInclusion i).base ξ ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
      obtain ⟨t, htc, hMemSingleton2⟩ := (mem_closure_iff.mp h1)
        (((S.centerAt2 i).support : Set ↥(S.stageScheme i))ᶜ)
        ((S.centerAt2 i).support.2).isOpen_compl hNotMemSupport
      rw [Set.mem_singleton_iff] at hMemSingleton2
      rwa [hMemSingleton2] at htc
    obtain ⟨c', hc'⟩ := hK1 ((S.strictInclusion i).base ξ) hNotMemSupport4
    have hcPrime2 : c' ∈ ⇑(S.stepMap3 i).base ⁻¹'
        (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) := by
      have h5 : (S.stepMap3 i).base c' ∈ (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) := by
        rw [hc']
        refine ⟨?_, hNotMemSupport4⟩
        rw [← hRange4]
        exact Set.mem_range_self ξ
      exact h5
    have hCLe13 : c' ∈ Set.range ⇑(S.strictInclusion (i + 1)).base := by
      rw [hRangeEqPre]
      exact subset_closure hcPrime2
    obtain ⟨z, hz⟩ := hCLe13
    have hfz : (S.strictStep i).base z = ξ := by
      apply hEmbeddingSpec.injective
      rw [hcomm z, hz, hc']
    refine ⟨z, hfz, ?_⟩
    have hspec : (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base η)
        ∈ closure ({(S.stepMap3 i).base c'} : Set ↥(S.stageScheme i)) := by
      rw [hc', ← hcomm η]
      exact h1
    have hImageNotMem2 := hK2 c' ((S.strictInclusion (i + 1)).base η) (by rw [hc']; exact hNotMemSupport4)
      (by rw [← hcomm η]; exact hNotMemSupport) hspec
    rw [← hz] at hImageNotMem2
    exact specializes_iff_mem_closure.mp
      (hNextClosedEmbedding.isInducing.specializes_iff.mp (specializes_iff_mem_closure.mpr hImageNotMem2))
  have hClosureEq2 : closure ({(S.strictStep i).base η} : Set ↥(S.strictSubscheme i))
      ∈ irreducibleComponents ↥(S.strictSubscheme i) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro D hD hsub
    obtain ⟨ξ, hξ⟩ := QuasiSober.sober hD.closure isClosed_closure
    have hEtaSpec : (S.strictStep i).base η ∈ closure ({ξ} : Set ↥(S.strictSubscheme i)) := by
      rw [hξ]
      exact subset_closure (hsub (subset_closure rfl))
    obtain ⟨z, hfz, hzClosure⟩ := hGenericMin ξ hEtaSpec
    have hzAux4 : C ⊆ closure ({z} : Set ↥(S.strictSubscheme (i + 1))) := by
      rw [← hη]
      exact closure_minimal (Set.singleton_subset_iff.mpr hzClosure) isClosed_closure
    have hzC : closure ({z} : Set ↥(S.strictSubscheme (i + 1))) ⊆ C :=
      hC.2 isIrreducible_singleton.closure hzAux4
    have hzMem4 : z ∈ closure ({η} : Set ↥(S.strictSubscheme (i + 1))) := by
      rw [hη]
      exact hzC (subset_closure rfl)
    have hXiMem : ξ ∈ closure ({(S.strictStep i).base η} : Set ↥(S.strictSubscheme i)) := by
      have hSpecMap := specializes_iff_mem_closure.mp
        ((specializes_iff_mem_closure.mpr hzMem4).map hTransitionContinuous)
      rwa [hfz] at hSpecMap
    intro d hd
    have hd' : d ∈ closure ({ξ} : Set ↥(S.strictSubscheme i)) := by
      rw [hξ]
      exact subset_closure hd
    exact closure_minimal (Set.singleton_subset_iff.mpr hXiMem) isClosed_closure hd'
  have hClosureEq : closure ({(S.strictStep i).base η} : Set ↥(S.strictSubscheme i))
      ∉ S.componentsInCenter i := by
    intro hfr
    have h2 := ((S.mem_componentsInCenter i _).mp hfr).2
    exact hNotMemSupport (h2 ⟨(S.strictStep i).base η, subset_closure rfl, rfl⟩)
  exact ⟨closure ({(S.strictStep i).base η} : Set ↥(S.strictSubscheme i)), hClosureEq2, rfl, hClosureEq⟩

def ambientStepComposite (j : ℕ) : (n : ℕ) → (S.stageScheme (j + n) ⟶ S.stageScheme j)
  | 0 => 𝟙 _
  | (n + 1) => S.stepMap3 (j + n) ≫ ambientStepComposite j n

@[simp] theorem ambient_step_composite_zero (j : ℕ) : S.ambientStepComposite j 0 = 𝟙 _ := rfl

@[simp] theorem ambient_step_composite_succ (j n : ℕ) :
    S.ambientStepComposite j (n + 1) = S.stepMap3 (j + n) ≫ S.ambientStepComposite j n := rfl

def strictStepComposite (j : ℕ) : (n : ℕ) → (S.strictSubscheme (j + n + 1) ⟶ S.strictSubscheme j)
  | 0 => S.strictStep j
  | (n + 1) => S.strictStep (j + n + 1) ≫ strictStepComposite j n

@[simp] theorem strict_step_composite_zero (j : ℕ) : S.strictStepComposite j 0 = S.strictStep j := rfl

@[simp] theorem strict_step_composite_succ (j n : ℕ) :
    S.strictStepComposite j (n + 1) = S.strictStep (j + n + 1) ≫ S.strictStepComposite j n := rfl

private def SurvivingGenericsAvoidCenter (i j : ℕ) (f : S.stageScheme i ⟶ S.stageScheme j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.strictSubscheme i), C ∉ S.componentsInCenter i →
    ∀ η : ↥(S.strictSubscheme i), IsGenericPoint η C →
      f.base ((S.strictInclusion i).base η) ∉ ((S.centerAt2 j).support : Set ↥(S.stageScheme j))

private def AllGenericsAvoidCenter (i j : ℕ) (f : S.stageScheme i ⟶ S.stageScheme j) : Prop :=
  ∀ C ∈ irreducibleComponents ↥(S.strictSubscheme i),
    ∀ η : ↥(S.strictSubscheme i), IsGenericPoint η C →
      f.base ((S.strictInclusion i).base η) ∉ ((S.centerAt2 j).support : Set ↥(S.stageScheme j))

private theorem surviving_generics_avoid_of_all (i j : ℕ)
    (f : S.stageScheme i ⟶ S.stageScheme j) (h : AllGenericsAvoidCenter S i j f) :
    SurvivingGenericsAvoidCenter S i j f := by
  intro C hC _ η hη
  exact h C hC η hη

private theorem all_generics_avoid_after_step [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ l ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme l)) (i j : ℕ) (hi : i < S.length3)
    (f : S.stageScheme i ⟶ S.stageScheme j) (hf : SurvivingGenericsAvoidCenter S i j f) :
    AllGenericsAvoidCenter S (i + 1) j (S.stepMap3 i ≫ f) := by
  intro C hC η hη
  obtain ⟨C', hC', hgen, hfr⟩ := S.strict_step_generic_point_image hN i hi C hC η hη
  have hnot := hf C' hC' hfr ((S.strictStep i).base η) hgen
  have hStepComm2 : (S.strictInclusion i).base ((S.strictStep i).base η)
      = (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base η) := by
    have h2 : (S.strictStep i ≫ S.strictInclusion i).base η
        = (S.strictInclusion (i + 1) ≫ S.stepMap3 i).base η := by
      rw [S.strictStep_comm i]
    exact h2
  rw [hStepComm2] at hnot
  exact hnot

theorem generic_point_avoids_earlier_center [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (j n : ℕ)
    (hjn : j + n + 1 ≤ S.length3) (C : Set ↥(S.strictSubscheme (j + n + 1)))
    (hC : C ∈ irreducibleComponents ↥(S.strictSubscheme (j + n + 1)))
    (η : ↥(S.strictSubscheme (j + n + 1))) (hη : IsGenericPoint η C) :
    (S.ambientStepComposite j (n + 1)).base ((S.strictInclusion (j + n + 1)).base η) ∉
      ((S.centerAt2 j).support : Set ↥(S.stageScheme j)) := by
  have key : ∀ m : ℕ, j + m + 1 ≤ S.length3 →
      AllGenericsAvoidCenter S (j + m + 1) j (S.ambientStepComposite j (m + 1)) := by
    intro m
    induction m with
    | zero =>
      intro hm C₀ hC₀ hCZeroGen hCZeroFrontier
      obtain ⟨C', hC', hgen, hfr⟩ :=
        S.strict_step_generic_point_image hN (j + 0) (by omega) C₀ hC₀ hCZeroGen hCZeroFrontier
      have hnot := S.generic_point_avoids_center (j + 0) C' hC' hfr
        ((S.strictStep (j + 0)).base hCZeroGen) hgen
      have hStepComm2 : (S.strictInclusion (j + 0)).base ((S.strictStep (j + 0)).base hCZeroGen)
          = (S.stepMap3 (j + 0)).base ((S.strictInclusion (j + 0 + 1)).base hCZeroGen) := by
        have h2 : (S.strictStep (j + 0) ≫ S.strictInclusion (j + 0)).base hCZeroGen
            = (S.strictInclusion (j + 0 + 1) ≫ S.stepMap3 (j + 0)).base hCZeroGen := by
          rw [S.strictStep_comm (j + 0)]
        exact h2
      rw [S.ambient_step_composite_succ j 0, S.ambient_step_composite_zero, Category.comp_id, ← hStepComm2]
      exact hnot
    | succ p ih =>
      intro hm
      have hw : SurvivingGenericsAvoidCenter S (j + (p + 1)) j (S.ambientStepComposite j (p + 1)) :=
        surviving_generics_avoid_of_all S (j + p + 1) j
          (S.ambientStepComposite j (p + 1)) (ih (by omega))
      exact all_generics_avoid_after_step S hN (j + (p + 1)) j (by omega)
        (S.ambientStepComposite j (p + 1)) hw
  exact key n hjn C hC η hη

end EmbeddedSequenceData

end SchemeGeometry

end
