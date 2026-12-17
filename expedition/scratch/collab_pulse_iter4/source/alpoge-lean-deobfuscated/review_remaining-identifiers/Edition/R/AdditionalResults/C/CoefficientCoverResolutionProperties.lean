/- Reading edition
Combines recursive boundary compatibility and adapted hypersurface estimates to show that
coefficient cover resolution clears the weighted order locus and uses only proper center
ideals.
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
import R.AdditionalResults.B.BoundarySeparationInduction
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

private theorem order_locus_eq_penultimate_support (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    orderLocus A m = ((penultimateIdeal k p A m).support : Set ↥P) := by
  have hlt : m - 1 < m := by omega
  have hd := order_locus_iterated_deriv_eq k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega] at hd
  ext x
  rw [← hd]
  exact mem_order_locus_one_iff _ x

private theorem restrict_ideal_eq_comap2 {X : Scheme.{u}} (D : X.IdealSheafData) (V : X.Opens) :
    restrictIdeal2 D V = D.comap V.ι := rfl

private theorem transform_support_subset_pullback {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) (i : ℕ)
    (x : ↥(s.obj i))
    (hx : x ∈ ((CoordinateCoverResolution.transformAt s H i).support : Set ↥(s.obj i))) :
    x ∈ ((s.toBlowupSequenceData.strictTransformAt i H).support : Set ↥(s.obj i)) := by
  have he := transform_at_eq_strict_transform s H i
  rw [← he]
  exact hx

private theorem order_locus_subset_adapted_support (k : Type u) [Field k]
    [CharZero k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hH : IsAdaptedHypersurface k p A μ H) :
    orderLocus A μ ⊆ (H.support : Set ↥P) := by
  intro x hx
  obtain ⟨U, _, hxU, hUSpec⟩ := hH x
  rcases hUSpec with ⟨hdisj, _⟩ | ⟨_, _, _, hCoordEq31, hCoordSpec⟩
  · exact absurd hxU (Set.disjoint_left.1 hdisj hx)
  · have hxMemSupport : x ∈ ((penultimateIdeal k p A μ).support : Set ↥P) := by
      rw [← order_locus_eq_penultimate_support k p A μ hμ]
      exact hx
    have hbase : (U.ι).base (⟨x, hxU⟩ : ↥U) = x := rfl
    have h1 : (⟨x, hxU⟩ : ↥U) ∈ ((penultimateIdeal k p A μ).comap U.ι).support := by
      refine AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.2 ?_
      rw [hbase]
      exact hxMemSupport
    have hle : (H.comap U.ι) ≤ ((penultimateIdeal k p A μ).comap U.ι) := by
      rw [← restrict_ideal_eq_comap2, ← restrict_ideal_eq_comap2, hCoordEq31]
      exact hCoordSpec
    have h2 : (⟨x, hxU⟩ : ↥U) ∈ (H.comap U.ι).support :=
      Scheme.IdealSheafData.support_antitone hle h1
    have h3 := AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff.1 h2
    rw [hbase] at h3
    exact h3

private theorem order_locus_comap_iso_eq_empty {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (hIndexJ : orderLocus J n = ∅) :
    orderLocus (J.comap e.hom) n = ∅ := by
  rw [order_locus_comap_iso e J n, hIndexJ, Set.preimage_empty]

private theorem order_locus_empty_of_iso_comap {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (hIndexJ : orderLocus (J.comap e.hom) n = ∅) :
    orderLocus J n = ∅ := by
  rw [order_locus_comap_iso e J n] at hIndexJ
  have hsurj : ∀ y : ↥Y, ∃ x : ↥X, e.hom x = y := by
    intro y
    refine ⟨e.inv y, ?_⟩
    simp
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx⟩ := hsurj y
  have hmem : x ∈ (⇑e.hom ⁻¹' orderLocus J n) := by
    simp only [Set.mem_preimage, hx]
    exact hy
  rw [hIndexJ] at hmem
  exact hmem

private theorem order_locus_append_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoTransportAxioms.{u}) (n : ℕ)
    (ht : ∀ i : ℕ, i = t.length → orderLocus (t.ideal i) n = ∅)
    (hs : t.length = 0 → ∀ i : ℕ, i = s.length → orderLocus (s.ideal i) n = ∅) :
    orderLocus ((s.append4 t hinv).ideal (s.append4 t hinv).length) n = ∅ := by
  have key : ∀ i : ℕ, i = s.length + t.length →
      orderLocus ((s.append4 t hinv).ideal i) n = ∅ := by
    rintro i rfl
    rw [MarkedBlowupSequenceData.append_ideal]
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hle : s.length + t.length ≤ s.length := by omega
      have hobj : (s.appendedSequence t).obj (s.length + t.length) = s.obj (s.length + t.length) :=
        MarkedBlowupSequenceData.appendedSequence_obj_of_le s t hle
      rw [MarkedBlowupSequenceData.appendIdeal_of_le s t hle]
      exact order_locus_comap_iso_eq_empty (eqToIso hobj) _ _                 (hs hz _ (by omega))
    · have hgt : s.length < s.length + t.length := by omega
      have hobj : (s.appendedSequence t).obj (s.length + t.length)
          = t.obj (s.length + t.length - s.length) :=
        MarkedBlowupSequenceData.appendedSequence_obj_of_gt s t hgt
      rw [MarkedBlowupSequenceData.appendIdeal_of_gt s t hgt]
      exact order_locus_comap_iso_eq_empty (eqToIso hobj) _ _                 (ht _ (by omega))
  exact key _ (MarkedBlowupSequenceData.append_length s t hinv)

private theorem auxiliary_final_order_locus_empty (hCoverCenter : CoverCenterHypotheses.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (S : ResolutionProblem.{u}) (hStandard7 : S.Valid3) (hMultPos : 1 ≤ S.mult)
    (hOrderLe5 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2))
    (Hc : (s.obj s.length).IdealSheafData)
    (hAdapted20 : @IsAdaptedHypersurface S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2) hft (s.ideal s.length) S.mult Hc)
    (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).Valid3)
    (hPresent : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).dim)
    (hN : ∀ i ≤ (MarkedBlowupSequenceData.ofMarkedSequence
          (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData.length,
        AlgebraicGeometry.IsLocallyNoetherian
          ((MarkedBlowupSequenceData.ofMarkedSequence
            (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData.obj i)) :
    ∀ i : ℕ, i = (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)).length →
      orderLocus ((A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)).ideal i)
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).mult = ∅ := by
  rintro i rfl
  have := hft
  have := hSmooth31
  have : CharZero S.base := hStandard7.charZero
  have hOrderBounded3 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).OrderBoundedByMult :=
    CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hStandard7 hMultPos hOrderLe5 s hft [Hc] keep hVc
  have hDiffPower3 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).DifferentialPowerCondition hVc.locallyOfFiniteType :=
    CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hStandard7 hMultPos hOrderLe5 s hft [Hc] keep hVc
  have hj : 0 < (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).boundary.length := by
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_boundary]
    simp
  obtain ⟨idealSeq, bv, _, hSeqZero, _, hSeqStep, hSeqIdeal, hSeqEnd, _⟩ :=
    (hspec 0).shape (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep) hVc hPresent hOrderBounded3 hDiffPower3 hj
  have hAdaptedBase : @IsAdaptedHypersurface S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2) hft (CoordinateCoverRecursion.terminalCoefficientIdeal S s hft) (coefficientWeight2 S.mult) Hc :=
    adapted_hypersurface_coeff_ideal hCoverCenter S.base (s.proj s.length ≫ S.structureMap2)
      (s.ideal s.length) S.mult hMultPos (CoordinateCoverRecursion.terminal_order_at_le_mult hCoverCenter S hStandard7 hOrderLe5 s) Hc hAdapted20
  have hAdaptedAux : @IsAdaptedHypersurface (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).base _
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).scheme
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).structureMap2 hVc.locallyOfFiniteType
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).ideal
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).mult Hc := by
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_mult]
    exact @adapted_hypersurface_congr S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2)
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).structureMap2 hft hVc.locallyOfFiniteType
      (CoordinateCoverRecursion.terminalCoefficientIdeal S s hft) (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).ideal Hc Hc
      (coefficientWeight2 S.mult)
      (CoordinateCoverResolutionEquations.auxiliary_problem_structure_map S s hft [Hc] keep).symm
      (CoordinateCoverRecursion.auxiliary_problem_ideal S s hft [Hc] keep).symm rfl hAdaptedBase
  have hAuxPointSpec : ∀ x : ↥(CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).scheme,
      orderAt (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).ideal x
        ≤ (((CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).mult : ℕ) : ℕ∞) :=
    (ResolutionProblem.order_bounded_by_mult_iff _).1 hOrderBounded3
  have : CharZero (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).base := hVc.charZero
  have hBlowDim := locally_of_finite_type_proj_comp hCoverCenter (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)
    hVc (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)))
    (MarkedBlowupSequenceData.ofMarkedSequence
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).length (le_refl _)
  have hBlowSmooth := smooth_proj_comp hCoverCenter (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)
    hVc (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)))
    (MarkedBlowupSequenceData.ofMarkedSequence
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).length (le_refl _)
  have hBlowValid := adapted_hypersurface_transformAt hCoverCenter
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep) hVc hAuxPointSpec Hc hAdaptedAux
    (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)))
    (MarkedBlowupSequenceData.ofMarkedSequence
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).length (le_refl _)
  have hAuxData := @order_locus_subset_adapted_support
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).base _ _ _
    ((MarkedBlowupSequenceData.ofMarkedSequence (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).proj
        (MarkedBlowupSequenceData.ofMarkedSequence
          (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).length ≫
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).structureMap2) hBlowSmooth hBlowDim
    ((MarkedBlowupSequenceData.ofMarkedSequence (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).ideal
      (MarkedBlowupSequenceData.ofMarkedSequence
        (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).length)
    (CoordinateCoverResolution.transformAt
      (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))) Hc
      (MarkedBlowupSequenceData.ofMarkedSequence
        (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).length)
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).mult hVc.one_le_mult hBlowValid
  have h0 : idealSeq 0 = Hc.comap (MarkedBlowupSequenceData.ofMarkedSequence
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData.isoZero.hom := by
    rw [hSeqZero]
    rfl
  have hStageSpec : ∀ tt : ℕ, tt < (MarkedBlowupSequenceData.ofMarkedSequence
        (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData.length →
      idealSeq (tt + 1) = strictTransformIdeal
               ((MarkedBlowupSequenceData.ofMarkedSequence
                 (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData.map tt)
               ((MarkedBlowupSequenceData.ofMarkedSequence
                 (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData.center tt) (idealSeq tt) ∨
        idealSeq (tt + 1) = (idealSeq tt).comap
          ((MarkedBlowupSequenceData.ofMarkedSequence
            (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData.map tt) := by
    intro tt htLt
    by_cases hb : bv = true ∧ tt = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (hSeqStep hb1).2.2
    · exact Or.inl (hSeqIdeal tt htLt hb)
  have hCombined8 := BlowupSequenceData.strict_support_subset_mixed_transform
    (MarkedBlowupSequenceData.ofMarkedSequence
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).toBlowupSequenceData hN Hc idealSeq h0 hStageSpec
    (MarkedBlowupSequenceData.ofMarkedSequence
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep))).length (le_refl _)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx2 := transform_support_subset_pullback _ _ _ _ (hAuxData hx)
  have hmem : x ∈ orderLocus (MarkedBlowupSequence.finalIdeal
        (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)))
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep).mult ∩
      (((idealSeq (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)).length).support) :
        Set ↥((A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)).obj2
          (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [Hc] keep)).length)) :=
    ⟨hx, hCombined8 hx2⟩
  rw [hSeqEnd] at hmem
  exact hmem

theorem coefficient_cover_order_locus_empty (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) :
    orderLocus
        ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).ideal
          (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).length)
        (CoordinateCoverResolutionEquations.problemCoefficientWeight T) = ∅ := by
  obtain ⟨hft, hVc, hPresent, hMarkedAdmissible, heq, hcs⟩ := auxiliary_problem_properties hCoverCenter hinv P hmono A B hspec T h
  have hCoeffProp : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).Valid3 := coefficient_cover_problem_standard hCoverCenter P T h
  have hSmoothAux4 := coefficient_cover_order_bound2 hCoverCenter P T h
  have hFinalSmooth : AlgebraicGeometry.Smooth
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2) :=
    smooth_proj_comp hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp
      (fullBoundaryResolution T h.valid hinv A) (fullBoundaryResolution T h.valid hinv A).length (le_refl _)
  have hFinalAdapted : @IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base _
      ((fullBoundaryResolution T h.valid hinv A).obj (fullBoundaryResolution T h.valid hinv A).length)
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2) hft
      ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult
      (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) :=
    adapted_hypersurface_transformAt hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp hSmoothAux4
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) (coefficient_cover_coordinate_adapted hCoverCenter P T h)
      (fullBoundaryResolution T h.valid hinv A) (fullBoundaryResolution T h.valid hinv A).length (le_refl _)
  have hStageLe : ∀ i ≤ (MarkedBlowupSequenceData.ofMarkedSequence
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))).toBlowupSequenceData.length,
      AlgebraicGeometry.IsLocallyNoetherian
        ((MarkedBlowupSequenceData.ofMarkedSequence
          (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))).toBlowupSequenceData.obj i) := by
    intro i hi
    exact auxiliary_stage_locally_noetherian hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hVc
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) i hi
  have hCoeffResult := auxiliary_final_order_locus_empty hCoverCenter P A B hspec
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp hCoeffProp.one_le_mult hSmoothAux4
    (fullBoundaryResolution T h.valid hinv A) hft hFinalSmooth
    (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) hFinalAdapted
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hVc hPresent hStageLe
  rw [heq, ← CoordinateCoverResolutionEquations.coefficient_cover_problem_mult T h.valid]
  refine order_locus_append_eq_empty (fullBoundaryResolution T h.valid hinv A)
    (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hMarkedAdmissible) hinv
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult ?_ ?_
  · rintro i rfl
    refine Eq.trans (hcs (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2.length
      (le_refl _)) ?_
    rw [← CoordinateCoverResolutionEquations.auxiliary_problem_mult (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length]
    exact hCoeffResult _ rfl
  · intro hz i hi
    subst hi
    refine order_locus_empty_of_iso_comap
      (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).isoZero
      _ _ ?_
    refine Eq.trans (hcs 0 (Nat.zero_le _)) ?_
    rw [← CoordinateCoverResolutionEquations.auxiliary_problem_mult (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length]
    exact hCoeffResult 0 hz.symm

private theorem comap_ne_top_of_surjective2 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : ∀ x : ↥X, ∃ y : ↥Y, f.base y = x) (J : X.IdealSheafData) (hIndexJ : J ≠ ⊤) :
    J.comap f ≠ ⊤ := by
  intro htop
  refine hIndexJ ((Scheme.IdealSheafData.eq_top_iff_support_empty J).2 ?_)
  have h0 : ((J.comap f).support : Set ↥Y) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_empty (J.comap f)).1 htop
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hf x
  have h1 : (1 : ℕ∞) ≤ orderAt J (f.base y) := by
    rw [hy]
    exact (one_le_order_at_iff_mem_support J x).2 hx
  have h2 : y ∈ ((J.comap f).support : Set ↥Y) :=
    (one_le_order_at_iff_mem_support (J.comap f) y).1
      (le_trans h1 (order_at_le_order_at_comap f J y))
  rw [h0] at h2
  exact (Set.mem_empty_iff_false y).1 h2

private theorem eq_to_hom_surjective {X Y : Scheme.{u}} (h : X = Y) (x : ↥Y) :
    ∃ y : ↥X, (CategoryTheory.eqToHom h).base y = x := by
  subst h
  refine ⟨x, ?_⟩
  simp

private theorem iso_inv_surjective {X Y : Scheme.{u}} (e : X ≅ Y) (x : ↥X) :
    ∃ y : ↥Y, e.inv.base y = x := by
  refine ⟨e.hom.base x, ?_⟩
  exact congrArg (fun f : X ⟶ X => f.base x) e.hom_inv_id

private theorem length_pos_of_eq_cons {α : Type*} {L : List α} {a : α} {M : List α}
    (h : L = a :: M) : 0 < L.length := by
  subst h
  exact Nat.succ_pos _

private theorem append_centers_ne_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E)
    (t : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : IsoTransportAxioms.{u})
    (hs : ∀ i < s.length, s.center i ≠ ⊤)
    (ht : ∀ i < t.length, t.center i ≠ ⊤) :
    ∀ i < (s.append4 t hinv).length, (s.append4 t hinv).center i ≠ ⊤ := by
  intro i hi
  rw [MarkedBlowupSequenceData.append_length] at hi
  rw [MarkedBlowupSequenceData.append_toBlowupSequenceData]
  rcases lt_trichotomy i s.length with hlt | hmid | hgt
  · rw [MarkedBlowupSequenceData.appendedSequence_center_of_lt s t hlt]
    exact comap_ne_top_of_surjective2 _ (eq_to_hom_surjective _) _ (hs i hlt)
  · subst hmid
    rw [MarkedBlowupSequenceData.appendedSequence_center_at_length s t]
    refine comap_ne_top_of_surjective2 _ (eq_to_hom_surjective _) _ ?_
    refine comap_ne_top_of_surjective2 _ (iso_inv_surjective _) _ ?_
    exact ht 0 (by omega)
  · rw [MarkedBlowupSequenceData.appendedSequence_center_of_gt s t hgt]
    exact comap_ne_top_of_surjective2 _ (eq_to_hom_surjective _) _ (ht _ (by omega))

theorem coefficient_cover_centers_ne_top (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) :
    ∀ i < (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).length,
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).center i
        ≠ ⊤ := by
  obtain ⟨hft, hVc, hP, hMarkedAdmissible, heq, _⟩ :=
    auxiliary_problem_properties hCoverCenter hinv P hmono A B hspec T h
  have hV : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).Valid3 := coefficient_cover_problem_standard hCoverCenter P T h
  have hO := coefficient_cover_order_bound2 hCoverCenter P T h
  have hOrderBounded3 : (auxiliaryAfterBoundary T h.valid hinv A hft).OrderBoundedByMult :=
    CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hV
      hV.one_le_mult hO (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hVc
  have hDiffPower3 : (auxiliaryAfterBoundary T h.valid hinv A hft).DifferentialPowerCondition hVc.locallyOfFiniteType :=
    CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hV
      hV.one_le_mult hO (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hVc
  have hb : (auxiliaryAfterBoundary T h.valid hinv A hft).boundary =
      CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) ::
        ((fullBoundaryResolution T h.valid hinv A).boundary
          (fullBoundaryResolution T h.valid hinv A).length).drop
            (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length :=
    CoordinateCoverResolutionEquations.auxiliary_problem_boundary (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
  have hBoundaryPos : 0 < (auxiliaryAfterBoundary T h.valid hinv A hft).boundary.length :=
    length_pos_of_eq_cons hb
  have hCenterNonempty := (hspec 0).center_nonempty (auxiliaryAfterBoundary T h.valid hinv A hft) hVc hP hOrderBounded3 hDiffPower3 hBoundaryPos
  have hPartialRes := separationInvariant_iterate hCoverCenter hinv P hmono A B hspec T h
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length (le_refl _)
  rw [heq]
  refine append_centers_ne_top _ _ _ (And.left (And.right hPartialRes)) ?_
  intro i hi htop
  have hi' : i < (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).length := hi
  exact (hCenterNonempty i hi').ne_empty
    ((Scheme.IdealSheafData.eq_top_iff_support_empty _).1 htop)

end BoundarySeparation

end SchemeGeometry

end
