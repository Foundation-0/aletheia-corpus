/- Reading edition
Combines coefficient ideal order bounds with preservation of disjointness under strict
transforms to justify appending recursive blowup sequences and identify their order loci
at every stage.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem order_locus_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    orderLocus (J.comap e.hom) n = ⇑e.hom ⁻¹' orderLocus J n :=
  orderLocus_comap_iso e J n

namespace BlowupSequenceData

def strictTransformAt {X : Scheme.{u}} (d : BlowupSequenceData X) (i : ℕ) (D : X.IdealSheafData) :
    (d.obj i).IdealSheafData :=
  Nat.rec (motive := fun j => (d.obj j).IdealSheafData) (D.comap d.isoZero.hom)
    (fun j J => strictTransformIdeal (d.map j) (d.center j) J) i

@[simp] theorem strict_transform_zero {X : Scheme.{u}} (d : BlowupSequenceData X) (D : X.IdealSheafData) :
    d.strictTransformAt 0 D = D.comap d.isoZero.hom := rfl

@[simp] theorem strict_transform_succ {X : Scheme.{u}} (d : BlowupSequenceData X) (i : ℕ)
    (D : X.IdealSheafData) :
    d.strictTransformAt (i + 1) D = strictTransformIdeal (d.map i) (d.center i) (d.strictTransformAt i D) := rfl

theorem boundary_transform_cons {X : Scheme.{u}} (d : BlowupSequenceData X) (D : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.boundaryList2 (D :: L) i = d.strictTransformAt i D :: d.boundaryList2 L i := by
  induction i with
  | zero => simp [BlowupSequenceData.boundaryList_zero]
  | succ i ih => simp [BlowupSequenceData.boundaryList_succ, ih]

theorem boundary_transform_append {X : Scheme.{u}} (d : BlowupSequenceData X)
    (L₁ L₂ : List X.IdealSheafData) (i : ℕ) :
    d.boundaryList2 (L₁ ++ L₂) i = L₁.map (d.strictTransformAt i) ++ d.boundaryList2 L₂ i := by
  induction L₁ with
  | nil => simp
  | cons D L ih => simp [BlowupSequenceData.boundary_transform_cons, ih]

end BlowupSequenceData

namespace MarkedBlowupSequenceData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

private theorem exceptional_ideal_of_blowup {Y Y' : Scheme.{u}} (π : Y' ⟶ Y)
    (J : Y.IdealSheafData) (h : isBlowup π J) : isEffectiveCartierIdeal (exceptionalIdeal π J) := h.1

private theorem exceptional_quotient_unique (s : MarkedBlowupSequenceData p I m E) :
    ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      exceptionalIdeal (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      exceptionalIdeal (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) → A = B := by
  intro i hi A B hA hB
  exact ((exceptional_ideal_of_blowup (s.map i) (s.center i) (s.stepSpec i hi)).pow
    m).mul_left_cancel2 (hA.trans hB.symm)

theorem transform_eq_marked_ideal (s : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.controlledIdeal I m i = s.ideal i :=
  (s.controlled_boundary_eq_of_unique (exceptional_quotient_unique s) i hi).1

theorem boundary_transform_eq_marked_boundary (s : MarkedBlowupSequenceData p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.boundaryList2 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      simp [BlowupSequenceData.boundaryList_zero, s.boundary_zero]
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      rw [BlowupSequenceData.boundaryList_succ, ih (le_of_lt hj), s.boundaryStep j hj]

end MarkedBlowupSequenceData

private theorem foldr_lcm_range_ne_zero (n : ℕ) :
    ∀ s : ℕ, s ≠ 0 → List.foldr Nat.lcm 1 (List.range' s n) ≠ 0 := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hr : List.range' s (n + 1) 1 = s :: List.range' (s + 1) n 1 := rfl
      rw [hr, List.foldr_cons]
      exact Nat.lcm_ne_zero hs (ih (s + 1) (by omega))

theorem one_le_coefficient_weight (m : ℕ) : 1 ≤ coefficientWeight2 m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m ≤ 1 := by omega
    exact le_of_eq (coefficient_weight_of_le_one h1).symm
  · have hl : weightLcm m ≠ 0 := by
      rw [weight_lcm_def]
      exact foldr_lcm_range_ne_zero m 1 one_ne_zero
    have hm : m - 1 ≠ 0 := by omega
    have hNonzero : coefficientWeight2 m ≠ 0 := by
      rw [coefficient_weight_of_two_le h]
      exact Nat.mul_ne_zero hm hl
    omega

namespace CoordinateCoverRecursion

def terminalCoefficientIdeal (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2)) :
    (s.obj s.length).IdealSheafData :=
  haveI := hft
  coefficientIdeal S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult

theorem terminal_coefficient_ideal_eq (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2)) :
    terminalCoefficientIdeal S s hft =
      haveI := hft
      coefficientIdeal S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult :=
  rfl

abbrev AuxiliaryMarkedSequence (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : Type (u + 1) :=
  MarkedBlowupSequence (s.proj s.length ≫ S.structureMap2) (terminalCoefficientIdeal S s hft) (coefficientWeight2 S.mult)
    (extra ++ (s.boundary s.length).drop keep)

private theorem auxiliary_sequence_eq_resolution (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    AuxiliaryMarkedSequence S s hft extra keep = (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).Resolution3 :=
  rfl

theorem auxiliary_problem_structure_map2 (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).structureMap2 = s.proj s.length ≫ S.structureMap2 :=
  CoordinateCoverResolutionEquations.auxiliary_problem_structure_map S s hft extra keep

theorem auxiliary_problem_ideal (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).ideal = terminalCoefficientIdeal S s hft :=
  rfl

theorem terminal_order_at_le_mult (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) :
    ∀ x : ↥(s.obj s.length), orderAt (s.ideal s.length) x ≤ (S.mult : ℕ∞) := by
  have h := hCoverCenter.orderAt_le_mult_at_resolution_stage S hV hO s.toPrincipalization2 s.length
    (le_of_eq (MarkedBlowupSequenceData.toPrincipalization_length s).symm)
  intro x
  exact h x

theorem terminal_has_maximal_order (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hNonzero : (orderLocus (s.ideal s.length) S.mult).Nonempty) :
    HasMaximalOrder (s.ideal s.length) S.mult :=
  ⟨(order_bounded_by_iff _ _).2 (terminal_order_at_le_mult hCoverCenter S hV hO s), hNonzero⟩

theorem auxiliary_problem_order_bounded (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).Valid3) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).OrderBoundedByMult := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) := by
    have h := hVc.smooth
    rwa [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map S s hft extra keep] at h
  have hInst : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2) := hft
  have key : ∀ y : ↥(s.obj s.length),
      orderAt (terminalCoefficientIdeal S s hft) y ≤ ((coefficientWeight2 S.mult : ℕ) : ℕ∞) := by
    by_cases hempty : orderLocus (s.ideal s.length) S.mult = ∅
    · have hDerivTop : terminalCoefficientIdeal S s hft = ⊤ :=
        coefficientIdeal_eq_top_of_empty_locus S.base (s.proj s.length ≫ S.structureMap2)
          (s.ideal s.length) hm hempty
      intro y
      rw [hDerivTop, order_at_top]
      exact zero_le
    · have hNonzero : (orderLocus (s.ideal s.length) S.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hmax : HasMaximalOrder (s.ideal s.length) S.mult :=
        terminal_has_maximal_order hCoverCenter S hV hO s hNonzero
      have htune := hCoverCenter.transformFormula.weighted_ideal_order_properties S.base (s.obj s.length)
        (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult hm hmax
        (coefficientWeight2 S.mult) (one_le_coefficient_weight S.mult)
      have heq : terminalCoefficientIdeal S s hft =
          weightedDerivativeIdeal S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
            (coefficientWeight2 S.mult) :=
        coefficient_ideal_def S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
      intro y
      rw [heq]
      exact (order_bounded_by_iff _ _).1 htune.2 y
  intro x
  rw [auxiliary_problem_ideal S s hft extra keep, CoordinateCoverResolutionEquations.auxiliary_problem_mult S s hft extra keep]
  exact key x

private theorem ideal_sheaf_top_pow {X : Scheme.{u}} (n : ℕ) :
    (⊤ : X.IdealSheafData) ^ n = ⊤ := by
  have h1 : (1 : X.IdealSheafData) = ⊤ := by simp
  rw [← h1, one_pow]

theorem auxiliary_problem_differential_power (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).Valid3) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).DifferentialPowerCondition hVc.locallyOfFiniteType := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) := by
    have h := hVc.smooth
    rwa [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map S s hft extra keep] at h
  have hInst : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2) := hft
  have key : IteratedIdealPowerBound S.base (s.proj s.length ≫ S.structureMap2) (terminalCoefficientIdeal S s hft)
      (coefficientWeight2 S.mult) := by
    rcases Nat.lt_or_ge S.mult 2 with hlt | hControl4
    · have h1 : coefficientWeight2 S.mult = 1 := coefficient_weight_of_le_one (by omega)
      rw [h1]
      exact iteratedIdealPowerBound_one S.base (s.proj s.length ≫ S.structureMap2) (terminalCoefficientIdeal S s hft)
    · rcases Set.eq_empty_or_nonempty (orderLocus (s.ideal s.length) S.mult) with hempty | hNonzero
      · have htop : terminalCoefficientIdeal S s hft = ⊤ :=
          coefficientIdeal_eq_top_of_empty_locus S.base (s.proj s.length ≫ S.structureMap2)
            (s.ideal s.length) hm hempty
        rw [htop]
        refine iteratedIdealPowerBound_of_pow_le S.base (s.proj s.length ≫ S.structureMap2) ?_
        intro i _
        rw [ideal_sheaf_top_pow]
        exact le_top
      · have hmax : HasMaximalOrder (s.ideal s.length) S.mult :=
          terminal_has_maximal_order hCoverCenter S hV hO s hNonzero
        have hMultFactor : coefficientWeight2 S.mult = (S.mult - 1) * weightLcm S.mult := coefficient_weight_of_two_le hControl4
        have hStar := hCoverCenter.transformFormula.weighted_ideal_derivative_power_bound
        unfold SchemeGeometry.WeightedIdealDerivativePowerBound at hStar
        have hBase := hStar S.base (s.obj s.length) (s.proj s.length ≫ S.structureMap2)
          (s.ideal s.length) S.mult hm hmax (S.mult - 1) le_rfl
        have hIdealEq : terminalCoefficientIdeal S s hft =
            weightedDerivativeIdeal S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
              ((S.mult - 1) * weightLcm S.mult) := by
          rw [← hMultFactor]
          exact coefficient_ideal_def S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
        refine iteratedIdealPowerBound_of_pow_le S.base (s.proj s.length ≫ S.structureMap2) ?_
        intro i hi
        rw [hMultFactor] at hi
        rw [hIdealEq, hMultFactor]
        exact hBase i hi
  exact key

theorem auxiliary_length_zero_of_empty_locus (hCoverCenter : CoverCenterHypotheses.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : ResolutionAlgorithm.{u}) (hspec : BoundaryPrefixCompatibility P j A B)
    (S : ResolutionProblem.{u}) (hV : S.Valid3) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hP : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).dim)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).Valid3)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hempty : orderLocus (s.ideal s.length) S.mult = ∅) :
    (A (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) := by
    have h := hVc.smooth
    rwa [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map S s hft extra keep] at h
  have hInst : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2) := hft
  have hDerivTop : terminalCoefficientIdeal S s hft = ⊤ :=
    coefficientIdeal_eq_top_of_empty_locus S.base (s.proj s.length ≫ S.structureMap2)
      (s.ideal s.length) hm hempty
  have hjLt : j < (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).boundary.length := by
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_boundary S s hft extra keep]
    exact hj
  have h1 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).ideal = ⊤ := by
    rw [auxiliary_problem_ideal S s hft extra keep]
    exact hDerivTop
  have hcs : orderLocus (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).ideal
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).mult = ∅ := by
    rw [h1, CoordinateCoverResolutionEquations.auxiliary_problem_mult S s hft extra keep]
    exact order_locus_top_of_pos _ (one_le_coefficient_weight S.mult)
  exact hspec.invariance _ hVc hP
    (auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hft extra keep hVc)
    (auxiliary_problem_differential_power hCoverCenter S hV hm hO s hft extra keep hVc) hjLt hcs

private theorem order_locus_disjoint_strict_transform (hCoverCenter : CoverCenterHypotheses.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupSequenceData X} (hMarkedAdmissible : d.MarkedAdmissible p I m E)
    (D : X.IdealSheafData) (hD : orderLocus I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      orderLocus (d.controlledIdeal I m i) m ∩ ((d.strictTransformAt i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [BlowupSequenceData.controlledIdeal_zero, BlowupSequenceData.strict_transform_zero, order_locus_comap_iso,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have ihPrev := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := BlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ d I m i (hMarkedAdmissible.factorization2 i hilt)
      have hsub := hCoverCenter.blowupGeometry (d.map i) (d.center i) (d.stepSpec i hilt)
        (d.controlledIdeal I m i) (d.controlledIdeal I m (i + 1)) m heq (hMarkedAdmissible.stepValid i hilt)
      rw [BlowupSequenceData.strict_transform_succ] at hx2
      have hmem : ⇑(d.map i) x ∈
          orderLocus (d.controlledIdeal I m i) m ∩ ((d.strictTransformAt i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          strict_transform_support_subset (d.map i) (d.center i) (d.strictTransformAt i D) hx2⟩
      rw [ihPrev] at hmem
      simp at hmem

private theorem admissible_replace_disjoint_prefix (hCoverCenter : CoverCenterHypotheses.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : BlowupSequenceData X}
    (hMarkedAdmissible : d.MarkedAdmissible p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, orderLocus I m ∩ (D.support : Set ↥X) = ∅) :
    d.MarkedAdmissible p I m (L₂ ++ L₃) := by
  refine ⟨hMarkedAdmissible.factorization2, hMarkedAdmissible.stepValid, hMarkedAdmissible.smooth_component_union_center, ?_⟩
  intro i hi
  have h1 := hMarkedAdmissible.component_union_has_normal_crossings i hi
  rw [BlowupSequenceData.boundary_transform_append] at h1
  rw [BlowupSequenceData.boundary_transform_append]
  refine CenterHasNormalCrossings.prepend_disjoint_boundary (CenterHasNormalCrossings.of_append_right h1) ?_
  intro D hD
  obtain ⟨preimageElem, hD0, hDEq⟩ := List.mem_map.mp hD
  subst hDEq
  have hdis := order_locus_disjoint_strict_transform hCoverCenter hMarkedAdmissible preimageElem (hsep preimageElem hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ orderLocus (d.controlledIdeal I m i) m := hMarkedAdmissible.stepValid i hi hx2
  have hmem : x ∈ orderLocus (d.controlledIdeal I m i) m ∩
      ((d.strictTransformAt i preimageElem).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem

private theorem admissible_of_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : BlowupSequenceData X) (hd : d.length = 0) :
    d.MarkedAdmissible p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)

private theorem order_loci_eq_of_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : MarkedBlowupSequence p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.toBlowupSequence2.length = 0)
    (hempty : orderLocus I m = ∅) (hIndexJ : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.toBlowupSequence2.length,
      orderLocus ((BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).controlledIdeal I m i) m =
        orderLocus (t.ideal i) n' := by
  have hLocusEmpty : orderLocus J n' = ∅ := by
    rw [hIndexJ]
    exact order_locus_top_of_pos n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : orderLocus ((BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).controlledIdeal I m 0) m = ∅ := by
    rw [BlowupSequenceData.controlledIdeal_zero, order_locus_comap_iso, hempty, Set.preimage_empty]
  have h2 : orderLocus (t.ideal 0) n' = ∅ := by
    rw [t.boundary5, order_locus_comap_iso, hLocusEmpty, Set.preimage_empty]
  exact h1.trans h2.symm

private theorem coefficient_sequence_admissible_loci (hCoverCenter : CoverCenterHypotheses.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : HasMaximalOrder I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (hAppendEq : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, orderLocus I m ∩ (D.support : Set ↥X) = ∅)
    (t : MarkedBlowupSequence p (coefficientIdeal k p I m) (coefficientWeight2 m) (L₁ ++ L₃)) :
    ∃ hMarked3 : (BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).MarkedAdmissible p I m E₀,
      ∀ i ≤ t.toBlowupSequence2.length,
        orderLocus ((BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).controlledIdeal I m i) m =
          orderLocus (t.ideal i) (coefficientWeight2 m) := by
  subst hAppendEq
  have hStarMain := hCoverCenter.transformFormula.coefficient_ideal_properties k X p I m hm hmax (L₁ ++ L₃)
    (BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2)
  have hShiftedList : (BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).MarkedAdmissible p (coefficientIdeal k p I m) (coefficientWeight2 m)
      (L₁ ++ L₃) := (MarkedBlowupSequenceData.ofMarkedSequence t).toBlowupSequenceData_admissible
  have hAppendList : (BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).MarkedAdmissible p I m (L₁ ++ L₃) := hStarMain.1.mpr hShiftedList
  refine ⟨admissible_replace_disjoint_prefix hCoverCenter L₂ hAppendList hsep, ?_⟩
  intro i hi
  have h2 := hStarMain.2.1 hAppendList i (by rw [BlowupSequenceData.ofBlowupSequence_length]; exact hi)
  have h3 : (BlowupSequenceData.ofBlowupSequence t.toBlowupSequence2).controlledIdeal (coefficientIdeal k p I m) (coefficientWeight2 m) i =
      t.ideal i :=
    MarkedBlowupSequenceData.controlledIdeal_eq_ideal (MarkedBlowupSequenceData.ofMarkedSequence t) i
      (by rw [MarkedBlowupSequenceData.ofMarkedSequence_length]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => orderLocus Z (coefficientWeight2 m)) h3)

theorem append_recursive_of_compatible (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (j : ℕ) (hspec : BoundaryPrefixCompatibility P j (A j) B)
    (rc : (S' : ResolutionProblem.{u}) → S'.dim ≤ T.dim → ℕ → S'.Resolution3)
    (hrc : ∀ (S' : ResolutionProblem.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (S : ResolutionProblem.{u}) (hV : S.Valid3) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hdim : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).dim ≤ T.dim)
    (hP : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).dim)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).Valid3)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take keep,
      orderLocus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ hMarkedAdmissible :
        (BlowupSequenceData.ofBlowupSequence
            (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2).MarkedAdmissible
          (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult (s.boundary s.length),
      CoordinateCoverResolution.appendRecursiveResolution hinv T rc S s extra keep j =
          s.append4
            ((BlowupSequenceData.ofBlowupSequence
                (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2).toMarked
              (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
              (s.boundary s.length) hMarkedAdmissible) hinv ∧
        ∀ i ≤ (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2.length,
          orderLocus
              ((BlowupSequenceData.ofBlowupSequence
                  (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2).controlledIdeal
                (s.ideal s.length) S.mult i) S.mult =
            orderLocus ((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).ideal i)
              (coefficientWeight2 S.mult) := by
  have hIdealStep : CoordinateCoverResolution.appendRecursiveResolution hinv T rc S s extra keep j =
      CoordinateCoverResolution.appendIfAdmissible hinv s
        (BlowupSequenceData.ofBlowupSequence (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2) := by
    rw [CoordinateCoverResolutionEquations.append_recursive_of_dim_le hinv T rc S s extra keep j hft hdim,
      hrc (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) := by
    have h := hVc.smooth
    rwa [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map S s hft extra keep] at h
  have hInst : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2) := hft
  by_cases hempty : orderLocus (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2.length = 0 :=
      auxiliary_length_zero_of_empty_locus hCoverCenter P j (A j) B hspec S hV hm hO s hft extra keep hP hVc hj hempty
    have hIdealTop : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).ideal = ⊤ := by
      rw [auxiliary_problem_ideal S s hft extra keep]
      exact coefficientIdeal_eq_top_of_empty_locus S.base (s.proj s.length ≫ S.structureMap2)
        (s.ideal s.length) hm hempty
    have hMarkedAdmissible : (BlowupSequenceData.ofBlowupSequence
        (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep)).toBlowupSequence2).MarkedAdmissible
        (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult (s.boundary s.length) :=
      admissible_of_length_zero (s.proj s.length ≫ S.structureMap2) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((BlowupSequenceData.ofBlowupSequence_length _).trans hlen)
    exact ⟨hMarkedAdmissible, hIdealStep.trans (CoordinateCoverResolutionEquations.append_if_admissible_of_admissible hinv s _ hMarkedAdmissible),
      order_loci_eq_of_length_zero
        (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep))
        (s.ideal s.length) S.mult (coefficientWeight2 S.mult) hlen hempty hIdealTop
        (one_le_coefficient_weight S.mult)⟩
  · have hNonzero : (orderLocus (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : HasMaximalOrder (s.ideal s.length) S.mult :=
      terminal_has_maximal_order hCoverCenter S hV hO s hNonzero
    obtain ⟨hMarkedAdmissible, hcos⟩ := coefficient_sequence_admissible_loci hCoverCenter (s.proj s.length ≫ S.structureMap2)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take keep)
      ((s.boundary s.length).drop keep) (s.boundary s.length)
      (List.take_append_drop keep (s.boundary s.length)) hsep
      (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep))
    exact ⟨hMarkedAdmissible, hIdealStep.trans (CoordinateCoverResolutionEquations.append_if_admissible_of_admissible hinv s _ hMarkedAdmissible), hcos⟩

end CoordinateCoverRecursion

end SchemeGeometry

end
