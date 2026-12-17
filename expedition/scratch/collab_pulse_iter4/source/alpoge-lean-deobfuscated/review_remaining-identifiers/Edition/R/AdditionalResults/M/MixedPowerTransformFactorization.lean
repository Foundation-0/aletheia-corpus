/- Reading edition
Tracks residual and boundary monomial factors through mixed power blowups, establishes
admissibility for the original ideal, and derives a strict residual order bound when the
mixed locus is empty.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.C.CommutingDerivationsAndIdealOrders
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundedOrderSupremaAndMixedPowers
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.O.OrderLocusContainmentAlongBlowups
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.B.BoundaryFactorizationAlongBlowups
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.SingleBlowupMarkedSequence
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

section HeightEstimates11

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def MarkedBlowupSequence.residualTransform (t : MarkedBlowupSequence p J μ E) (N : X.IdealSheafData) (c : ℕ) :
    ∀ i : ℕ, (t.obj2 i).IdealSheafData
  | 0 => N.comap t.isoZero.hom
  | i + 1 =>
      divideByIdealPower ((MarkedBlowupSequence.residualTransform t N c i).comap (t.stepMap2 i)) (t.exceptionalIdeal2 i) c

@[simp]
theorem MarkedBlowupSequence.residual_transform_zero (t : MarkedBlowupSequence p J μ E) (N : X.IdealSheafData)
    (c : ℕ) : MarkedBlowupSequence.residualTransform t N c 0 = N.comap t.isoZero.hom :=
  rfl

@[simp]
theorem MarkedBlowupSequence.residual_transform_succ (t : MarkedBlowupSequence p J μ E) (N : X.IdealSheafData)
    (c i : ℕ) :
    MarkedBlowupSequence.residualTransform t N c (i + 1) =
      divideByIdealPower ((MarkedBlowupSequence.residualTransform t N c i).comap (t.stepMap2 i)) (t.exceptionalIdeal2 i) c :=
  rfl

def MarkedBlowupSequence.boundaryMonomialTransform (t : MarkedBlowupSequence p J μ E) (M : X.IdealSheafData) (a c : ℕ) :
    ∀ i : ℕ, (t.obj2 i).IdealSheafData
  | 0 => M.comap t.isoZero.hom
  | i + 1 =>
      divideByIdealPower ((MarkedBlowupSequence.boundaryMonomialTransform t M a c i).comap (t.stepMap2 i) * t.exceptionalIdeal2 i ^ c)
        (t.exceptionalIdeal2 i) a

@[simp]
theorem MarkedBlowupSequence.boundary_monomial_transform_zero (t : MarkedBlowupSequence p J μ E) (M : X.IdealSheafData)
    (a c : ℕ) : MarkedBlowupSequence.boundaryMonomialTransform t M a c 0 = M.comap t.isoZero.hom :=
  rfl

@[simp]
theorem MarkedBlowupSequence.boundary_monomial_transform_succ (t : MarkedBlowupSequence p J μ E) (M : X.IdealSheafData)
    (a c i : ℕ) :
    MarkedBlowupSequence.boundaryMonomialTransform t M a c (i + 1) =
      divideByIdealPower ((MarkedBlowupSequence.boundaryMonomialTransform t M a c i).comap (t.stepMap2 i) * t.exceptionalIdeal2 i ^ c)
        (t.exceptionalIdeal2 i) a :=
  rfl

end HeightEstimates11

section Transform2

theorem mixed_power_standard_and_order_le {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {N : T.scheme.IdealSheafData} {s : ℕ} (hs : 1 ≤ s)
    (hSplit23 : ∀ x ∈ orderLocus T.ideal T.mult, orderAt N x ≤ (s : ℕ∞)) :
    (T.withIdealMult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).Valid3 ∧
      ∀ x : ↥T.scheme, orderAt (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := by
  have hcz : CharZero T.base := hT.charZero
  have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
  have hle : ∀ x : ↥T.scheme,
      orderAt (N ^ T.mult ⊔ T.ideal ^ s) x ≤ ((T.mult * s : ℕ) : ℕ∞) := fun x =>
    order_at_sup_powers_le_mul T.base T.structureMap2 N T.ideal T.mult s hSplit23 x
  have hsub : (↑(N ^ T.mult ⊔ T.ideal ^ s).support : Set ↥T.scheme) ⊆
      (↑T.ideal.support : Set ↥T.scheme) := by
    intro x hx
    by_contra hc
    have h0 : orderAt T.ideal x = 0 := (order_at_eq_zero_iff T.ideal x).2 hc
    have h1 : (1 : ℕ∞) ≤ orderAt (N ^ T.mult ⊔ T.ideal ^ s) x :=
      (one_le_order_at_iff_mem_support (N ^ T.mult ⊔ T.ideal ^ s) x).2 hx
    rw [order_at_sup_powers T.base T.structureMap2 N T.ideal T.mult s x] at h1
    have h2 : (1 : ℕ∞) ≤ (s : ℕ∞) * orderAt T.ideal x := le_trans h1 (min_le_right _ _)
    rw [h0, mul_zero] at h2
    simp at h2
  have hnz : SupportContainsNoComponent (N ^ T.mult ⊔ T.ideal ^ s) := by
    rw [support_contains_no_component_iff]
    intro Z hZComp hClosureSubset
    exact (support_contains_no_component_iff T.ideal).1 hT.ideal_ne_zero Z hZComp (hClosureSubset.trans hsub)
  have hOneLeMultS : 1 ≤ T.mult * s := by
    have h := Nat.mul_le_mul hT.one_le_mult hs
    simpa using h
  exact ⟨{ charZero := hT.charZero
           locallyOfFiniteType := hT.locallyOfFiniteType
           ideal_ne_zero := hnz
           one_le_mult := hOneLeMultS
           valid6 := hT.valid6
           smooth := hT.smooth
           hChart8 := hT.hChart8 }, hle⟩

theorem mixed_power_transform_invariants (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {M N : T.scheme.IdealSheafData} (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hSplit23 : ∀ x ∈ orderLocus T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSequence T.structureMap2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i ≤ t.length) :
    t.ideal i =
        MarkedBlowupSequence.residualTransform t N s i ^ T.mult ⊔
          MarkedBlowupSequence.controlledTransform t T.ideal T.mult i ^ s ∧
      BoundaryFactorization (t.boundary i) (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i)
        (MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s i) (MarkedBlowupSequence.residualTransform t N s i) ∧
      ∀ x ∈ orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) T.mult,
        orderAt (MarkedBlowupSequence.residualTransform t N s i) x ≤ (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have hTransformRule : DivisorSupportAvoidsComponents.{u} := divisor_support_avoids_components
  have hUnivProp : OrderPreservedOffExceptional.{u} :=
    order_preserved_of_boundary_hypotheses hG.monomialData
  have hm : 1 ≤ T.mult := hT.one_le_mult
  have hT' := (mixed_power_standard_and_order_le hT hs hSplit23).1
  have key : ∀ j : ℕ, j ≤ t.length →
      (t.ideal j = MarkedBlowupSequence.residualTransform t N s j ^ T.mult ⊔
          MarkedBlowupSequence.controlledTransform t T.ideal T.mult j ^ s ∧
        BoundaryFactorization (t.boundary j) (MarkedBlowupSequence.controlledTransform t T.ideal T.mult j)
          (MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s j) (MarkedBlowupSequence.residualTransform t N s j) ∧
        ∀ x ∈ orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult j) T.mult,
          orderAt (MarkedBlowupSequence.residualTransform t N s j) x ≤ (s : ℕ∞)) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [t.boundary5, MarkedBlowupSequence.residual_transform_zero, MarkedBlowupSequence.controlledTransform_zero,
            Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
            Scheme.IdealSheafData.comap_pow]
        · rw [t.boundary_zero, MarkedBlowupSequence.controlledTransform_zero, MarkedBlowupSequence.boundary_monomial_transform_zero,
            MarkedBlowupSequence.residual_transform_zero]
          exact hsplit.comap_iso2 t.isoZero
        · intro x hx
          have h1 : (T.mult : ℕ∞) ≤ orderAt (T.ideal.comap t.isoZero.hom) x :=
            (mem_order_locus_iff _ _ _).1 hx
          rw [order_at_comap_iso] at h1
          have h2 := hSplit23 _ ((mem_order_locus_iff _ _ _).2 h1)
          show orderAt (N.comap t.isoZero.hom) x ≤ (s : ℕ∞)
          rw [order_at_comap_iso]
          exact h2
    | succ n ih =>
        intro hn
        have hn' : n < t.length := hn
        obtain ⟨ih1, ih2, ih3⟩ := ih (le_of_lt hn')
        have hbl : isBlowup (t.stepMap2 n) (t.center n) := t.step_center_spec n hn'
        have hExceptionalEq : exceptionalIdeal (t.stepMap2 n) (t.center n) = t.exceptionalIdeal2 n := by
          rw [MarkedBlowupSequence.exceptional_eq_comap, exceptional_ideal_eq_comap]
        have hExceptional2 : isEffectiveCartierIdeal (t.exceptionalIdeal2 n) := by
          rw [← hExceptionalEq]
          exact exceptionalIdeal_isLocallyPrincipal hbl
        have hStandard2 := ResolutionProblem.Valid3.stageProblem_valid hTransformRule hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (MarkedBlowupSequence.stageStructureMap t n) :=
          MarkedBlowupSequence.smooth_stageStructureMap hTransformRule hT' t n (le_of_lt hn')
        have : AlgebraicGeometry.Smooth (MarkedBlowupSequence.stageStructureMap t (n + 1)) :=
          MarkedBlowupSequence.smooth_stageStructureMap hTransformRule hT' t (n + 1) hn
        have : AlgebraicGeometry.IsNoetherian (t.obj2 (n + 1)) :=
          MarkedBlowupSequence.isNoetherian_modelOver hTransformRule hT' t (n + 1) hn
        have hCenterSmooth : AlgebraicGeometry.Smooth
            ((t.center n).subschemeι ≫ MarkedBlowupSequence.stageStructureMap t n) := by
          rw [MarkedBlowupSequence.stageStructureMap_eq]
          exact t.smooth_component_union_center n hn'
        have hCenterBoundaryCompat : CenterHasNormalCrossings (MarkedBlowupSequence.stageStructureMap t n) (t.center n) (t.boundary n) := by
          rw [MarkedBlowupSequence.stageStructureMap_eq]
          exact t.component_union_has_normal_crossings n hn'
        have hcos : orderLocus (t.ideal n) (T.mult * s)
            = orderLocus (MarkedBlowupSequence.residualTransform t N s n) s ∩
              orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult n) T.mult := by
          rw [ih1]
          exact order_locus_sup_powers T.base (MarkedBlowupSequence.stageStructureMap t n) _ _ hm hs
        have hOrderEq12 : ∀ x ∈ (t.center n).support,
            orderAt (MarkedBlowupSequence.residualTransform t N s n) x = (s : ℕ∞) := by
          intro x hx
          have hx1 := t.stepValid n hn' hx
          rw [hcos] at hx1
          exact le_antisymm (ih3 x hx1.2) ((mem_order_locus_iff _ _ _).1 hx1.1)
        have hCenterSubset : (↑(t.center n).support : Set ↥(t.obj2 n))
            ⊆ orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult n) T.mult := by
          intro x hx
          have hx1 := t.stepValid n hn' hx
          rw [hcos] at hx1
          exact hx1.2
        have hTransformLe2 : MarkedBlowupSequence.controlledTransform t T.ideal T.mult n ≤ t.center n ^ T.mult :=
          le_center_pow_of_order_locus (MarkedBlowupSequence.stageStructureMap t n) (t.center n) _ (t.boundary n)
            hCenterBoundaryCompat T.mult hCenterSubset
        have hTransformLe : MarkedBlowupSequence.residualTransform t N s n ≤ t.center n ^ s := by
          refine le_center_pow_of_order_locus (MarkedBlowupSequence.stageStructureMap t n) (t.center n) _
            (t.boundary n) hCenterBoundaryCompat s ?_
          intro x hx
          exact (mem_order_locus_iff _ _ _).2 (le_of_eq (hOrderEq12 x hx).symm)
        have hExistsMultFactor : ∃ B : (t.obj2 (n + 1)).IdealSheafData, t.exceptionalIdeal2 n ^ T.mult * B
            = (MarkedBlowupSequence.controlledTransform t T.ideal T.mult n).comap (t.stepMap2 n) := by
          refine (hExceptional2.pow T.mult).exists_mul_eq_of_le ?_
          rw [← hExceptionalEq]
          exact comap_le_exceptional_pow (t.stepMap2 n) hTransformLe2
        have hFactor : ∃ B : (t.obj2 (n + 1)).IdealSheafData, t.exceptionalIdeal2 n ^ s * B
            = (MarkedBlowupSequence.residualTransform t N s n).comap (t.stepMap2 n) := by
          refine (hExceptional2.pow s).exists_mul_eq_of_le ?_
          rw [← hExceptionalEq]
          exact comap_le_exceptional_pow (t.stepMap2 n) hTransformLe
        have hIdealTransformEq : t.exceptionalIdeal2 n ^ T.mult *
            MarkedBlowupSequence.controlledTransform t T.ideal T.mult (n + 1)
            = (MarkedBlowupSequence.controlledTransform t T.ideal T.mult n).comap (t.stepMap2 n) := by
          rw [MarkedBlowupSequence.controlledTransform_succ]
          exact pow_mul_residual_of_exists _ _ _ hExistsMultFactor
        have hNTransformEq : t.exceptionalIdeal2 n ^ s * MarkedBlowupSequence.residualTransform t N s (n + 1)
            = (MarkedBlowupSequence.residualTransform t N s n).comap (t.stepMap2 n) := by
          rw [MarkedBlowupSequence.residual_transform_succ]
          exact pow_mul_residual_of_exists _ _ _ hFactor
        have hIdealExceptionalEq : exceptionalIdeal (t.stepMap2 n) (t.center n) ^ T.mult *
            MarkedBlowupSequence.controlledTransform t T.ideal T.mult (n + 1)
            = (MarkedBlowupSequence.controlledTransform t T.ideal T.mult n).comap (t.stepMap2 n) := by
          rw [hExceptionalEq]
          exact hIdealTransformEq
        have hNExceptionalEq : exceptionalIdeal (t.stepMap2 n) (t.center n) ^ s *
            MarkedBlowupSequence.residualTransform t N s (n + 1)
            = (MarkedBlowupSequence.residualTransform t N s n).comap (t.stepMap2 n) := by
          rw [hExceptionalEq]
          exact hNTransformEq
        have hFactorExists : ∃ residual3 : (t.obj2 (n + 1)).IdealSheafData,
            exceptionalIdeal (t.stepMap2 n) (t.center n) ^ T.mult * residual3
              = (MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s n).comap (t.stepMap2 n) *
                exceptionalIdeal (t.stepMap2 n) (t.center n) ^ s :=
          exists_monomial_transform_factor hG _ hStandard2 (t.center n) hCenterSmooth hCenterBoundaryCompat _
            (t.stepMap2 n) hbl _ _ _ T.mult s ih2 hCenterSubset hOrderEq12 _ hIdealExceptionalEq _ hNExceptionalEq
        have hMTransformEq : t.exceptionalIdeal2 n ^ T.mult * MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s (n + 1)
            = (MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s n).comap (t.stepMap2 n) *
              t.exceptionalIdeal2 n ^ s := by
          rw [MarkedBlowupSequence.boundary_monomial_transform_succ]
          refine pow_mul_residual_of_exists _ _ _ ?_
          obtain ⟨residual3, hBSpec⟩ := hFactorExists
          refine ⟨residual3, ?_⟩
          rw [← hExceptionalEq]
          exact hBSpec
        have hMExceptionalEq : exceptionalIdeal (t.stepMap2 n) (t.center n) ^ T.mult *
            MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s (n + 1)
            = (MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s n).comap (t.stepMap2 n) *
              exceptionalIdeal (t.stepMap2 n) (t.center n) ^ s := by
          rw [hExceptionalEq]
          exact hMTransformEq
        refine ⟨?_, ?_, ?_⟩
        · have hProductPowerEq : t.exceptionalIdeal2 n ^ (T.mult * s) * t.ideal (n + 1)
              = (t.ideal n).comap (t.stepMap2 n) := by
            rw [← hExceptionalEq]
            exact t.idealStep n hn'
          have hIdealFactor : t.exceptionalIdeal2 n ^ (T.mult * s) * t.ideal (n + 1)
              = t.exceptionalIdeal2 n ^ (T.mult * s) *
                (MarkedBlowupSequence.residualTransform t N s (n + 1) ^ T.mult ⊔
                  MarkedBlowupSequence.controlledTransform t T.ideal T.mult (n + 1) ^ s) := by
            rw [hProductPowerEq, ih1, Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow,
              Scheme.IdealSheafData.comap_pow, ← hNTransformEq, ← hIdealTransformEq, mul_pow, mul_pow, ← pow_mul,
              ← pow_mul, Scheme.IdealSheafData.mul_inf, Nat.mul_comm s T.mult]
          exact (hExceptional2.pow (T.mult * s)).mul_left_cancel2 hIdealFactor
        · rw [t.boundaryStep n hn']
          exact boundaryFactorization_after_blowup hG _ hStandard2 (t.center n) hCenterSmooth hCenterBoundaryCompat _
            (t.stepMap2 n) hbl _ _ _ T.mult s ih2 hCenterSubset hOrderEq12 _ hIdealExceptionalEq _ hNExceptionalEq _ hMExceptionalEq
        · intro x hx
          by_cases hxE : x ∈ (exceptionalIdeal (t.stepMap2 n) (t.center n)).support
          · exact hG.resolution2 _ hStandard2 (t.center n) hCenterSmooth hCenterBoundaryCompat _
              (t.stepMap2 n) hbl _ s hOrderEq12 _ hNExceptionalEq x hxE
          · have hcs : orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult (n + 1)) T.mult
                ⊆ ⇑(t.stepMap2 n) ⁻¹'
                  orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult n) T.mult :=
              controlled_order_locus_subset_preimage hUnivProp _ hStandard2 (t.center n) _ (t.stepMap2 n)
                hbl _ T.mult hCenterSubset _ hIdealExceptionalEq T.mult le_rfl
            have hxP : (t.stepMap2 n) x ∈
                orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult n) T.mult := hcs hx
            have hIh := ih3 _ hxP
            have hoff := hG.monomialData.blowupChartAt _ hStandard2 _
              (t.stepMap2 n) (t.center n) hbl x hxE (MarkedBlowupSequence.residualTransform t N s n)
            have hOrderComap2 : orderAt ((MarkedBlowupSequence.residualTransform t N s n).comap (t.stepMap2 n)) x
                = orderAt (MarkedBlowupSequence.residualTransform t N s n) ((t.stepMap2 n) x) := hoff
            have hx0 : orderAt (t.exceptionalIdeal2 n) x = 0 := by
              rw [← hExceptionalEq]
              exact (order_at_eq_zero_iff _ _).2 hxE
            have hOrderComap :
                orderAt ((MarkedBlowupSequence.residualTransform t N s n).comap (t.stepMap2 n)) x
                  = orderAt (MarkedBlowupSequence.residualTransform t N s (n + 1)) x := by
              rw [← hNTransformEq, order_at_mul T.base (MarkedBlowupSequence.stageStructureMap t (n + 1)),
                order_at_pow T.base (MarkedBlowupSequence.stageStructureMap t (n + 1)), hx0, mul_zero, zero_add]
            rw [← hOrderComap, hOrderComap2]
            exact hIh
  exact key i hi

theorem mixed_power_center_and_divisibility (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {M N : T.scheme.IdealSheafData} (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hSplit23 : ∀ x ∈ orderLocus T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSequence T.structureMap2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (i : ℕ) (hi : i < t.length) :
    (∀ x ∈ (t.center i).support,
        orderAt (MarkedBlowupSequence.residualTransform t N s i) x = (s : ℕ∞)) ∧
      (↑(t.center i).support : Set ↥(t.obj2 i)) ⊆
        orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) T.mult ∧
      (∃ A : (t.obj2 (i + 1)).IdealSheafData,
        t.exceptionalIdeal2 i ^ T.mult * A =
          (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i).comap (t.stepMap2 i)) ∧
      (∃ B : (t.obj2 (i + 1)).IdealSheafData,
        t.exceptionalIdeal2 i ^ s * B =
          (MarkedBlowupSequence.residualTransform t N s i).comap (t.stepMap2 i)) ∧
      (∃ C : (t.obj2 (i + 1)).IdealSheafData,
        t.exceptionalIdeal2 i ^ T.mult * C =
          (MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s i).comap (t.stepMap2 i) *
            t.exceptionalIdeal2 i ^ s) := by
  classical
  have hTransformRule : DivisorSupportAvoidsComponents.{u} := divisor_support_avoids_components
  have hStandard10 : (T.withIdealMult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).Valid3 :=
    (mixed_power_standard_and_order_le hT hs hSplit23).1
  have hStandard : ((T.withIdealMult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).stageProblem t i).Valid3 :=
    ResolutionProblem.Valid3.stageProblem_valid hTransformRule hStandard10 t i (le_of_lt hi)
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.stageStructureMap i) :=
    MarkedBlowupSequence.smooth_stageStructureMap hTransformRule hStandard10 t i (le_of_lt hi)
  have hNoetherian : AlgebraicGeometry.IsNoetherian (t.obj2 (i + 1)) :=
    MarkedBlowupSequence.isNoetherian_modelOver hTransformRule hStandard10 t (i + 1) hi
  obtain ⟨hStepIdeal, hStepSplit, hStepCompat2⟩ :=
    mixed_power_transform_invariants hG hT hsplit hs hSplit23 t i (le_of_lt hi)
  have hExceptionalEq : t.exceptionalIdeal2 i = exceptionalIdeal (t.stepMap2 i) (t.center i) := by
    rw [MarkedBlowupSequence.exceptional_eq_comap, exceptional_ideal_eq_comap]
  have hbl : isBlowup (t.stepMap2 i) (t.center i) := t.step_center_spec i hi
  have hStepCenterCompat : CenterHasNormalCrossings (t.stageStructureMap i) (t.center i) (t.boundary i) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact t.component_union_has_normal_crossings i hi
  have hSmooth31 : AlgebraicGeometry.Smooth ((t.center i).subschemeι ≫ t.stageStructureMap i) := by
    rw [MarkedBlowupSequence.stageStructureMap_eq]
    exact t.smooth_component_union_center i hi
  have key : ∀ x ∈ (t.center i).support,
      orderAt (MarkedBlowupSequence.residualTransform t N s i) x = (s : ℕ∞) ∧
        (T.mult : ℕ∞) ≤ orderAt (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) x := by
    intro x hx
    have hx0 : ((T.mult * s : ℕ) : ℕ∞) ≤ orderAt (t.ideal i) x :=
      (mem_order_locus_iff _ _ _).1 (t.stepValid i hi hx)
    rw [hStepIdeal, order_at_sup_powers T.base (t.stageStructureMap i) _ _ _ _ x, le_min_iff,
      Nat.cast_mul] at hx0
    obtain ⟨h1, h2⟩ := hx0
    have hSLeOrder : (s : ℕ∞) ≤ orderAt (MarkedBlowupSequence.residualTransform t N s i) x :=
      (enat_nat_mul_le_mul_iff hT.one_le_mult s _).1 h1
    have h2' : (T.mult : ℕ∞) ≤ orderAt (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) x := by
      refine (enat_nat_mul_le_mul_iff hs T.mult _).1 ?_
      rwa [mul_comm ((s : ℕ∞)) ((T.mult : ℕ∞))]
    exact ⟨le_antisymm (hStepCompat2 x ((mem_order_locus_iff _ _ _).2 h2')) hSLeOrder, h2'⟩
  have hCenterSubset : (↑(t.center i).support : Set ↥(t.obj2 i)) ⊆
      orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) T.mult := by
    intro x hx
    exact (mem_order_locus_iff _ _ _).2 (key x hx).2
  have hOrderEq12 : (↑(t.center i).support : Set ↥(t.obj2 i)) ⊆
      orderLocus (MarkedBlowupSequence.residualTransform t N s i) s := by
    intro x hx
    exact (mem_order_locus_iff _ _ _).2 (le_of_eq (key x hx).1.symm)
  have hTransformLe2 : MarkedBlowupSequence.controlledTransform t T.ideal T.mult i ≤ t.center i ^ T.mult :=
    le_center_pow_of_order_locus (t.stageStructureMap i) (t.center i)
      (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) (t.boundary i) hStepCenterCompat T.mult hCenterSubset
  have hTransformLe : MarkedBlowupSequence.residualTransform t N s i ≤ t.center i ^ s :=
    le_center_pow_of_order_locus (t.stageStructureMap i) (t.center i)
      (MarkedBlowupSequence.residualTransform t N s i) (t.boundary i) hStepCenterCompat s hOrderEq12
  obtain ⟨B', hB', -⟩ := blowup_exists_unique_pow_quotient (t.stepMap2 i) (t.center i)
    (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) T.mult hbl hTransformLe2
  obtain ⟨A', hA', -⟩ := blowup_exists_unique_pow_quotient (t.stepMap2 i) (t.center i)
    (MarkedBlowupSequence.residualTransform t N s i) s hbl hTransformLe
  obtain ⟨C', hC'⟩ := exists_monomial_transform_factor hG _ hStandard
    (t.center i) hSmooth31 hStepCenterCompat (t.obj2 (i + 1)) (t.stepMap2 i) hbl
    (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i)
    (MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s i)
    (MarkedBlowupSequence.residualTransform t N s i) T.mult s hStepSplit hCenterSubset
    (fun x hx => (key x hx).1) B' hB' A' hA'
  refine ⟨fun x hx => (key x hx).1, hCenterSubset, ⟨B', ?_⟩, ⟨A', ?_⟩, ⟨C', ?_⟩⟩
  · rw [hExceptionalEq]
    exact hB'
  · rw [hExceptionalEq]
    exact hA'
  · rw [hExceptionalEq]
    exact hC'

private theorem controlled_transform_eq_data {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    MarkedBlowupSequence.controlledTransform s I m i
      = ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledIdeal I m i := by
  induction i with
  | zero =>
      exact (BlowupSequenceData.controlledIdeal_zero ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m).symm
  | succ n ih =>
      have h2 := BlowupSequenceData.controlledIdeal_succ ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun idealSheaf : (s.obj2 n).IdealSheafData =>
          divideByIdealPower (idealSheaf.comap (s.stepMap2 n)) (s.exceptionalIdeal2 n) m) ih

private theorem comap_transform_eq_of_marked_sequence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p J μ E) (I : X.IdealSheafData) (m i : ℕ) :
    (MarkedBlowupSequence.controlledTransform s I m i).comap (s.stepMap2 i)
      = (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledIdeal I m i).comap
          (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).map i) :=
  congrArg (fun idealSheaf : (s.obj2 i).IdealSheafData => idealSheaf.comap (s.stepMap2 i))
    (controlled_transform_eq_data s I m i)

theorem mixed_power_marked_admissible (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) {M N : T.scheme.IdealSheafData}
    (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hSplit23 : ∀ x ∈ orderLocus T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSequence T.structureMap2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary) :
    (MarkedBlowupSequenceData.ofMarkedSequence t).toBlowupSequenceData.MarkedAdmissible T.structureMap2 T.ideal T.mult
      T.boundary := by
  have hMarkedData := (MarkedBlowupSequenceData.ofMarkedSequence t).toBlowupSequenceData_admissible
  refine ⟨?_, ?_, hMarkedData.smooth_component_union_center, hMarkedData.component_union_has_normal_crossings⟩
  · intro i hi
    have hi' : i < t.length := hi
    obtain ⟨A, hA⟩ := (mixed_power_center_and_divisibility hG hT hsplit hs hSplit23 t i hi').2.2.1
    exact ⟨A, hA.trans (comap_transform_eq_of_marked_sequence t T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < t.length := hi
    have hsub := (mixed_power_center_and_divisibility hG hT hsplit hs hSplit23 t i hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ orderAt (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) x :=
      (mem_order_locus_iff _ _ _).1 (hsub hx)
    have he : orderAt (MarkedBlowupSequence.controlledTransform t T.ideal T.mult i) x
        = orderAt (((MarkedBlowupSequenceData.ofMarkedSequence t).toBlowupSequenceData).controlledIdeal T.ideal T.mult i) x :=
      congrArg (fun idealSheaf : (t.obj2 i).IdealSheafData => orderAt idealSheaf x)
        (controlled_transform_eq_data t T.ideal T.mult i)
    exact (mem_order_locus_iff _ _ _).2 (he ▸ h1)

theorem terminal_boundary_factors_eq (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}}
    (hT : T.Valid3) {M N : T.scheme.IdealSheafData}
    (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hSplit23 : ∀ x ∈ orderLocus T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSequence T.structureMap2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hTop : (T.subst (t.obj2 t.length) (t.stageStructureMap t.length)
      (MarkedBlowupSequence.controlledTransform t T.ideal T.mult t.length) (t.boundary t.length)).Valid3) :
    residualPart (t.boundary t.length)
        (MarkedBlowupSequence.controlledTransform t T.ideal T.mult t.length) =
        MarkedBlowupSequence.residualTransform t N s t.length ∧
      boundaryMonomialPart (t.boundary t.length)
        (MarkedBlowupSequence.controlledTransform t T.ideal T.mult t.length) =
        MarkedBlowupSequence.boundaryMonomialTransform t M T.mult s t.length := by
  have hStepProp := (mixed_power_transform_invariants hG hT hsplit hs hSplit23 t t.length le_rfl).2.1
  exact ⟨hG.residual_part_eq_of_boundary_factorization _ hTop _ _ hStepProp, hG.monomial_part_eq_of_unique _ hTop _ _ hStepProp⟩

theorem residual_order_lt_of_mixed_empty (hG : ResolutionBlowupHypotheses.{u}) {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {M N : T.scheme.IdealSheafData} (hsplit : BoundaryFactorization T.boundary T.ideal M N)
    {s : ℕ} (hs : 1 ≤ s)
    (hSplit23 : ∀ x ∈ orderLocus T.ideal T.mult, orderAt N x ≤ (s : ℕ∞))
    (t : MarkedBlowupSequence T.structureMap2 (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s) T.boundary)
    (hempty : orderLocus (t.ideal t.length) (T.mult * s) = ∅) :
    ∀ x ∈ orderLocus (MarkedBlowupSequence.controlledTransform t T.ideal T.mult t.length) T.mult,
      orderAt (MarkedBlowupSequence.residualTransform t N s t.length) x < (s : ℕ∞) := by
  classical
  have hTransformRule : DivisorSupportAvoidsComponents.{u} := divisor_support_avoids_components
  have hStandard10 : (T.withIdealMult (N ^ T.mult ⊔ T.ideal ^ s) (T.mult * s)).Valid3 :=
    (mixed_power_standard_and_order_le hT hs hSplit23).1
  have hchar : CharZero T.base := hT.charZero
  have hsmooth : AlgebraicGeometry.Smooth (t.stageStructureMap t.length) :=
    MarkedBlowupSequence.smooth_stageStructureMap hTransformRule hStandard10 t t.length le_rfl
  obtain ⟨hFirst2, -, -⟩ := mixed_power_transform_invariants hG hT hsplit hs hSplit23 t t.length le_rfl
  rw [hFirst2] at hempty
  exact (order_locus_sup_powers_empty_iff T.base (t.stageStructureMap t.length)
      (MarkedBlowupSequence.residualTransform t N s t.length)
      (MarkedBlowupSequence.controlledTransform t T.ideal T.mult t.length) hT.one_le_mult hs).1 hempty

end Transform2

end SchemeGeometry

end
