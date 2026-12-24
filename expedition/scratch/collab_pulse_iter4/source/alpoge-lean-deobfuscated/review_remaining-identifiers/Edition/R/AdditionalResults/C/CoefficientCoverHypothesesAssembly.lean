/- Reading edition
Defines preservation of standard problems under smooth pullback, bounds orders of the
coefficient ideal, shows the coefficient cover problem is standard with a smooth
coordinate divisor, and assembles cover center hypotheses.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.N.NormalCrossingsCenterExtension
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AdaptedHypersurfacesUnderBlowup
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.B.BlowupOrderLocusContainment
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.C.CoefficientCoverCoordinateRestriction
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.R.ResolutionStageOrderBound
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace AdaptedHypersurfaceComparison

def SmoothPullbackPreservesStandard : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structureMap2 = q → (T.pullbackAlong Y q h).Valid3

theorem smoothPullbackPreservesStandard_iff :
    SmoothPullbackPreservesStandard.{u} ↔
      ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (Y : Scheme.{u})
        (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
        h ≫ T.structureMap2 = q → (T.pullbackAlong Y q h).Valid3 :=
  Iff.rfl

theorem HypersurfaceComparisonHypotheses.smoothPullbackPreservesStandard (ci : HypersurfaceComparisonHypotheses.{u}) :
    SmoothPullbackPreservesStandard.{u} :=
  ci.pullbackCompat

end AdaptedHypersurfaceComparison

namespace CoordinateCoverResolutionEquations

private theorem support_pow_subset3 {X : Scheme.{u}} (I : X.IdealSheafData) (s : ℕ) :
    ((I ^ s).support : Set ↥X) ⊆ (I.support : Set ↥X) := by
  intro x hx
  simp only [SetLike.mem_coe] at hx ⊢
  rw [mem_support_iff_stalk_ne_top] at hx ⊢
  intro hI
  refine hx ?_
  rw [stalk_ideal_pow, hI, Ideal.top_pow]

private theorem list_prod_single_pow {X : Scheme.{u}} (A : ℕ → X.IdealSheafData) (n s : ℕ) :
    (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range (n + 1))).prod = A n ^ s := by
  have h1 : (List.map (fun j => A j ^ (if j = n then s else 0)) (List.range n)).prod = 1 := by
    refine List.prod_eq_one ?_
    intro y hy
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [if_neg (Nat.ne_of_lt hj), pow_zero]
  rw [List.range_succ, List.map_append, List.prod_append, h1, one_mul]
  simp

private theorem exists_ideal_pow_le_weightedDerivative (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m s : ℕ) (hm : 1 ≤ m) :
    ∃ J : X.IdealSheafData, I ≤ J ∧ J ^ s ≤ weightedDerivativeIdeal k p I m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨iteratedDerivIdealSheaf k p n I, le_iteratedDerivIdealSheaf k p n I, ?_⟩
  have h0 : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0))
      = (n + 1 - n) * (if n = n then s else 0) := by
    refine Finset.sum_eq_single n (fun b _ hb => by simp [hb]) (fun h => ?_)
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h
  have hsum : (∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0)) = s := by
    rw [h0, if_pos rfl, Nat.add_sub_cancel_left, one_mul]
  have hc : s ≤ ∑ j ∈ Finset.range (n + 1), (n + 1 - j) * (if j = n then s else 0) := hsum.ge
  have h := prod_derivIdeal_pow_le_weighted k p I (n + 1) s
    (fun j => if j = n then s else 0) hc
  rw [list_prod_single_pow] at h
  exact h

theorem problemCoefficientIdeal_eq (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] :
    problemCoefficientIdeal T hWitness = SchemeGeometry.coefficientIdeal T.base T.structureMap2 T.ideal T.mult :=
  rfl

theorem problemCoefficientIdeal_supportNoComponent (T : ResolutionProblem.{u}) (hWitness : T.Valid3) :
    SupportContainsNoComponent (problemCoefficientIdeal T hWitness) := by
  have := hWitness.locallyOfFiniteType
  obtain ⟨J, hIJ, hJSpec⟩ :=
    exists_ideal_pow_le_weightedDerivative T.base T.structureMap2 T.ideal T.mult (coefficientWeight2 T.mult) hWitness.one_le_mult
  have hle : J ^ coefficientWeight2 T.mult ≤ problemCoefficientIdeal T hWitness := by
    rw [problemCoefficientIdeal_eq T hWitness, coefficient_ideal_def]
    exact hJSpec
  have hnz := hWitness.ideal_ne_zero
  rw [support_contains_no_component_iff] at hnz ⊢
  intro C hC hsub
  refine hnz C hC ?_
  intro x hx
  have h1 := hsub hx
  have h2 := SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hle) h1
  have h3 := support_pow_subset3 J (coefficientWeight2 T.mult) h2
  exact SetLike.coe_subset_coe.2 (Scheme.IdealSheafData.support_antitone hIJ) h3

theorem problemCoefficientIdeal_order_le (htf : WeightedDerivativeIdealTheory.{u}) (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) (x : ↥T.scheme) :
    orderAt (problemCoefficientIdeal T hWitness) x ≤ ((problemCoefficientWeight T : ℕ) : ℕ∞) := by
  have := hWitness.locallyOfFiniteType
  have := hWitness.charZero
  have := hWitness.smooth
  by_cases hemp : orderLocus T.ideal T.mult = ∅
  · have htop : problemCoefficientIdeal T hWitness = ⊤ := by
      rw [problemCoefficientIdeal_eq T hWitness]
      exact coefficientIdeal_eq_top_of_empty_locus T.base T.structureMap2 T.ideal hWitness.one_le_mult hemp
    rw [htop, order_at_top]
    simp
  · have hmax : HasMaximalOrder T.ideal T.mult :=
      ⟨(order_bounded_by_iff T.ideal T.mult).2 hSplit23, Set.nonempty_iff_ne_empty.2 hemp⟩
    have hLE := htf.weighted_ideal_order_properties.order_bound T.base T.scheme T.structureMap2
      T.ideal T.mult hWitness.one_le_mult hmax (coefficientWeight2 T.mult) (one_le_coefficient_weight T.mult)
    rw [order_bounded_by_iff] at hLE
    have h2 : problemCoefficientIdeal T hWitness = weightedDerivativeIdeal T.base T.structureMap2 T.ideal T.mult (coefficientWeight2 T.mult) := by
      rw [problemCoefficientIdeal_eq T hWitness, coefficient_ideal_def]
    rw [h2]
    exact hLE x

theorem coefficientCoverProblem_isStandard (hpb : AdaptedHypersurfaceComparison.SmoothPullbackPreservesStandard.{u})
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T)) :
    (coefficientCoverProblem T hWitness).Valid3 := by
  have hvt := CoefficientCoverGeometry.coefficient_problem_standard T hWitness (problemCoefficientIdeal_supportNoComponent T hWitness)
  have hqc := CoefficientCoverGeometry.coefficient_cover_quasi_compact T hWitness hCompat65
  rw [CoefficientCoverGeometry.coefficient_cover_eq_pullback T hWitness]
  exact @hpb (CoefficientCoverGeometry.coefficientProblem T hWitness) hvt (coefficientCover T hWitness).coverScheme
    (coefficientCoverProjection T hWitness ≫ T.structureMap2) (coefficientCoverProjection T hWitness) (CoordinateCoverResolutionEquations.instSmoothCoefficientCoverProjection T hWitness) hqc rfl

theorem coefficientCover_coordinate_smooth_divisor (hStage5 : AdaptedHypersurfaceComparison.SmoothPullbackPreservesStandard.{u})
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hCompat65 : CoordinateCoverResolution.IsAdaptedCoordinateCover T (coefficientCover T hWitness) hWitness.locallyOfFiniteType
      (problemCoefficientIdeal T hWitness) (problemCoefficientWeight T)) :
    IsSmoothEffectiveCartierDivisor (coefficientCoverProblem T hWitness).structureMap2 (coefficientCoverCoordinateIdeal T hWitness) := by
  refine SchemeGeometry.smooth_cartier_of_local_coordinate (coefficientCoverCoordinateIdeal T hWitness) ?_
  intro x
  obtain ⟨U, hxU, m, c, a, hInjective, hnone, hsome⟩ :=
    (CoefficientCoverCoordinateIdeal.cover_coordinate_normal_crossings_at T hWitness hCompat65 x).exists_adapted_coordinates
  refine ⟨U, hxU, m, c, ?_⟩
  rcases ha : a 0 with _ | t
  · exact Or.inl (hnone 0 (by simp) ha)
  · exact Or.inr ⟨t, hsome 0 (by simp) t ha⟩

end CoordinateCoverResolutionEquations

namespace AdaptedHypersurfaceComparison

theorem coverCenterHypotheses_of_components (htf : WeightedDerivativeIdealTheory.{u}) (hdim : StageDimensionBound.{u})
    (hpb : SmoothPullbackPreservesStandard.{u}) : CoverCenterHypotheses.{u} := by
  refine
    { fieldCompat := ?_
      blowupGeometry := ?_
      sequenceGeometry := ?_
      standardGeometry := ?_
      ambientGeometry := ?_
      stageGeometry := ?_
      orderAt_le_mult_at_resolution_stage := ?_
      coefficient_cover_dim_le := ?_
      standardCondition := ?_
      standardCompatibility := ?_
      standardBound := ?_
      transformFormula := htf }
  · intro k _ _ P P₁ p _ _ _ π _ Z E hESnc hπ A A₁ μ hμ hAOrder hsupp hFactor40 H hH
    exact SchemeGeometry.adapted_transform_of_order_bound k p π Z E hESnc hπ A A₁ μ hμ hAOrder
      hsupp hFactor40 H hH
  · intro X X₁ π Z hπ A A₁ μ hFactor40 hsupp
    exact SchemeGeometry.BlowupOrderLocus.transform_orderLocus_subset_preimage π Z hπ A A₁ μ hFactor40 hsupp
  · intro T hT s i hi
    exact hdim T hT s i hi
  · intro T hWitness hSplit23
    exact CoefficientCoverGeometry.exists_adapted_coefficient_cover T hWitness (CoordinateCoverResolutionEquations.problemCoefficientIdeal_order_le htf T hWitness hSplit23)
  · intro k _ P p _ Z H N hBoundary7 hCenter hZAux hHZ
    exact SchemeGeometry.center_normal_crossings_cons2 p Z H N hCenter hZAux hHZ
  · intro T hT s i hi
    exact ResolutionProblem.Valid3.stageProblem_valid divisor_support_avoids_components hT s i hi
  · intro T hT hSplit23 s i hi x
    exact SchemeGeometry.orderAt_le_mult_at_resolution_stage T hT hSplit23 s i hi x
  · intro T hWitness
    exact CoefficientCoverGeometry.coefficient_cover_dim_le T hWitness
  · intro T hWitness hOrderBound7 hCompat65
    exact CoordinateCoverResolutionEquations.coefficientCoverProblem_isStandard hpb T hWitness hCompat65
  · intro T hWitness hCompat65 _
    exact CoefficientCoverCoordinateIdeal.cover_coordinate_ideal_adapted T hWitness hCompat65
  · intro T hWitness hCompat65
    exact CoefficientCoverCoordinateIdeal.cover_coordinate_singleton_snc T hWitness hCompat65
      (CoordinateCoverResolutionEquations.coefficientCover_coordinate_smooth_divisor hpb T hWitness hCompat65)

theorem coverCenterHypotheses_of_comparison (htf : WeightedDerivativeIdealTheory.{u}) (hdim : StageDimensionBound.{u})
    (ci : HypersurfaceComparisonHypotheses.{u}) : CoverCenterHypotheses.{u} :=
  coverCenterHypotheses_of_components htf hdim (HypersurfaceComparisonHypotheses.smoothPullbackPreservesStandard ci)

end AdaptedHypersurfaceComparison

end SchemeGeometry

end
