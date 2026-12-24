/- Reading edition
Combines strict transform support comparisons and coefficient ideal bounds to establish
standardness of auxiliary problems and verify order and adapted hypersurface conditions on
coefficient covers.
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

namespace BlowupSequenceData

theorem boundary_list_eq_map_append_nil {X : Scheme.{u}} (d : BlowupSequenceData X)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.boundaryList2 L i = L.map (d.strictTransformAt i) ++ d.boundaryList2 ([] : List X.IdealSheafData) i := by
  have h := d.boundary_transform_append L ([] : List X.IdealSheafData) i
  rwa [List.append_nil] at h

private theorem support_subset_of_strict_mono {X : Scheme.{u}} (d : BlowupSequenceData X)
    (D : X.IdealSheafData)
    (K : ∀ t : ℕ, (d.obj t).IdealSheafData) (h0 : K 0 = D.comap d.isoZero.hom)
    (hStep17 : ∀ t, t < d.length →
      K (t + 1) = strictTransformIdeal (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (hsupp : ∀ (i : ℕ), i < d.length → ∀ (A B : (d.obj i).IdealSheafData),
      ((A.support : Set ↥(d.obj i)) ⊆ (B.support : Set ↥(d.obj i))) →
      ((strictTransformIdeal (d.map i) (d.center i) A).support : Set ↥(d.obj (i + 1))) ⊆
        ((strictTransformIdeal (d.map i) (d.center i) B).support : Set ↥(d.obj (i + 1))))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.strictTransformAt t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  have key : ∀ s, s ≤ d.length →
      ((d.strictTransformAt s D).support : Set ↥(d.obj s)) ⊆ ((K s).support : Set ↥(d.obj s)) := by
    intro s
    induction s with
    | zero =>
        intro _ x hx
        have hz : K 0 = d.strictTransformAt 0 D := by rw [h0, strict_transform_zero]
        rw [hz]
        exact hx
    | succ n ih =>
        intro hn
        have hlt : n < d.length := hn
        have hle := ih (Nat.le_of_lt hlt)
        rcases hStep17 n hlt with hh | hh
        · rw [hh, strict_transform_succ]
          exact hsupp n hlt (d.strictTransformAt n D) (K n) hle
        · rw [hh, strict_transform_succ]
          intro y hy
          have h1 := strict_transform_support_subset (d.map n) (d.center n)
            (d.strictTransformAt n D) hy
          have h2 := hle h1
          exact (one_le_order_at_iff_mem_support ((K n).comap (d.map n)) y).1
            (le_trans ((one_le_order_at_iff_mem_support (K n) _).2 h2)
              (order_at_le_order_at_comap (d.map n) (K n) y))
  exact key t ht

theorem strict_support_subset_mixed_transform {X : Scheme.{u}} (d : BlowupSequenceData X)
    (hN : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (D : X.IdealSheafData) (K : ∀ t : ℕ, (d.obj t).IdealSheafData)
    (h0 : K 0 = D.comap d.isoZero.hom)
    (hStep17 : ∀ t, t < d.length →
      K (t + 1) = strictTransformIdeal (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.strictTransformAt t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  refine support_subset_of_strict_mono d D K h0 hStep17 ?_ t ht
  intro i hi A B hAB
  have := hN (i + 1) hi
  have := SchemeGeometry.quasi_compact_off_center_inclusion (d.map i) (d.center i) A
  have := SchemeGeometry.quasi_compact_off_center_inclusion (d.map i) (d.center i) B
  rw [strict_support_eq_closure_preimage, strict_support_eq_closure_preimage]
  exact closure_mono (Set.sdiff_subset_sdiff_left (Set.preimage_mono hAB))

end BlowupSequenceData

namespace BoundarySeparation

private theorem penultimate_eq_top_of_empty_locus (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hempty : orderLocus A m = ∅) : penultimateIdeal k p A m = ⊤ := by
  have hlt : m - 1 < m := by omega
  have h := order_locus_iterated_deriv_eq k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega, hempty] at h
  refine (Scheme.IdealSheafData.eq_top_iff_support_empty _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy' : y ∈ orderLocus (iteratedDerivIdealSheaf k p (m - 1) A) 1 := by
    refine (mem_order_locus_one_iff _ y).2 ?_
    rw [← penultimateIdeal_eq_iterate]
    exact hy
  rw [h] at hy'
  exact hy'

private theorem weighted_deriv_prod_le_coeff_ideal (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (c : ℕ → ℕ)
    (hc : coefficientWeight2 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * c j) :
    (List.map (fun j => iteratedDerivIdealSheaf k p j A ^ c j) (List.range μ)).prod ≤
      coefficientIdeal k p A μ := by
  unfold SchemeGeometry.coefficientIdeal SchemeGeometry.weightedDerivativeIdeal
  exact le_iSup
    (fun d : {e : ℕ → ℕ // coefficientWeight2 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * e j} =>
      (List.map (fun j => iteratedDerivIdealSheaf k p j A ^ d.1 j) (List.range μ)).prod) ⟨c, hc⟩

private theorem stalk_prod_eq_top_of_forall {X : Scheme.{u}} (x : ↥X) :
    ∀ L : List X.IdealSheafData, (∀ I ∈ L, stalkIdeal I x = ⊤) → stalkIdeal L.prod x = ⊤ := by
  intro L
  induction L with
  | nil =>
      intro _
      have h0 := stalk_ideal_pow (⊤ : X.IdealSheafData) 0 x
      rw [pow_zero, pow_zero] at h0
      rw [List.prod_nil, h0, Ideal.one_eq_top]
  | cons I L ih =>
      intro h
      rw [List.prod_cons, stalk_ideal_mul, h I (by simp),
        ih (fun J hJMem => h J (by simp [hJMem]))]
      simp

private theorem coeff_order_locus_empty_of_empty (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hempty : orderLocus A μ = ∅) : orderLocus (coefficientIdeal k p A μ) (coefficientWeight2 μ) = ∅ := by
  have hE : 1 ≤ coefficientWeight2 μ := one_le_coefficient_weight μ
  have hPenultTop : penultimateIdeal k p A μ = ⊤ :=
    penultimate_eq_top_of_empty_locus k p A μ hμ hempty
  have hDerivTop : ∀ y : ↥P, stalkIdeal (iteratedDerivIdealSheaf k p (μ - 1) A) y = ⊤ := by
    intro y
    rw [← penultimateIdeal_eq_iterate, hPenultTop]
    exact stalk_ideal_top y
  have hsum : (∑ j ∈ Finset.range μ, (μ - j) * (if j = μ - 1 then coefficientWeight2 μ else 0))
      = coefficientWeight2 μ := by
    rw [Finset.sum_eq_single (μ - 1)]
    · simp [show μ - (μ - 1) = 1 from by omega]
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (show μ - 1 < μ from by omega)) hcon
  have hle : (List.map
      (fun j => iteratedDerivIdealSheaf k p j A ^ (if j = μ - 1 then coefficientWeight2 μ else 0))
      (List.range μ)).prod ≤ coefficientIdeal k p A μ :=
    weighted_deriv_prod_le_coeff_ideal k p A μ
      (fun j => if j = μ - 1 then coefficientWeight2 μ else 0) (le_of_eq hsum.symm)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hListTop : stalkIdeal (List.map
      (fun j => iteratedDerivIdealSheaf k p j A ^ (if j = μ - 1 then coefficientWeight2 μ else 0))
      (List.range μ)).prod x = ⊤ := by
    refine stalk_prod_eq_top_of_forall x _ ?_
    intro I hI
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
    simp only [stalk_ideal_pow]
    split_ifs with hjEq7
    · rw [hjEq7, hDerivTop x, ← Ideal.one_eq_top, one_pow]
    · rw [pow_zero]
      exact Ideal.one_eq_top
  have hmono := stalk_ideal_mono hle x
  rw [hListTop] at hmono
  have htop : stalkIdeal (coefficientIdeal k p A μ) x = ⊤ := top_le_iff.mp hmono
  have hx1 : x ∈ orderLocus (coefficientIdeal k p A μ) 1 :=
    order_locus_antitone_threshold (coefficientIdeal k p A μ) hE hx
  have hxs : x ∈ (coefficientIdeal k p A μ).support := (mem_order_locus_one_iff _ x).1 hx1
  exact ((mem_support_iff_stalk_ne_top _ x).1 hxs) htop

theorem adapted_hypersurface_coeff_ideal (hCoverCenter : CoverCenterHypotheses.{u}) (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hSplit23 : ∀ x : ↥P, orderAt A x ≤ (μ : ℕ∞)) (H : P.IdealSheafData)
    (hH : IsAdaptedHypersurface k p A μ H) :
    IsAdaptedHypersurface k p (coefficientIdeal k p A μ) (coefficientWeight2 μ) H := by
  by_cases hNonzero : (orderLocus A μ).Nonempty
  · have hmax : HasMaximalOrder A μ := ⟨(order_bounded_by_iff A μ).2 hSplit23, hNonzero⟩
    have hcs : orderLocus (coefficientIdeal k p A μ) (coefficientWeight2 μ) = orderLocus A μ :=
      (hCoverCenter.transformFormula.weighted_ideal_order_properties k P p A μ hμ hmax (coefficientWeight2 μ)
        (one_le_coefficient_weight μ)).1
    have hmi : penultimateIdeal k p (coefficientIdeal k p A μ) (coefficientWeight2 μ) = penultimateIdeal k p A μ :=
      hCoverCenter.transformFormula.weighted_ideal_top_derivative k P p A μ hμ hmax (coefficientWeight2 μ)
        (one_le_coefficient_weight μ)
    intro x
    obtain ⟨U, hAffine2, hxU, hLocalCases⟩ := hH x
    refine ⟨U, hAffine2, hxU, ?_⟩
    rcases hLocalCases with ⟨hdisj, htop⟩ | ⟨n, c, j, hCoordEq31, hCoordSpec⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact hdisj
    · refine Or.inr ⟨n, c, j, hCoordEq31, ?_⟩
      intro i
      rw [hmi]
      exact hCoordSpec i
  · rw [Set.not_nonempty_iff_eq_empty] at hNonzero
    have hcs : orderLocus (coefficientIdeal k p A μ) (coefficientWeight2 μ) = ∅ :=
      coeff_order_locus_empty_of_empty k p A μ hμ hNonzero
    have h1 : penultimateIdeal k p A μ = ⊤ :=
      penultimate_eq_top_of_empty_locus k p A μ hμ hNonzero
    have h2 : penultimateIdeal k p (coefficientIdeal k p A μ) (coefficientWeight2 μ) = ⊤ :=
      penultimate_eq_top_of_empty_locus k p (coefficientIdeal k p A μ) (coefficientWeight2 μ)
        (one_le_coefficient_weight μ) hcs
    intro x
    obtain ⟨U, hAffine2, hxU, hLocalCases⟩ := hH x
    refine ⟨U, hAffine2, hxU, ?_⟩
    rcases hLocalCases with ⟨hdisj, htop⟩ | ⟨n, c, j, hCoordEq31, hCoordSpec⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact Set.disjoint_left.2 (fun y hy => ((Set.mem_empty_iff_false y).mp hy).elim)
    · refine Or.inr ⟨n, c, j, hCoordEq31, ?_⟩
      intro i
      rw [h2, ← h1]
      exact hCoordSpec i

theorem locally_of_finite_type_proj_comp (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.LocallyOfFiniteType (s.proj i ≫ S.structureMap2) := by
  have h := (hCoverCenter.stageGeometry S hV s.toPrincipalization2 i hi).locallyOfFiniteType
  simp at h
  with_unfolding_all exact h

theorem smooth_proj_comp (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Smooth (s.proj i ≫ S.structureMap2) := by
  have h := (hCoverCenter.stageGeometry S hV s.toPrincipalization2 i hi).smooth
  simp at h
  with_unfolding_all exact h

theorem transform_at_eq_strict_transform {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) (i : ℕ) :
    CoordinateCoverResolution.transformAt s H i = s.toBlowupSequenceData.strictTransformAt i H := by
  induction i with
  | zero =>
      rewrite [CoordinateCoverResolution.transformAt_zero, BlowupSequenceData.strict_transform_zero]
      rfl
  | succ n ih =>
      rewrite [CoordinateCoverResolution.transformAt_succ, BlowupSequenceData.strict_transform_succ, ih]
      rfl

theorem snc_singleton_transform_at_zero (S : ResolutionProblem.{u})
    (u : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (H : S.scheme.IdealSheafData)
    (hH : IsSimpleNormalCrossings S.structureMap2 [H]) :
    IsSimpleNormalCrossings (u.proj 0 ≫ S.structureMap2) [CoordinateCoverResolution.transformAt u H 0] := by
  have hProjZero : u.proj 0 = u.isoZero.hom := u.proj_zero
  have h := simpleNormalCrossings_comap_iso S.structureMap2 u.isoZero [H] hH
  rw [CoordinateCoverResolution.transformAt_zero u H, hProjZero]
  exact h

private theorem prod_range_eq_zero_term {X : Scheme.{u}} (f : ℕ → X.IdealSheafData)
    (hf : ∀ j, j ≠ 0 → f j = 1) (n : ℕ) :
    (List.map f (List.range (n + 1))).prod = f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hf (m + 1) (Nat.succ_ne_zero m)]

private theorem support_pow_subset2 {X : Scheme.{u}} (A : X.IdealSheafData) (e : ℕ) :
    ((A ^ e).support : Set ↥X) ⊆ (A.support : Set ↥X) := by
  intro x hx
  have hx' : stalkIdeal (A ^ e) x ≠ ⊤ := (mem_support_iff_stalk_ne_top (A ^ e) x).1 hx
  refine (mem_support_iff_stalk_ne_top A x).2 ?_
  intro htop
  exact hx' (by rw [stalk_ideal_pow, htop, ← Ideal.one_eq_top, one_pow])

private theorem pow_coeff_weight_le_coeff_ideal (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) :
    A ^ coefficientWeight2 μ ≤ coefficientIdeal k p A μ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n + 1 := ⟨μ - 1, by omega⟩
  have hDerivZero : iteratedDerivIdealSheaf k p 0 A = A := rfl
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then coefficientWeight2 (n + 1) else 0)) = (n + 1) * coefficientWeight2 (n + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hcon
  have hc : coefficientWeight2 (n + 1) ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then coefficientWeight2 (n + 1) else 0) := by
    rw [hsum]
    calc coefficientWeight2 (n + 1) = 1 * coefficientWeight2 (n + 1) := (one_mul _).symm
      _ ≤ (n + 1) * coefficientWeight2 (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (le_refl _)
  have hle := weighted_deriv_prod_le_coeff_ideal k p A (n + 1)
    (fun j => if j = 0 then coefficientWeight2 (n + 1) else 0) hc
  have hf : ∀ j : ℕ, j ≠ 0 →
      iteratedDerivIdealSheaf k p j A ^ (if j = 0 then coefficientWeight2 (n + 1) else 0) = 1 := by
    intro j hj
    simp [hj]
  have hA : A ^ coefficientWeight2 (n + 1) ≤
      (List.map (fun j => iteratedDerivIdealSheaf k p j A ^ (if j = 0 then coefficientWeight2 (n + 1) else 0))
        (List.range (n + 1))).prod := by
    rw [prod_range_eq_zero_term
      (fun j => iteratedDerivIdealSheaf k p j A ^ (if j = 0 then coefficientWeight2 (n + 1) else 0)) hf n]
    simp [hDerivZero]
  exact le_trans hA hle

theorem auxiliary_problem_standard (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hNormalCrossings2 : IsSimpleNormalCrossings (s.proj s.length ≫ S.structureMap2)
      (extra ++ (s.boundary s.length).drop keep)) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).Valid3 := by
  have hStarRes := hCoverCenter.stageGeometry S hV s.toPrincipalization2 s.length (le_refl s.length)
  constructor
  case charZero => exact hV.charZero
  case locallyOfFiniteType =>
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map]
    exact hft
  case one_le_mult =>
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_mult]
    exact one_le_coefficient_weight S.mult
  case valid6 =>
    have h := hStarRes.valid6
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map]
    simp at h
    with_unfolding_all exact h
  case smooth =>
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map]
    exact smooth_proj_comp hCoverCenter S hV s s.length (le_refl s.length)
  case hChart8 =>
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map, CoordinateCoverResolutionEquations.auxiliary_problem_boundary]
    exact hNormalCrossings2
  case ideal_ne_zero =>
    have hLemma := hStarRes.ideal_ne_zero
    have hsupp : ((CoordinateCoverRecursion.terminalCoefficientIdeal S s hft).support : Set ↥(s.obj s.length)) ⊆
        ((s.ideal s.length).support : Set ↥(s.obj s.length)) := by
      have : CharZero S.base := hV.charZero
      have : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) :=
        smooth_proj_comp hCoverCenter S hV s s.length (le_refl s.length)
      have := hft
      have hFiniteType := pow_coeff_weight_le_coeff_ideal S.base (s.proj s.length ≫ S.structureMap2)
        (s.ideal s.length) S.mult hV.one_le_mult
      exact Set.Subset.trans (Scheme.IdealSheafData.support_antitone hFiniteType)
        (support_pow_subset2 (s.ideal s.length) (coefficientWeight2 S.mult))
    rw [CoordinateCoverRecursion.auxiliary_problem_ideal]
    unfold SchemeGeometry.SupportContainsNoComponent
    intro T hT hsub
    exact hLemma T hT (Set.Subset.trans hsub hsupp)

theorem auxiliary_stage_locally_noetherian (hCoverHyp : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u})
    (_hV : S.Valid3) (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).Valid3)
    (u : CoordinateCoverRecursion.AuxiliaryMarkedSequence S s hft extra keep) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsLocallyNoetherian ((BlowupSequenceData.ofBlowupSequence u.toBlowupSequence2).obj i) := by
  have hi' : i ≤ u.toBlowupSequence2.length := hi
  have hN : AlgebraicGeometry.IsNoetherian (u.toBlowupSequence2.obj2 i) :=
    MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hVc u i hi'
  exact inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (u.toBlowupSequence2.obj2 i))

abbrev auxiliaryAsMarkedSequence (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (u : CoordinateCoverRecursion.AuxiliaryMarkedSequence S s hft extra keep)
    (hMarkedAdmissible : (BlowupSequenceData.ofBlowupSequence u.toBlowupSequence2).MarkedAdmissible (s.proj s.length ≫ S.structureMap2)
      (s.ideal s.length) S.mult (s.boundary s.length)) :
    MarkedBlowupSequenceData (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
      (s.boundary s.length) :=
  (BlowupSequenceData.ofBlowupSequence u.toBlowupSequence2).toMarked (s.proj s.length ≫ S.structureMap2)
    (s.ideal s.length) S.mult (s.boundary s.length) hMarkedAdmissible

theorem coefficient_cover_problem_standard (hCoverCenter : CoverCenterHypotheses.{u}) (P : ℕ → Prop) (T : ResolutionProblem.{u})
    (h : CoordinateCoverStage.StageHypotheses2 P T) :
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).Valid3 :=
  hCoverCenter.standardCondition T h.valid h.order_bound
    (CoordinateCoverResolutionEquations.coefficient_cover_adapted T h.valid
      (hCoverCenter.standardGeometry T h.valid h.order_bound))

theorem coefficient_cover_order_bound2 (hCoverCenter : CoverCenterHypotheses.{u}) (P : ℕ → Prop) (T : ResolutionProblem.{u})
    (h : CoordinateCoverStage.StageHypotheses2 P T) :
    ∀ x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).scheme,
      orderAt (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).ideal x ≤
        ((CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult : ℕ∞) := by
  have := h.valid.locallyOfFiniteType
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  have hμ : 1 ≤ T.mult := h.valid.one_le_mult
  have hmax : HasMaximalOrder T.ideal T.mult :=
    ⟨(order_bounded_by_iff T.ideal T.mult).2 h.order_bound, h.locusNonempty⟩
  have H := hCoverCenter.transformFormula.weighted_ideal_order_properties T.base T.scheme T.structureMap2 T.ideal
    T.mult hμ hmax (coefficientWeight2 T.mult) (one_le_coefficient_weight T.mult)
  intro x
  exact (order_at_comap_smooth T.base T.structureMap2 (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
    (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid) x).trans_le (H.2 _)

theorem coefficient_cover_coordinate_adapted (hCoverCenter : CoverCenterHypotheses.{u}) (P : ℕ → Prop)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) :
    @IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base _
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).scheme
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2
      (coefficient_cover_problem_standard hCoverCenter P T h).locallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).ideal
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2 :=
    (coefficient_cover_problem_standard hCoverCenter P T h).locallyOfFiniteType
  have key := hCoverCenter.standardCompatibility T h.valid
    (CoordinateCoverResolutionEquations.coefficient_cover_adapted T h.valid
      (hCoverCenter.standardGeometry T h.valid h.order_bound))
  rw [CoordinateCoverResolutionEquations.coefficient_cover_problem_mult]
  exact key

theorem coefficient_cover_coordinate_snc (hCoverCenter : CoverCenterHypotheses.{u}) (P : ℕ → Prop) (T : ResolutionProblem.{u})
    (h : CoordinateCoverStage.StageHypotheses2 P T) :
    IsSimpleNormalCrossings (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2
      [CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid] :=
  hCoverCenter.standardBound T h.valid
    (CoordinateCoverResolutionEquations.coefficient_cover_adapted T h.valid
      (hCoverCenter.standardGeometry T h.valid h.order_bound))

end BoundarySeparation

end SchemeGeometry

end
