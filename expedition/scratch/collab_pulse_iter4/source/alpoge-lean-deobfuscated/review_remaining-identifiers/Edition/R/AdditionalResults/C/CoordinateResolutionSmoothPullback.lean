/- Reading edition
Combines boundary iteration, coefficient ideal hypotheses, and comparison of coordinate
choices to establish smooth pullback compatibility for resolution using a coordinate
ideal.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.A.AppendSequenceIsomorphism
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveCoordinateCoverPullback
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.C.CoefficientCoverCoordinateHypersurface
import R.AdditionalResults.A.AdaptedHypersurfaceChoiceIndependence
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.A.AdaptedHypersurfacesAlongBlowups
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem penultimate_ideal_smooth_pullback (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    penultimateIdeal k (g ≫ p) (A.comap g) μ = (penultimateIdeal k p A μ).comap g := by
  unfold penultimateIdeal
  exact iterated_deriv_ideal_sheaf_smooth_comap k p g (μ - 1) A

private theorem restrict_comap_eq_comap_restrict2 {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    restrictIdeal2 (J.comap g) V =
      (restrictIdeal2 J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold SchemeGeometry.restrictIdeal2
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem etale_restrict_singleton_coord_ideal {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) :
    ((EtaleCoordinateChart.pullbackEtale g c).restrict2 hVU).coordinateIdeal {j} =
      (c.coordinateIdeal {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold SchemeGeometry.EtaleCoordinateChart.coordinateIdeal
  simp [EtaleCoordinateChart.restrict_map4, EtaleCoordinateChart.pullback_etale_map]

theorem IsAdaptedHypersurface.etale_pullback (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : IsAdaptedHypersurface k p A μ H) :
    IsAdaptedHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [is_adapted_hypersurface_iff] at h ⊢
  intro y
  obtain ⟨U, hUAffine, hyU, hUProp⟩ := h (g.base y)
  have hyMemPreimage : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, hVAffine, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset hyMemPreimage
  refine ⟨V, hVAffine, hyV, ?_⟩
  rcases hUProp with ⟨hdisj, htop⟩ | ⟨n, c, j, hCoordEq31, hPenultEq⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [order_locus_comap_smooth k p g A μ, Set.disjoint_left]
      intro a ha haProp
      have ha' : g.base a ∈ orderLocus A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU haProp)
    · rw [restrict_comap_eq_comap_restrict2 g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (EtaleCoordinateChart.pullbackEtale g c).restrict2 hVU, j, ?_, ?_⟩
    · rw [restrict_comap_eq_comap_restrict2 g H U V hVU, hCoordEq31, etale_restrict_singleton_coord_ideal g hVU c j]
    · refine (is_adapted_coordinate_iff _ _ _ _ _ j).mpr ?_
      rw [penultimate_ideal_smooth_pullback k p g A μ,
        restrict_comap_eq_comap_restrict2 g (penultimateIdeal k p A μ) U V hVU,
        etale_restrict_singleton_coord_ideal g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((is_adapted_coordinate_iff _ _ _ _ c j).mp hPenultEq)

namespace CoordinateResolutionPullback

def CoefficientPenultimateContainment : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → HasMaximalOrder A μ →
      PenultimateProductContainment k p (coefficientIdeal k p A μ) (coefficientWeight2 μ)

def CoordinateIdealSmoothPullback : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, IsAdaptedHypersurface k p A μ H →
        IsAdaptedHypersurface k (g ≫ p) (A.comap g) μ (H.comap g)

theorem marked_stages_locally_noetherian (hCoverHyp : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have hNoetherian : AlgebraicGeometry.IsNoetherian (s.toPrincipalization2.obj2 i) :=
    MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hV s.toPrincipalization2 i
      (s.le_principalization_length hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.toPrincipalization2.obj2 i)
  infer_instance

theorem auxiliary_problem_standard_nil_zero (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2)) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft ([] : List (s.obj s.length).IdealSheafData) 0).Valid3 := by
  refine BoundarySeparation.auxiliary_problem_standard hCoverCenter S hV s hft [] 0 ?_
  have hStageSpec2 : (S.stageProblem s.toPrincipalization2 s.length).Valid3 :=
    ResolutionProblem.Valid3.stageProblem_valid divisor_support_avoids_components hV s.toPrincipalization2 s.length
      (s.le_principalization_length (le_refl s.length))
  have h := hStageSpec2.hChart8
  rw [ResolutionProblem.stageProblem_structureMap, ResolutionProblem.stageProblem_boundary,
    MarkedBlowupSequence.stageStructureMap_eq, MarkedBlowupSequenceData.toPrincipalization_proj] at h
  exact h

theorem order_locus_disjoint_take_zero (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      orderLocus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem exists_index_of_mem_take {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | hSpecAux
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, hSmoothEtale, hComapEntry⟩ := ih m D hSpecAux
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hSmoothEtale, hComapEntry⟩

theorem order_locus_disjoint_boundary_prefix (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (n : ℕ)
    (h : BoundarySeparation.OrderLocusAvoidsBoundary S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      orderLocus (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, hSmoothEtale, hComapEntry⟩ := exists_index_of_mem_take (s.boundary s.length) n D hD
  have key := h i hSmoothEtale hi
  rw [hComapEntry] at key
  exact key

theorem boundary_index_lt_final_length (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.boundaryList2 S.boundary s.length = s.boundary s.length :=
    MarkedBlowupSequenceData.boundary_transform_eq_marked_boundary s s.length le_rfl
  have h2 : s.boundaryList2 S.boundary s.length
      = S.boundary.map (s.toBlowupSequenceData.strictTransformAt s.length) ++
        s.boundaryList2 ([] : List S.scheme.IdealSheafData) s.length :=
    BlowupSequenceData.boundary_list_eq_map_append_nil s.toBlowupSequenceData S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem order_bound_smooth_pullback (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(CoordinateCoverRecursion.pullbackProblem S q).scheme,
      orderAt (CoordinateCoverRecursion.pullbackProblem S q).ideal x ≤ (((CoordinateCoverRecursion.pullbackProblem S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.structureMap2 := hV.smooth
  intro x
  have h : orderAt (S.ideal.comap q) x = orderAt S.ideal (q x) :=
    order_at_comap_smooth S.base S.structureMap2 q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev partialBoundaryResolution (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) (S : ResolutionProblem.{u}) (n : ℕ) :
    MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary :=
  CoordinateCoverResolution.iterateBoundaryResolution hinv T (fun S' _ i => A i S') S n

theorem separationInvariant_iterate (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hDimMono2 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : IsSimpleNormalCrossings S.structureMap2 [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    BoundarySeparation.SeparationInvariant S H (partialBoundaryResolution hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show BoundarySeparation.SeparationInvariant S H (partialBoundaryResolution hinv T A S 0) 0
      have h0 : partialBoundaryResolution hinv T A S 0
          = trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary :=
        CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero hinv T (fun S' _ i => A i S') S
      have h1 : (partialBoundaryResolution hinv T A S 0).toBlowupSequenceData = BlowupSequenceData.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary => s.toBlowupSequenceData) h0)
          (trivialMarked_data_eq_empty S.structureMap2 S.ideal S.mult S.boundary)
      have hlen : (partialBoundaryResolution hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : BlowupSequenceData S.scheme => d.length) h1)
          (BlowupSequenceData.empty_length S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact BoundarySeparation.snc_singleton_transform_at_zero S (partialBoundaryResolution hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show BoundarySeparation.SeparationInvariant S H (partialBoundaryResolution hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : BoundarySeparation.SeparationInvariant S H
          (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S
            (partialBoundaryResolution hinv T A S n) [] 0 n) (n + 1) :=
        BoundarySeparation.separationInvariant_recursive_step hCoverCenter hinv P hmono A B hspec T hBase73 S hV hO
          hDimMono2 H hH (partialBoundaryResolution hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have hRecEq : partialBoundaryResolution hinv T A S (n + 1)
          = CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S
              (partialBoundaryResolution hinv T A S n) [] 0 n :=
        CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T (fun S' _ i => A i S') S n
      rw [hRecEq]
      exact key

private theorem sequence_pullback_of_lengths_zero {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence2 X') (s : BlowupSequence2 X) (ht : t.length = 0) (hs : s.length = 0) :
    IsSequencePullback g t s :=
  SequencePullbackData.is_sequence_pullback
    { comp := fun i hi =>
        eqToHom (congrArg t.obj2 (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.obj2 (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem boundary_iteration_zero_length (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (A : ℕ → ResolutionAlgorithm.{u}) (S : ResolutionProblem.{u}) :
    (partialBoundaryResolution hinv T A S 0).toPrincipalization2.toBlowupSequence2.length = 0 := by
  have h0 : partialBoundaryResolution hinv T A S 0 = trivialMarkedData S.structureMap2 S.ideal S.mult S.boundary :=
    CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero hinv T (fun S' _ i => A i S') S
  have h1 : (partialBoundaryResolution hinv T A S 0).toBlowupSequenceData = BlowupSequenceData.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary => s.toBlowupSequenceData) h0)
      (trivialMarked_data_eq_empty S.structureMap2 S.ideal S.mult S.boundary)
  have hlen : (partialBoundaryResolution hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : BlowupSequenceData S.scheme => d.length) h1)
      (BlowupSequenceData.empty_length S.scheme)
  exact hlen

private theorem auxiliary_problem_dim_le2 (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u})
    (hV : S.Valid3) (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).dim ≤ S.dim := by
  have h : schemeDimNat (s.toPrincipalization2.obj2 s.length) ≤ S.dim :=
    hCoverCenter.sequenceGeometry S hV s.toPrincipalization2 s.length
      (s.le_principalization_length (le_refl s.length))
  show schemeDimNat (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).scheme ≤ S.dim
  rw [CoordinateCoverResolutionEquations.auxiliary_problem_scheme]
  exact h

private theorem pullback_boundary_length (S : ResolutionProblem.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (CoordinateCoverRecursion.pullbackProblem S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem pullback_boundary_eq_map (U : ResolutionProblem.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.pullbackAlong Y qq h).boundary = L.map (fun ideal5 => ideal5.comap h) := by
  subst hL
  rfl

private theorem standard_with_equal_boundary (U : ResolutionProblem.{u}) (hU : U.Valid3)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.withBoundary L).Valid3 := by
  subst hL
  exact hU

private theorem marked_length_zero_of_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : BlowupSequence2 X) (h : (BlowupSequenceData.ofBlowupSequence b).MarkedAdmissible p I m E) (hb : b.length = 0) :
    ((BlowupSequenceData.ofBlowupSequence b).toMarked p I m E h).length = 0 := hb

private theorem order_le_mult_of_bounded (T : ResolutionProblem.{u}) (h : T.OrderBoundedByMult) :
    ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem coordinate_condition_auxiliary_problem (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).structureMap2)
    (h : @IsAdaptedHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2) hft (CoordinateCoverRecursion.terminalCoefficientIdeal S s hft) (coefficientWeight2 S.mult) E) :
    @IsAdaptedHypersurface (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).base
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).instField
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).scheme
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).structureMap2 inst
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).ideal
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft extra keep).mult E := h

private theorem final_transform_coefficient_coord (hCoverCenter : CoverCenterHypotheses.{u})
    (S : ResolutionProblem.{u})
    (hV : S.Valid3) (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hypersurface : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult hypersurface)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2)) :
    @IsAdaptedHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2) hft (CoordinateCoverRecursion.terminalCoefficientIdeal S s hft) (coefficientWeight2 S.mult)
      (CoordinateCoverResolution.finalTransform s hypersurface) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locallyOfFiniteType
  have := BoundarySeparation.smooth_proj_comp hCoverCenter S hV s s.length (le_refl s.length)
  have := hft
  have h1 : IsAdaptedHypersurface S.base (s.proj s.length ≫ S.structureMap2) (s.ideal s.length)
      S.mult (CoordinateCoverResolution.transformAt s hypersurface s.length) :=
    adapted_hypersurface_transformAt hCoverCenter S hV hO hypersurface hH s s.length (le_refl s.length)
  rw [CoordinateCoverRecursion.terminal_coefficient_ideal_eq, CoordinateCoverResolution.finalTransform_eq_transformAt]
  exact BoundarySeparation.adapted_hypersurface_coeff_ideal hCoverCenter S.base
    (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => CoordinateCoverRecursion.terminal_order_at_le_mult hCoverCenter S hV hO s x)
    (CoordinateCoverResolution.transformAt s hypersurface s.length) h1

private theorem coefficient_coord_sequence_pullback (hSmoothPullback : CoordinateIdealSmoothPullback.{u})
    (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (t : MarkedBlowupSequenceData (CoordinateCoverRecursion.pullbackProblem S g).structureMap2 (CoordinateCoverRecursion.pullbackProblem S g).ideal
      (CoordinateCoverRecursion.pullbackProblem S g).mult (CoordinateCoverRecursion.pullbackProblem S g).boundary)
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (CoordinateCoverRecursion.pullbackProblem S g).structureMap2))
    (hypersurface : (s.obj s.length).IdealSheafData)
    (h : @IsAdaptedHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2) hFiniteType (CoordinateCoverRecursion.terminalCoefficientIdeal S s hFiniteType) (coefficientWeight2 S.mult) hypersurface)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).Valid3) :
    @IsAdaptedHypersurface (CoordinateCoverRecursion.pullbackProblem S g).base (CoordinateCoverRecursion.pullbackProblem S g).instField
      (t.obj t.length) (t.proj t.length ≫ (CoordinateCoverRecursion.pullbackProblem S g).structureMap2) hLocallyFiniteType
      (CoordinateCoverRecursion.terminalCoefficientIdeal (CoordinateCoverRecursion.pullbackProblem S g) t hLocallyFiniteType)
      (coefficientWeight2 (CoordinateCoverRecursion.pullbackProblem S g).mult) (hypersurface.comap D.finalMap) := by
  have := hV.charZero
  have := BoundarySeparation.smooth_proj_comp hCoverCenter S hV s s.length (le_refl s.length)
  have := hFiniteType
  have hSmooth31 : AlgebraicGeometry.Smooth (CoordinateCoverRecursion.terminalPullbackMap S g s t D) :=
    CoordinateCoverRecursion.smooth_terminal_pullback_map S g s t D
  have hFiniteType2 : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverRecursion.terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2)) := by
    rw [CoordinateCoverRecursion.terminal_map_comp_pullback_structure S g s t D]
    exact hLocallyFiniteType
  have key := hSmoothPullback S.base (s.obj s.length) (s.proj s.length ≫ S.structureMap2) (t.obj t.length)
    (CoordinateCoverRecursion.terminalPullbackMap S g s t D) (CoordinateCoverRecursion.terminalCoefficientIdeal S s hFiniteType) (coefficientWeight2 S.mult)
    (one_le_coefficient_weight S.mult) hypersurface h
  exact @adapted_hypersurface_congr S.base S.instField (t.obj t.length)
    (CoordinateCoverRecursion.terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2))
    (t.proj t.length ≫ (CoordinateCoverRecursion.pullbackProblem S g).structureMap2) hFiniteType2 hLocallyFiniteType
    ((CoordinateCoverRecursion.terminalCoefficientIdeal S s hFiniteType).comap (CoordinateCoverRecursion.terminalPullbackMap S g s t D))
    (CoordinateCoverRecursion.terminalCoefficientIdeal (CoordinateCoverRecursion.pullbackProblem S g) t hLocallyFiniteType)
    (hypersurface.comap (CoordinateCoverRecursion.terminalPullbackMap S g s t D)) (hypersurface.comap (CoordinateCoverRecursion.terminalPullbackMap S g s t D))
    (coefficientWeight2 S.mult)
    (CoordinateCoverRecursion.terminal_map_comp_pullback_structure S g s t D)
    (CoordinateCoverRecursion.terminal_coefficient_ideal_comap S g s t D hFiniteType hLocallyFiniteType extra keep hVc) rfl key

private theorem auxiliary_standard_smooth_pullback (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (CoordinateCoverRecursion.pullbackProblem S g).Valid3)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (t : MarkedBlowupSequenceData (CoordinateCoverRecursion.pullbackProblem S g).structureMap2 (CoordinateCoverRecursion.pullbackProblem S g).ideal
      (CoordinateCoverRecursion.pullbackProblem S g).mult (CoordinateCoverRecursion.pullbackProblem S g).boundary)
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hStagesNoeth : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hStep67 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (CoordinateCoverRecursion.pullbackProblem S g).structureMap2))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).Valid3) :
    (CoordinateCoverResolutionEquations.auxiliaryProblem (CoordinateCoverRecursion.pullbackProblem S g) t hLocallyFiniteType
      (CoordinateCoverRecursion.pullbackTerminalBoundary S g s t D extra) keep).Valid3 := by
  have hSmooth31 : AlgebraicGeometry.Smooth (CoordinateCoverRecursion.terminalPullbackMap S g s t D) :=
    CoordinateCoverRecursion.smooth_terminal_pullback_map S g s t D
  have hStageSpec2 : ((CoordinateCoverRecursion.pullbackProblem S g).stageProblem t.toPrincipalization2 t.length).Valid3 :=
    ResolutionProblem.Valid3.stageProblem_valid divisor_support_avoids_components hV' t.toPrincipalization2 t.length
      (t.le_principalization_length (le_refl t.length))
  have hValidBase := hStageSpec2.valid6
  rw [ResolutionProblem.stageProblem_structureMap, MarkedBlowupSequence.stageStructureMap_eq,
    MarkedBlowupSequenceData.toPrincipalization_proj] at hValidBase
  have hCompQuasiCompact2 : AlgebraicGeometry.QuasiCompact
      (CoordinateCoverRecursion.terminalPullbackMap S g s t D ≫ (s.proj s.length ≫ S.structureMap2)) := by
    rw [CoordinateCoverRecursion.terminal_map_comp_pullback_structure S g s t D]
    exact hValidBase
  have hpb := @AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.pullbackCompat hSmoothEtale
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep) hVc (t.obj t.length)
    (CoordinateCoverRecursion.terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
    (CoordinateCoverRecursion.terminalPullbackMap S g s t D) hSmooth31 hCompQuasiCompact2 rfl
  have hPullbackAux : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).pullbackAlong (t.obj t.length)
      (CoordinateCoverRecursion.terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
      (CoordinateCoverRecursion.terminalPullbackMap S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun ideal5 => ideal5.comap (CoordinateCoverRecursion.terminalPullbackMap S g s t D)) :=
    pullback_boundary_eq_map (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep)
      (CoordinateCoverRecursion.terminalPullbackMap S g s t D ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2)
      (CoordinateCoverRecursion.terminalPullbackMap S g s t D) _
      (CoordinateCoverResolutionEquations.auxiliary_problem_boundary S s hFiniteType extra keep)
  have hBoundaryMap : (extra ++ (s.boundary s.length).drop keep).map
        (fun ideal5 => ideal5.comap (CoordinateCoverRecursion.terminalPullbackMap S g s t D))
      = CoordinateCoverRecursion.pullbackTerminalBoundary S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, CoordinateCoverRecursion.terminal_boundary_eq_comap S g s t D hStagesNoeth hStep67]
  rw [← CoordinateCoverRecursion.auxiliary_problem_pullback_boundary S g s t D hFiniteType hLocallyFiniteType extra keep hVc]
  exact standard_with_equal_boundary _ hpb _ (hPullbackAux.trans hBoundaryMap)

private theorem append_resolution_iso_of_coord_choice (hCoverCenter : CoverCenterHypotheses.{u})
    (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u}) (hContainment3 : CoefficientPenultimateContainment.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim) (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hDimMono2 : S.dim ≤ T.dim)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (keep : ℕ) (firstTag E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).Valid3)
    (hV2 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [E2] keep).Valid3)
    (hR1 : @IsAdaptedHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2) hft (CoordinateCoverRecursion.terminalCoefficientIdeal S s hft) (coefficientWeight2 S.mult) firstTag)
    (hAdapted21 : @IsAdaptedHypersurface S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.structureMap2) hft (CoordinateCoverRecursion.terminalCoefficientIdeal S s hft) (coefficientWeight2 S.mult) E2)
    (hsep : ∀ ideal5 ∈ (s.boundary s.length).take keep,
      orderLocus (s.ideal s.length) S.mult ∩ (ideal5.support : Set ↥(s.obj s.length)) = ∅) :
    (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S s [firstTag] keep
        0).toPrincipalization2.toBlowupSequence2.IsSequenceIso
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S s [E2] keep
        0).toPrincipalization2.toBlowupSequence2 := by
  classical
  have hDimLe : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).dim ≤ T.dim :=
    le_trans (auxiliary_problem_dim_le2 hCoverCenter S hV s hft [firstTag] keep) hDimMono2
  have hDimLeE : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (auxiliary_problem_dim_le2 hCoverCenter S hV s hft [E2] keep) hDimMono2
  have hj1 : 0 < ([firstTag] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨seqData2, hc1, -⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [firstTag] keep hft hDimLe
    (hmono _ _ hDimLe hBase73) hV1 hj1 hsep
  obtain ⟨seqData, hCompat, -⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft hDimLeE
    (hmono _ _ hDimLeE hBase73) hV2 hj2 hsep
  rw [hc1, hCompat]
  by_cases hNonzero : (orderLocus (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := BoundarySeparation.smooth_proj_comp hCoverCenter S hV s s.length (le_refl s.length)
    have := hft
    have hmax : HasMaximalOrder (s.ideal s.length) S.mult :=
      CoordinateCoverRecursion.terminal_has_maximal_order hCoverCenter S hV hO s hNonzero
    have hAuxBoundary : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).boundary
        = firstTag :: (s.boundary s.length).drop keep :=
      CoordinateCoverResolutionEquations.auxiliary_problem_boundary S s hft [firstTag] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).structureMap2],
        IsAdaptedHypersurface (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).base
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).structureMap2
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).ideal
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).mult firstTag := by
      intro inst
      exact coordinate_condition_auxiliary_problem S s hft [firstTag] keep firstTag inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).structureMap2],
        IsAdaptedHypersurface (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).base
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).structureMap2
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).ideal
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).mult E2 := by
      intro inst
      exact coordinate_condition_auxiliary_problem S s hft [firstTag] keep E2 inst hAdapted21
    have hFinTypeAll : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).structureMap2],
        PenultimateProductContainment (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).base
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).structureMap2
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).ideal
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep).mult := by
      intro inst
      rw [CoordinateCoverResolutionEquations.auxiliary_problem_mult, CoordinateCoverRecursion.auxiliary_problem_ideal, CoordinateCoverRecursion.terminal_coefficient_ideal_eq]
      exact hContainment3 S.base (s.obj s.length) (s.proj s.length ≫ S.structureMap2) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have hLevelAux := HypersurfaceIndependence.resolution_iso_of_adapted_hypersurfaces hSmoothEtale P hmono (A 0) B (hspec 0)
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep) hV1 (hmono _ _ hDimLe hBase73)
      (order_le_mult_of_bounded _
        (CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hV.one_le_mult hO s hft [firstTag] keep hV1))
      (fun _ => CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hV.one_le_mult hO s hft [firstTag] keep hV1)
      hFinTypeAll ((s.boundary s.length).drop keep) firstTag E2 hAuxBoundary hV2 hA1 hA2
    refine MarkedBlowupSequenceData.append_isSequenceIso s _ _ hinv ?_
    exact BlowupSequence2.IsSequenceIso.trans
      (BlowupSequenceData.to_of_blowup_sequence_iso
        (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep)).toBlowupSequence2)
      (BlowupSequence2.IsSequenceIso.trans hLevelAux
        (BlowupSequence2.IsSequenceIso.symm
          (BlowupSequenceData.to_of_blowup_sequence_iso
            (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [E2] keep)).toBlowupSequence2)))
  · have hempty : orderLocus (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hNonzero
    have hLenZero : (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep)).length = 0 :=
      CoordinateCoverRecursion.auxiliary_length_zero_of_empty_locus hCoverCenter P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [firstTag] keep (hmono _ _ hDimLe hBase73) hV1 hj1 hempty
    have hLenZeroE : (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [E2] keep)).length = 0 :=
      CoordinateCoverRecursion.auxiliary_length_zero_of_empty_locus hCoverCenter P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ hDimLeE hBase73) hV2 hj2 hempty
    have e1 := MarkedBlowupSequenceData.append_empty_is_sequence_iso s _ hinv
      (marked_length_zero_of_length_zero (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [firstTag] keep)).toBlowupSequence2
        seqData2 hLenZero)
    have e2 := MarkedBlowupSequenceData.append_empty_is_sequence_iso s _ hinv
      (marked_length_zero_of_length_zero (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [E2] keep)).toBlowupSequence2
        seqData hLenZeroE)
    exact BlowupSequence2.IsSequenceIso.trans e1 (BlowupSequence2.IsSequenceIso.symm e2)

theorem coordinate_resolution_smooth_pullback (hCoverCenter : CoverCenterHypotheses.{u}) (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (hContainment3 : CoefficientPenultimateContainment.{u}) (hSmoothPullback : CoordinateIdealSmoothPullback.{u})
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (hBase73 : P T.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞)) (hDimMono2 : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (CoordinateCoverRecursion.pullbackProblem S q).Valid3) (hDimLe17 : (CoordinateCoverRecursion.pullbackProblem S q).dim ≤ T.dim)
    (H' : (CoordinateCoverRecursion.pullbackProblem S q).scheme.IdealSheafData)
    (hBaseChange20 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (CoordinateCoverRecursion.pullbackProblem S q).structureMap2],
      IsAdaptedHypersurface (CoordinateCoverRecursion.pullbackProblem S q).base (CoordinateCoverRecursion.pullbackProblem S q).structureMap2
        (CoordinateCoverRecursion.pullbackProblem S q).ideal (CoordinateCoverRecursion.pullbackProblem S q).mult H')
    (hPullbackHyp : IsSimpleNormalCrossings (CoordinateCoverRecursion.pullbackProblem S q).structureMap2 [H']) :
    IsSequencePullback q
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') (CoordinateCoverRecursion.pullbackProblem S q)
        H').toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2 := by
  classical
  have hPullAux := order_bound_smooth_pullback S q hV hO
  have hBoundaryLen : (CoordinateCoverRecursion.pullbackProblem S q).boundary.length = S.boundary.length :=
    pullback_boundary_length S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      IsSequencePullback q
        (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) n).toPrincipalization2.toBlowupSequence2
        (partialBoundaryResolution hinv T A S n).toPrincipalization2.toBlowupSequence2 := by
    intro n
    induction n with
    | zero =>
        intro _
        exact sequence_pullback_of_lengths_zero q _ _
          (boundary_iteration_zero_length hinv T A (CoordinateCoverRecursion.pullbackProblem S q))
          (boundary_iteration_zero_length hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).pullbackDataOfLevels
        have hFiniteType := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter S hV
          (partialBoundaryResolution hinv T A S m) (partialBoundaryResolution hinv T A S m).length le_rfl
        have hLocallyFiniteType := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter
          (CoordinateCoverRecursion.pullbackProblem S q) hV' (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m)
          (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m).length le_rfl
        have hdim : (CoordinateCoverResolutionEquations.auxiliaryProblem S (partialBoundaryResolution hinv T A S m) hFiniteType
            ([] : List ((partialBoundaryResolution hinv T A S m).obj
              (partialBoundaryResolution hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (auxiliary_problem_dim_le2 hCoverCenter S hV (partialBoundaryResolution hinv T A S m) hFiniteType [] 0) hDimMono2
        have hPullbackStage : (CoordinateCoverResolutionEquations.auxiliaryProblem (CoordinateCoverRecursion.pullbackProblem S q)
            (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m) hLocallyFiniteType
            ([] : List ((partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m).obj
              (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (auxiliary_problem_dim_le2 hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
            (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m) hLocallyFiniteType [] 0) hDimLe17
        have hres := CoordinateCoverRecursion.append_recursive_pullback_data S q (partialBoundaryResolution hinv T A S m)
          (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m) D hCoverCenter hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 hFiniteType hLocallyFiniteType hV hV.one_le_mult hO
          (marked_stages_locally_noetherian hCoverCenter S hV (partialBoundaryResolution hinv T A S m)) hV' hPullAux
          (marked_stages_locally_noetherian hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
            (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m))
          hdim (hmono _ _ hdim hBase73)
          (auxiliary_problem_standard_nil_zero hCoverCenter S hV (partialBoundaryResolution hinv T A S m) hFiniteType)
          (boundary_index_lt_final_length S (partialBoundaryResolution hinv T A S m) m hm')
          (order_locus_disjoint_take_zero S (partialBoundaryResolution hinv T A S m))
          hPullbackStage (hmono _ _ hPullbackStage hBase73)
          (auxiliary_problem_standard_nil_zero hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
            (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m) hLocallyFiniteType)
          (boundary_index_lt_final_length (CoordinateCoverRecursion.pullbackProblem S q)
            (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m) m (by rw [hBoundaryLen]; exact hm'))
          (order_locus_disjoint_take_zero (CoordinateCoverRecursion.pullbackProblem S q)
            (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m))
        have e1 : partialBoundaryResolution hinv T A S (m + 1)
            = CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S
              (partialBoundaryResolution hinv T A S m) [] 0 m :=
          CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T (fun S' _ i => A i S') S m
        have e2 : partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) (m + 1)
            = CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') (CoordinateCoverRecursion.pullbackProblem S q)
              (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) m) [] 0 m :=
          CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ hinv T (fun S' _ i => A i S') (CoordinateCoverRecursion.pullbackProblem S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.is_sequence_pullback
  have hSequenceFiniteType := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter S hV
    (partialBoundaryResolution hinv T A S S.boundary.length)
    (partialBoundaryResolution hinv T A S S.boundary.length).length le_rfl
  have hPullRes := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length)
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length).length le_rfl
  have hTS := separationInvariant_iterate hCoverCenter hinv P hmono A B hspec T hBase73 S hV hO
    hDimMono2 H hHCompat S.boundary.length le_rfl
  have hInductionSpec := separationInvariant_iterate hCoverCenter hinv P hmono A B hspec T hBase73
    (CoordinateCoverRecursion.pullbackProblem S q) hV' hPullAux hDimLe17 H' hPullbackHyp (CoordinateCoverRecursion.pullbackProblem S q).boundary.length le_rfl
  rw [hBoundaryLen] at hInductionSpec
  have hSequenceSpec2 := snc_transform_with_new_boundary hCoverCenter S hV hO H
    (@hH hV.locallyOfFiniteType) (partialBoundaryResolution hinv T A S S.boundary.length) hTS.2.2
    (partialBoundaryResolution hinv T A S S.boundary.length).length le_rfl
  rw [← CoordinateCoverResolution.finalTransform_eq_transformAt] at hSequenceSpec2
  have hStageValid := BoundarySeparation.auxiliary_problem_standard hCoverCenter S hV
    (partialBoundaryResolution hinv T A S S.boundary.length) hSequenceFiniteType
    [CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H]
    S.boundary.length hSequenceSpec2
  have hPullbackSequenceSpec := snc_transform_with_new_boundary hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV' hPullAux H'
    (@hBaseChange20 hV'.locallyOfFiniteType)
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) hInductionSpec.2.2
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length).length le_rfl
  rw [← CoordinateCoverResolution.finalTransform_eq_transformAt, hBoundaryLen] at hPullbackSequenceSpec
  have hPullbackStageValid := BoundarySeparation.auxiliary_problem_standard hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) hPullRes
    [CoordinateCoverResolution.finalTransform
      (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) H']
    S.boundary.length hPullbackSequenceSpec
  rw [CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq, CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq, hBoundaryLen]
  have D := (key S.boundary.length le_rfl).pullbackDataOfLevels
  have hStageBound3 : (CoordinateCoverResolutionEquations.auxiliaryProblem S (partialBoundaryResolution hinv T A S S.boundary.length) hSequenceFiniteType
      [CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (auxiliary_problem_dim_le2 hCoverCenter S hV (partialBoundaryResolution hinv T A S S.boundary.length) hSequenceFiniteType
      [CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H]
      S.boundary.length) hDimMono2
  have hSequencePullback := auxiliary_standard_smooth_pullback hSmoothEtale S q hV'
    (partialBoundaryResolution hinv T A S S.boundary.length)
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) D
    (marked_stages_locally_noetherian hCoverCenter S hV (partialBoundaryResolution hinv T A S S.boundary.length))
    (marked_stages_locally_noetherian hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
      (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length))
    hSequenceFiniteType hPullRes
    [CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H]
    S.boundary.length hStageValid
  have hPullbackStageBound : (CoordinateCoverResolutionEquations.auxiliaryProblem (CoordinateCoverRecursion.pullbackProblem S q)
      (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) hPullRes
      (CoordinateCoverRecursion.pullbackTerminalBoundary S q (partialBoundaryResolution hinv T A S S.boundary.length)
        (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) D
        [CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (auxiliary_problem_dim_le2 hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
      (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) hPullRes _
      S.boundary.length) hDimLe17
  have hRecPull := CoordinateCoverRecursion.append_recursive_pullback_data S q
      (partialBoundaryResolution hinv T A S S.boundary.length)
      (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) D hCoverCenter hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H]
      S.boundary.length
      hSequenceFiniteType hPullRes hV hV.one_le_mult hO
      (marked_stages_locally_noetherian hCoverCenter S hV (partialBoundaryResolution hinv T A S S.boundary.length)) hV' hPullAux
      (marked_stages_locally_noetherian hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV'
        (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length))
      hStageBound3 (hmono _ _ hStageBound3 hBase73) hStageValid (by simp)
      (order_locus_disjoint_boundary_prefix S (partialBoundaryResolution hinv T A S S.boundary.length) S.boundary.length hTS.1)
      hPullbackStageBound (hmono _ _ hPullbackStageBound hBase73) hSequencePullback (by simp)
      (order_locus_disjoint_boundary_prefix (CoordinateCoverRecursion.pullbackProblem S q)
        (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) S.boundary.length
        hInductionSpec.1)
  have hSequenceConclusion := final_transform_coefficient_coord hCoverCenter S hV hO H hH
    (partialBoundaryResolution hinv T A S S.boundary.length) hSequenceFiniteType
  have hPullbackConclusion := final_transform_coefficient_coord hCoverCenter (CoordinateCoverRecursion.pullbackProblem S q) hV' hPullAux H' hBaseChange20
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) hPullRes
  have hPullbackCompat := coefficient_coord_sequence_pullback hSmoothPullback hCoverCenter S hV q
    (partialBoundaryResolution hinv T A S S.boundary.length)
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) D hSequenceFiniteType hPullRes
    (CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H) hSequenceConclusion
    [CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H]
    S.boundary.length hStageValid
  have he := append_resolution_iso_of_coord_choice hCoverCenter hSmoothEtale hContainment3 hinv P hmono A B hspec T hBase73
    (CoordinateCoverRecursion.pullbackProblem S q) hV' hPullAux hDimLe17
    (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) hPullRes S.boundary.length
    ((CoordinateCoverResolution.finalTransform (partialBoundaryResolution hinv T A S S.boundary.length) H).comap D.finalMap)
    (CoordinateCoverResolution.finalTransform
      (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) H')
    hSequencePullback hPullbackStageValid hPullbackCompat hPullbackConclusion
    (order_locus_disjoint_boundary_prefix (CoordinateCoverRecursion.pullbackProblem S q)
      (partialBoundaryResolution hinv T A (CoordinateCoverRecursion.pullbackProblem S q) S.boundary.length) S.boundary.length hInductionSpec.1)
  exact hRecPull.elim fun D' => IsSequencePullback.of_source_iso D'.is_sequence_pullback he

end CoordinateResolutionPullback

end SchemeGeometry

end
