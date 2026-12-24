/- Reading edition
Shows reindexing and rank presentation properties are monotone in the bound, and assembles
many supporting hypotheses into graded auxiliary data and a bounded eigenbasis statement
at an iterated bound.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.A.AuxiliaryRectangleAndGradedStatements

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.extendLie
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open matrixSubring2 (EquivariantBasisChanges)
open Subring (inclusion)
theorem reindexing_mono {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} {R R'} (h : PureShimuraBounds2.C.SubmoduleReindexing R ρ a) (l : R ≤ R') : PureShimuraBounds2.C.SubmoduleReindexing R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem rankPresentation_mono {D : Datum2} {C : D.ThetaFamilyData} {s K N R R'} {a : GlobalChartModel C s K N} (h : PureShimuraBounds2.C.RankPresentation R a) (l : R ≤ R') : PureShimuraBounds2.C.RankPresentation R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PureShimuraBounds2.K.P.predicate_bound_mono p.2.2 l⟩, ⟨PureShimuraBounds2.AlgebraicHeight.alg_bound_mono q.1 l, q.2⟩, reindexing_mono u l, fun i => reindexing_mono (v i) l,
    fun b => ⟨(w b).1, fun i => reindexing_mono ((w b).2.1 i) l, fun i => reindexing_mono ((w b).2.2 i) l⟩⟩
theorem gradedAux_of_inputs {ℱ : ℕ → ℕ} {S : Scheme2} (hGrowth33 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (c1 : PointMorphisms) (c2 : hTwoLeC) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer) (slotLabels : DiagonalAbsoluteValueEstimates) (widthFactor : ValuativeCertificate) (hPowerLower2 : growthStatement) (hLowerBound6 : ConjugateSubvarietyExistence) (hC8Le : ConjugateSubvarietyRigidity)
    (inertia_of_inputs : InertiaFiniteness) (inj : ModPFrobenius.GoodPointStatement) (shiftedCoordEval : PureShimuraBounds2.C.boundedChartFamilyExistence) (thetaPowerProducts : PureShimuraBounds2.M.firstStageValue (fun R => ℱ (ℱ R)) S) : PureShimuraBounds2.M.BoundedGlobalChartCoverWithReduction (PureShimuraBounds2.hxPolar ℱ) S := fun D 𝔱 T o m x R hRadius10 z₀ xs ε li => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, sz, h1, h2, A, g, hConstruction, h⟩ := thetaPowerProducts D 𝔱 T o m x R hRadius10 z₀ xs ε li
  obtain ⟨𝒢, ok, G, pr⟩ := shiftedCoordEval _ _ _ _ W _ H _ A _ sz.2.2.2 g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨PureShimuraBounds2.M.small_mono3 sz.1 (hGrowth33.hMax2 2), sz.2.1.trans (hGrowth33.hMax2 2), sz.2.2.1.trans (PureShimuraBounds2.M.boundedField_mono (hGrowth33.hMax2 2)),
    fun a k => rankPresentation_mono (pr a k) (hGrowth33.hMax2 2)⟩, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ hDelta2 => ⟨W.chartAlgebraFamily v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ hDelta2
  obtain ⟨a1, a2, a3, hMulLeftLe, ack_iterate_bound, hGrowth10, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨hScaledSizeBound, hTagCapacity, hFirstIndexCard, hConstructionCost⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, hRoutingBound, hRoutingCost⟩ := finiteness_branch_of_auxiliary_results _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, hOverflowBound⟩ := slotLabels _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := inertia_of_inputs _ _ _ _ W _ H _ A p v h T o m _ _ _ _ hConstruction ε.symm.surjective hDelta2.exists_iterated_contraction.dense.1 fun y I τ c i =>
    ((inj T m _ p hDelta2.bigraded_power_criterion.hRelation3 y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { commutant_bound_of_pow_sub := f1, exp := f2, all := a1, dom := a2, level2 := a3, codeBit_zero_of_fixes_uniformizer := hMulLeftLe, inner_frame_apply_eq_matrix_sum := ack_iterate_bound, sg := hGrowth10, compat9 := a7, loc := hScaledSizeBound, hGlb := hTagCapacity, hFrob3 := hFirstIndexCard, eta := hConstructionCost
          cover := d1, fin := d2, exists_lift_over := d3, up := hRoutingBound, meet := hRoutingCost, exists_finite_valuation_conditions := e1, exists_avoiding_lift_maximal := e2, arithmetic_action_preserves_curve := hOverflowBound
          fn := widthFactor _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := hPowerLower2 _ _ _ _ W _ H _ A p v h 𝒢 ok
          contraction2 := hLowerBound6 _ _ _ _ W _ H _ A p v h _ _ _ _ hDelta2.exists_iterated_contraction.level2, existsLift := hC8Le _ _ _ _ W _ H _ A p v h T o m _ hConstruction }
end PureShimura2.extendLie
namespace PureShimura2.normalizationMatrix
open Matrix PureShimura2.MatrixGroup PureShimura2.normProduct PureShimura2.Lattice3
theorem boundedEigenbasis_of_inputs {ℱ : ℕ → ℕ} {S : Scheme2} (hGrowth33 : PureShimuraBounds2.MonotoneWithAckermannLowerBound ℱ) (progression2 : BoundedWeightEigenbasis) (hRational2 : PureShimuraBounds2.M.ExistsThetaCoordModel ℱ S) (exists_model_with_given_periods : PureShimuraBounds2.M.ModelChartReductionBridge ℱ S) (sp : PureShimuraBounds2.M.ExistsSplitFrobModelLift ℱ S) (huSpec3 : PureShimuraBounds2.M.ModThreeReduction ℱ S) (weightedColumnBlocks : PureShimuraBounds2.M.BoundedGlobalChartCoverWithReduction ℱ S) (phi : PureShimuraBounds2.M.ExistsFrobFrameOperator ℱ S) :
    PureShimuraBounds2.M.DefiningMatrixHeightBound (PureShimuraBounds2.hxPolar ℱ) S fun b 𝒢 => ∀ g ∈ 𝒢, PureShimuraBounds2.C.RankPresentation b g := fun D c 𝔱 m₀ R hRadius10 h₀ _ => by
  have := hGrowth33.selectCoordinateBlock hRadius10.1.1
  obtain ⟨T, o, m, z₀, wt, ε, a, ha⟩ := hRational2 D 3 R hRadius10.1 PureShimuraBounds2.M.logT_three2
  obtain ⟨x, rfl, xs⟩ := (exists_model_with_given_periods D _ 3 T o m _ z₀).1 c (progression2 D c 𝔱 hRadius10.2.1).1 (PureShimuraBounds2.M.coords_bounded_mono hRadius10.2.2.1)
  obtain ⟨r, _, r1, r2, h1⟩ := sp D 𝔱 T o m x _ hRadius10.up z₀.up xs m₀ h₀ (by omega)
  have h3 := huSpec3 D _ 𝔱 3 T o m _ hRadius10.up z₀ rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨s1, _, hIterateCondition, hSizeBound⟩, hMulLeftLe, ack_iterate_bound, hGrowth10, a7, h2⟩ := weightedColumnBlocks D 𝔱 T o m x (ℱ (ℱ (ℱ (ℱ R)))) hRadius10.up z₀.up xs.up ε ⟨wt, a, ha⟩
  have h4 := phi D 𝔱 T o m x _ hRadius10.up z₀.up xs.up ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh s1
  have := hGrowth33.mul R (a := 3) (c := m₀)
  replace ack_iterate_bound := (Nat.dvd_factorial (by have := r1.pos; positivity) (hGrowth33.mul (ℱ (ℱ (ℱ R))) (a := 3 * m₀) (c := r))).trans ack_iterate_bound
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh, PureShimuraBounds2.M.small_mono3 s1, r1, r2, hMulLeftLe, ack_iterate_bound, by omega, hIterateCondition.trans PureShimuraBounds2.M.boundedField_mono, fun g k => extendLie.rankPresentation_mono (hSizeBound g k) (by omega), a7,
    fun p hp _ v => ?_⟩
  have n : (True ∧ (ℱ (ℱ R)) < p) ∧ ¬ p ∣ N₀ ∧ (ℱ (ℱ (ℱ (ℱ (ℱ (ℱ R)))))) < p := ⟨⟨trivial, by omega⟩, Nat.not_dvd_of_pos_of_lt hMulLeftLe (by omega), by omega⟩
  replace h1 := PureShimuraBounds2.M.valData_apply h1 hp.out v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, hDeltaCondition⟩ := h1.2 fun a ha => k a (hGrowth10 (PureShimuraBounds2.M.boundedField_mono (by omega) ha))
  refine ⟨_, s2, fun hDelta => ?_⟩
  obtain ⟨j, A, e⟩ := s2.bounded_equiv_of_indep_specialization.2.2.1
  have g : GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, hDelta, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans ack_iterate_bound)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans ack_iterate_bound)).symm⟩, s2, hDeltaCondition,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (hGrowth10 (PureShimuraBounds2.M.boundedField_mono (by omega) ha))) δ ⟨s2.bounded_equiv_of_indep_specialization.1, s2.bounded_equiv_of_indep_specialization.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.bounded_equiv_of_indep_specialization.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, full_axioms_of_family_and_bounds F G⟩
end PureShimura2.normalizationMatrix
