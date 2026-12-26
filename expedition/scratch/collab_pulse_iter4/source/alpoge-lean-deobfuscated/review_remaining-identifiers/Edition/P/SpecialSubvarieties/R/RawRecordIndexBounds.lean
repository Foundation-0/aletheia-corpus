/- Reading edition
Proves the raw record index statement, bounds it by an Ackermann value of the size
parameter under bounded inputs, and assembles many inputs into the main statement for
every growth function.
-/

import P.SpecialSubvarieties.R.RecordCountingImplicationSchemes
import P.SpecialSubvarieties.P.PfaffianChartCovers
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.A.AdmissibleThetaSetupAssembly
import P.SpecialSubvarieties.A.AnalyticCurvesFromCountingBounds
import P.MixedShimura.H.HomogeneousIdealAndTranslateLemmas

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.C
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial Filter Topology PureShimuraBounds2 PureShimuraBounds2.HeightSizeComparisons
open Siegel2 (CoordinateFamily)
open Siegel2.AnalyticUniformization (sym upperTriangularCoords archimedeanSum sym_unsym_of_transpose_eq analyticAt_sym_apply sym_injective sym_transpose2)
open GrowthBounds.GraphParametrization (complexDegreeBound_mono_degree complexDegreeBound_mono_list complexDegreeBound_mul smooth_and_partial_bound)
open ZilberPink3.C.SmallPointGapAndCounting (count2 analyticAt_coord analyticAt_upper_left_block tau_coords_mem_iff)
open PureShimura2.N.HeightCounting (exists_scale_ball holomorphic)
variable {g r M n Z b : ℕ} {B : MixedDatum g} {κ : Type} {θ : Vec2 B.D.n ℝ → κ → ℂ} {𝔉 : Vec2 B.D.n ℝ → Prop}

theorem raw_record_index_holds : approxClosure fun 𝔉 c => ZeroSetCurveProperty r M B θ 𝔉 n c where
  un ι _ 𝔉 c k h hk e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := by
    obtain ⟨i, T', u, w, x⟩ := MixedShimura2.N.exists_subset_card_gt_of_cover (fun _ : ι => (c : ℝ)) (fun i p => 𝔉 i p.2) (fun p m => (hT p m).2.1)
      ((mul_le_mul_of_nonneg_right (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact_mod_cast Nat.mul_le_mul_right c hk)
        (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)
    obtain ⟨p, m, p', m', k⟩ := h i e ι' L β Y T' v f Q e0 e1 c1 y hf hQ (fun p m => ⟨(hT p (u m)).1, w p m, (hT p (u m)).2.2⟩) x
    exact ⟨p, u m, p', u m', k⟩
  up _ _ _ _ h u l e ι' L β _ Y T v f Q e0 e1 c1 y hf hQ hT hc := h e ι' L β Y T v f Q e0 e1 c1 y hf hQ
    (fun p m => ⟨(hT p m).1, u _ (hT p m).2.1, (hT p m).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (Real.rpow_nonneg (zero_le_one.trans y) _)).trans_lt hc)

theorem raw_record_index_bound [Fintype κ] (netParams : EffectiveModularRelations.existsCountingInput) (coe : ZilberPink3.C.PeriodDomainCompatibility) (theta_series_analytic_derivative : ZilberPink3.C.ThetaSeriesAnalyticDerivative) (hStep53 : Siegel2.AnalyticUniformization.hJCube) (uniform_coordinate_definability : PfaffianTupleParametrization) (hRelation3 : GrowthBounds.Good (g + 1) M b)
    (h1 : b ≤ Z) (h2 : g + r ≤ Z) (h3 : n ≤ Z) (hSpecialLinear3 : ScaleAtLeast65536 Z) (ce : HasBoundedAnalyticChart B.D θ Z 𝔉) : ZeroSetCurveProperty r M B θ 𝔉 n (A 22 Z) := by
  classical
  intro e ι hIotaSpec β _ Y S v f Q he en hIndexSpec hY hf hQ hS hc
  have hTowerData := GrowthBounds.RegularZeroBounds.complex_degree_closure_rules
  obtain ⟨a, hAPos, w, u, hTwoLe, hDistLe, hWeightSpec⟩ := ce
  obtain ⟨I, _, _, L₀, τ, z, s, c1, c2, hFinitenessBranch, slotLabels, widthFactor, hPowerLower, hLowerBound, hC8Le⟩ := uniform_coordinate_definability g r a M b (A 1 Z) hRelation3 (Setup6.standardProductBasis h1) (Setup6.ad (j := 0) hSpecialLinear3 h2 hAPos)
  rw [Setup6.A_comp_eq_add] at c1 c2 hFinitenessBranch hLowerBound hC8Le
  obtain ⟨L, l1, hLatticeSpec, hLatticeBound, hLatticeMem, hLatticeFinal⟩ := hWeightSpec I L₀ z _ _ (Setup6.standardProductBasis le_rfl) hFinitenessBranch c2
  rw [Setup6.A_comp_eq_add] at hLatticeSpec hLatticeBound hLatticeMem hLatticeFinal
  have exists_injective_family_of_distinct_fibers : A (9 + 1) Z ≤ A 16 Z := Setup6.ack_iterate_mono_index (by decide)
  have b1 : 16 ≤ A 16 Z := Setup6.constantLift hSpecialLinear3 (by decide)
  have b2 : 2 * (n * (A 16 Z + A 16 Z)) ≤ A 19 Z := Setup6.segmentProfile hSpecialLinear3 (Setup6.constantLift hSpecialLinear3 (by decide)) (Setup6.segmentProfile hSpecialLinear3 (Setup6.standardProductBasis h3) (Setup6.ad hSpecialLinear3 le_rfl le_rfl))
  have hAckShiftLe : n + A 16 Z ≤ A 19 Z := Setup6.ad hSpecialLinear3 (Setup6.standardProductBasis h3) (Setup6.ack_iterate_mono_index (by decide))
  have hAckCardLe : PfaffianCounting.slotDegree (Fintype.card ι + (20 + 7) + 11) (A 19 Z) ≤ A 22 Z := by
    rw [← GrowthBounds.slotDegree_eq_head_add, Setup6.A_succ_eq (j := 21)]
    exact (ShimuraComponentBounds.slotDegree_le_ack2 _ _).trans (ack_le_ack (by decide) (Setup6.ad hSpecialLinear3 (Setup6.ack_iterate_mono_index (by decide))
      (le_trans (by omega) (Setup6.ad hSpecialLinear3 (Setup6.standardProductBasis h3) (Setup6.constantLift hSpecialLinear3 (show 38 ≤ _ by decide))))))
  obtain ⟨K, hK⟩ := GrowthBounds.RegularZeroBounds.scheme_class_from_zero_bound I L _ _ b1 (by decide) hLatticeSpec hLatticeBound
  obtain ⟨F, f1, f2⟩ := GrowthBounds.C.exists_finset_same_zero_locus (Set.range f)
  obtain ⟨F', hFieldSpec, hFieldBound⟩ := GrowthBounds.C.exists_finset_same_zero_locus (Set.range Q)
  have hSymFixed : ∀ t, sym (upperTriangularCoords (τ t)) = τ t := fun t => sym_unsym_of_transpose_eq (widthFactor t).1.1
  choose k hLower8 hPowEq19 using fun n' : F => show ∃ k ≤ n, n'.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n'.2
    exact hj ▸ (hf j).1
  have hEvalZeroIff : ∀ x ∈ BoundedWittIndex a, ∀ T (P : F), eval (stateAt (MixedShimura2.co M) θ ((T, w x) : B.P r)) P.1 = 0 ↔
      eval (fun i => MixedShimura2.co M T i.1 * u x i.2) P.1 = 0 := fun x m T P => by
    obtain ⟨c, c0, q⟩ := (hDistLe x m).2.2.2.1
    rw [show stateAt (MixedShimura2.co M) θ ((T, w x) : B.P r) = fun i => c * (MixedShimura2.co M T i.1 * u x i.2) from funext fun i => by
      rw [stateAt, q]; exact mul_left_comm _ _ _, GrowthBounds.C.toFiltration_smul2 (hPowEq19 P), mul_eq_zero_iff_left (pow_ne_zero _ c0)]
  choose! tt ht using fun p hp => show ∃ t, ((τ t, w (z t)) : B.P r) = p from
    let ⟨x, m, q⟩ := hTwoLe _ (hS p hp).2.1
    let ⟨t, t1, t2⟩ := hPowerLower _ (hS p hp).1 x m
    ⟨t, Prod.ext t1 ((congrArg w t2).trans q)⟩
  have a1 : ∀ ξ, AnalyticAt ℂ (fun ξ : archimedeanSum (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inl) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a2 : ∀ ξ, AnalyticAt ℂ (fun ξ : archimedeanSum (g + r) ⊕ Fin a → ℂ => ξ ∘ Sum.inr) ξ := fun ξ =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1 analyticAt_id _
  have a3 : ∀ ξ : archimedeanSum (g + r) ⊕ Fin a → ℂ, ξ ∘ Sum.inr ∈ BoundedWittIndex a → AnalyticAt ℂ
      (fun ξ : archimedeanSum (g + r) ⊕ Fin a → ℂ => lexKey ((sym (ξ ∘ .inl), w (ξ ∘ .inr)) : B.P r)) ξ := fun ξ m => analyticAt_pi_iff.2 (by
    rintro (i | i)
    exacts [analyticAt_sym_apply (a1 ξ) _ _, ((hDistLe _ m).2.1 i).comp_of_eq (a2 ξ) rfl])
  obtain ⟨_, m1, _, hRhoInvMulRho, d, ζ, g1, g2, hComp, hCompSecond, hSizeBound, hGLe, hDoubleG⟩ := count2 (N := F ⊕ F') (B := archimedeanSum (g + r) ⊕ Fin a)
    (ψ := Sum.elim (fun P p => eval (fun i => MixedShimura2.co M (sym (p.2 ∘ .inl)) i.1 * u (p.2 ∘ .inr) i.2) P.1)
      fun P p => eval (Sum.elim p.1 (lexKey ((sym (p.2 ∘ .inl), w (p.2 ∘ .inr)) : B.P r))) P.1)
    GrowthBounds.C.weierstrass_division_holds PfaffianCounting.A.function_span_algebra hTowerData netParams K (L := L) (y := fun t => Sum.elim (upperTriangularCoords (τ t)) (z t)) (continuous_pi (by
      rintro (i | i)
      exacts [((smooth_and_partial_bound hTowerData (hLowerBound _ _) hFinitenessBranch.bounded_partials).1 0).continuous, (continuous_apply i).comp hFinitenessBranch.hAnalytic2.continuous]))
    (fun t t' h => slotLabels (Prod.ext ((hSymFixed t).symm.trans ((congrArg sym (funext fun i => congrFun h (.inl i))).trans (hSymFixed t')))
      (funext fun i => congrFun h (.inr i)))) (by
      rintro (P | P) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          ((analyticAt_coord coe theta_series_analytic_derivative M ((hSymFixed t).symm ▸ (widthFactor t).1) i.1).comp_of_eq ((a1 _).comp analyticAt_snd) rfl).mul
            (((hDistLe _ (hFinitenessBranch.mem_chart_domain t)).2.2.1 i.2).comp_of_eq ((a2 _).comp analyticAt_snd) rfl))
      · refine (AnalyticOnNhd.eval_mvPolynomial P.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, analyticAt_pi_iff.1
          ((a3 (Sum.elim (upperTriangularCoords (τ t)) (z t)) (hFinitenessBranch.mem_chart_domain t)).comp_of_eq analyticAt_snd rfl) i])
    (Sum.elim (fun i t => s t * MixedShimura2.co M (τ t) i.1 * u (z t) i.2) fun i t => lexKey ((τ t, w (z t)) : B.P r) i)
    (Sum.elim (fun P => rename (.inr ∘ .inl) P.1) fun P => rename (Sum.map id .inr) P.1) (D := A 16 Z + A 16 Z) (by
      rintro (i | i | i)
      exacts [complexDegreeBound_mul (complexDegreeBound_mono_degree (complexDegreeBound_mono_list l1 (hC8Le i.1)) exists_injective_family_of_distinct_fibers) (hLatticeMem i.2), complexDegreeBound_mono_degree (complexDegreeBound_mono_list l1 (hLowerBound i.1 i.2)) (by omega), complexDegreeBound_mono_degree (hLatticeFinal i) le_self_add]) (by
      rintro (P | P) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (hPowEq19 P).totalDegree_le.trans (hLower8 P)
      · obtain ⟨j, hj⟩ := hFieldSpec P.2
        exact hj ▸ hQ j) (by
      rintro (P | P) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, hSymFixed]
      · exact (congrArg (eval · P.1 = 0) (funext fun i => mul_assoc _ _ _)).to_iff.trans
          ((congrArg (· = 0) (GrowthBounds.C.toFiltration_smul2 (hPowEq19 P) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (widthFactor t).2)))
      · exact (congrArg (eval · P.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (by omega) b2 (hK _ .inr _ (le_of_add_le_right hAckShiftLe) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t, w (z t))) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (P | P) <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, hSymFixed]
      · obtain ⟨j, hj⟩ := f1 P.2
        rw [← hEvalZeroIff _ (hFinitenessBranch.mem_chart_domain _), ht p hp]
        exact hj ▸ (hS p hp).2.2.1 j
      · obtain ⟨j, hj⟩ := hFieldSpec P.2
        rw [ht p hp]
        exact hj ▸ (hS p hp).2.2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans
        ((congrArg (fun t => ((τ t, w (z t)) : B.P r)) h).trans (ht q hq))]
      exact (mul_le_mul (Nat.cast_le.2 hAckCardLe) (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le (Nat.cast_pos.2 he)
        (Nat.cast_le.2 (by omega)))) (Real.rpow_nonneg (zero_le_one.trans hY) _) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨⟨p, hp, rfl⟩, p', hp', rfl⟩ := And.intro (Finset.mem_image.1 m1) (Finset.mem_image.1 hRhoInvMulRho)
  choose H H0 hH using hDoubleG
  have z0 : ζ 0 ∘ .inr ∈ BoundedWittIndex a := hComp ▸ hFinitenessBranch.mem_chart_domain _
  have s0 : sym (ζ 0 ∘ .inl) = τ (tt p) := hComp ▸ hSymFixed _
  have op : IsOpen (BoundedWittIndex a) := by
    rw [BoundedWittIndex, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨ρ, r1, r2⟩ := exists_scale_ball ((((a3 _ z0).comp g2).eventually_analyticAt.and g1.eventually_analyticAt).and
    (((((a2 _).comp g2).continuousAt.eventually ((op.eventually_mem z0).and (eventually_nhdsWithin_iff.1 (hDistLe _ z0).2.2.2.2))).and
      (((analyticAt_upper_left_block _).comp ((a1 _).comp g2)).continuousAt.eventually_mem ((hStep53 g).1.mem_nhds ((tau_coords_mem_iff (sym_transpose2 _)).2
        (Set.mem_of_eq_of_mem s0 (widthFactor _).1))))).and (hGLe.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))
  have o := holomorphic fun t ht => (r1 t ht).1.1
  rw [← hComp] at hSizeBound
  refine ⟨p, hp, p', hp', fun t => (sym (ζ (ρ * t) ∘ .inl), w (ζ (ρ * t) ∘ .inr)), fun t => d (ρ * t),
    ⟨⟨fun i => o (.inl i), fun t ht => (tau_coords_mem_iff (sym_transpose2 _)).1 (r1 t ht).2.1.2⟩, fun i => o (.inr i),
      fun t ht => (hDistLe _ (r1 t ht).2.1.1.1).1, by_contra fun q => hSizeBound (r2 (fun s => ζ s = ζ 0) fun t ht => ?_)⟩,
    holomorphic (f := d) fun t ht => (r1 t ht).1.2, ?_, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩, fun t ht =>
      ⟨fun k => f2 _ (fun P => (hEvalZeroIff _ (r1 t ht).2.1.1.1 _ P).2 ((r1 t ht).2.2.1 (.inl P))) _ ⟨k, rfl⟩,
        fun l => hFieldBound _ (fun P => (r1 t ht).2.2.1 (.inr P)) _ ⟨l, rfl⟩⟩⟩
  · have := of_not_not fun m => q ⟨t, ht, m⟩
    simp only [mul_zero, Prod.mk.injEq] at this
    exact funext (Sum.rec (congrFun (sym_injective this.1)) (congrFun (of_not_not fun m => (r1 t ht).2.1.1.2 m this.2)))
  · show ((sym (ζ (ρ * 0) ∘ .inl), w (ζ (ρ * 0) ∘ .inr)) : B.P r) = p
    rw [mul_zero, s0, hComp]
    exact ht p hp
  · show d (ρ * 0) = _
    rw [mul_zero, hCompSecond, ht p' hp']
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((r1 t ht).2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem main_statement_holds4 (H : AnalyticDiscComparisons.PointCountHypotheses) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (ce : UnitDetCoveringMatrices) (hCentral4 : growthEstimate2) (li : algebraicAdmissibleGrowth) (pow_bound_le_counting_bound : BoundedPolynomialForIntegrality) (ignoreExtra : AnalyticLiftStatement) (un : HyperbolicityFromHeightBounds) (no : PositiveMonodromyDecomposition) (hbMem : HeightSizeComparisons.AdaptedValuationEstimates)
    (sg : IntegralBasisChangeBound) (ac : ThetaChartSetup.ChartsFromBoundedThetaData) (netParams : EffectiveModularRelations.existsCountingInput) (coe : ZilberPink3.C.PeriodDomainCompatibility) (theta_series_analytic_derivative : ZilberPink3.C.ThetaSeriesAnalyticDerivative) (hStep53 : Siegel2.AnalyticUniformization.hJCube)
    (hRelation3 : ∀ g M, ZilberPink3.logT 5 g M → GrowthBounds.Good g M (GrowthBounds.E 20 M)) (F S) : RecordBoundImplication F S := fun uniform_coordinate_definability G ge hGrowthCond g M lv r B R hAffineType sd => by
  have l : logT M R := ⟨lv.1, lv.dvd_of_le three_pos (le_trans (by omega) (GrowthBounds.le_E 6 _)), (GrowthBounds.le_E 95 M).trans hAffineType.1⟩
  obtain ⟨K, ζ, z, b₀, exists_injective_family_of_distinct_fibers, i⟩ := hGrowthCond B.D M R sd l
  have u := J.le_ground_apply G.toMonotoneWithAckermannLowerBound
  have hRestrictLe : ScaleAtLeast65536 (F R) := sd.1.trans (u R)
  have fa : ∀ {j} x, j ≤ 9 → A j x ≤ F x := fun x h => (Setup6.ack_iterate_mono_index h).trans (G.le x)
  have hAckSevenLe : ∀ x, ack 7 x ≤ F x := fun x => le_trans (ack_le_ack (by decide) le_rfl) (G.hAtZero3 x)
  obtain ⟨b, hb⟩ : ∃ b, b = A 3 (F R) := ⟨_, rfl⟩
  have b1 : F R ≤ b := hb ▸ Setup6.standardProductBasis le_rfl
  have b2 : b ≤ F (F R) := hb ▸ fa _ (by decide)
  have hRLeIterate : R ≤ F^[5] R := ShimuraComponentBounds.iterate_mono_count G.toMonotoneWithAckermannLowerBound (m := 0) (by decide) R
  have entriesBoundedBy2 : ScaleAtLeast65536 (F^[5] R) := sd.1.trans hRLeIterate
  have := embedInterval H ho hCentral4 ignoreExtra un no hbMem pow_bound_le_counting_bound l.1 l.2.1 ((S.C B.D).base M l.1 l.2.1).1
    (li 1 ![ζ] _ hRestrictLe (le_trans (by decide) hRestrictLe) fun i => by rwa [Subsingleton.elim i 0]) (ge B.D R b sd b1).1 ce sg
    (ac B.D _ K M 1 _ _ b i (hb ▸ ThetaChartSetup.ack_iterate_mono_right 3 exists_injective_family_of_distinct_fibers)) (raw_record_index_holds (r := r) (M := M) (n := R)) (Z := F^[5] R)
    ((ThetaChartSetup.shifted_growth_le_double_ack (hRestrictLe.trans b1) b1).trans ((hAckSevenLe _).trans (G.mono ((hAckSevenLe _).trans (G.mono ((fa _ (by decide)).trans (G.mono b2)))))))
    fun _ => raw_record_index_bound netParams coe theta_series_analytic_derivative hStep53 uniform_coordinate_definability (hRelation3 _ M lv.succ_of_scale_by_q) (((GrowthBounds.E_mono_index (by norm_num) M).trans hAffineType.1).trans hRLeIterate) (hAffineType.2.trans hRLeIterate) hRLeIterate entriesBoundedBy2
  refine raw_record_index_holds.up _ _ _ _ this (fun y ⟨P, p1, p2⟩ => ⟨P, ThetaChartSetup.matrix_inverse_bound_mono p1 ((u R).trans b1), ThetaChartSetup.change_of_basis_bound_antitone p2 (one_div_le_one_div_of_le
    (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) sd.1)) (Nat.cast_le.2 ((u R).trans b1)))⟩) ?_
  exact (Setup6.segmentProfile entriesBoundedBy2 (Setup6.standardProductBasis le_rfl) (Setup6.segmentProfile entriesBoundedBy2 (Setup6.standardProductBasis le_rfl) (Setup6.segmentProfile entriesBoundedBy2 (Setup6.standardProductBasis le_rfl) le_rfl))).trans ((Setup6.ack_iterate_mono_index (k := 9 * 3) (by decide)).trans
    ((ShimuraComponentBounds.ackIterate_le_iterate G.toMonotoneWithAckermannLowerBound 3 _).trans ((Function.iterate_add_apply F 3 5 R).ge.trans (ShimuraComponentBounds.iterate_mono_count G.toMonotoneWithAckermannLowerBound (by decide) R))))
end ShimuraComponentBounds.C
