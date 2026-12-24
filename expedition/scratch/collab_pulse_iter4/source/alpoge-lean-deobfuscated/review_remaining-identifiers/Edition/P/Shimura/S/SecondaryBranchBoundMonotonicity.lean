/- Reading edition
Proves monotonicity of coefficient, datum, context, index and point bounds, then combines
the supplied estimates to establish the secondary branch conclusion.
-/

import P.Shimura.E.EffectivePairedLociAndModularEquations
import P.Shimura.C.CountingCurvesAndIteratedLifts
import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.SpecialPoints.T.ThetaSetupBoundCalculus

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.J
open PureShimura2 MixedShimura3.L MixedDatum Siegel2.F
open MixedShimura2 (modular_uniform_below_budget FixesLowVectors)
open MixedShimura2.N (subset_of_closed6)
open PureShimuraBounds2 (isBoundedDatum ScaleAtLeast65536)
open PureShimuraBounds2.K (scaleOfGrowthBound le_affineLineGrading_of_le)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {R R' : ℕ}
theorem coefficient_bound_mono {K : Type} [CommRing K] {z : K} (h : PureShimuraBounds2.flagWeightsSatisfy R z) (l : R ≤ R') : PureShimuraBounds2.flagWeightsSatisfy R' z :=
  h.imp fun _ p => ⟨p.1, p.2.1.trans l, fun i => (p.2.2.1 i).trans (Int.ofNat_le.2 l), p.2.2.2⟩
theorem datum_bound_mono {D : Datum2} (h : isBoundedDatum D R) (l : R ≤ R') : isBoundedDatum D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => coefficient_bound_mono (h.2.2 j) l⟩
theorem datum_size_of_datum_bound {D : Datum2} (h : isBoundedDatum D R) : PureShimuraBounds2.Setup6.SizeAtMost2 D R :=
  ⟨h.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h.2.1.2 i j k))⟩
theorem context_bound_mono {g : ℕ} {B : MixedDatum g} (h : ShimuraComponentBounds.IsBoundedContext B R) (l : R ≤ R') : ShimuraComponentBounds.IsBoundedContext B R' :=
  ⟨datum_bound_mono h.1 l, datum_bound_mono h.2.1 l, datum_bound_mono h.2.2.1 l, fun i j k => coefficient_bound_mono (h.2.2.2 i j k) l⟩
theorem layered_index_bound_mono {g M : ℕ} {ι : LayeredIndex g M} (h : ShimuraComponentBounds.layeredSizeAtMost ι R) (l : R ≤ R') : ShimuraComponentBounds.layeredSizeAtMost ι R' :=
  ⟨⟨⟨h.1.1.1.trans l, h.1.1.2.trans l⟩, h.1.2.1.trans l, fun i => (h.1.2.2.1 i).trans l, h.1.2.2.2.trans (Submodule.span_mono
    fun _ ⟨u, b, v, w⟩ => ⟨u, b, fun i j => (v i j).trans (Int.ofNat_le.2 l), w⟩)⟩, context_bound_mono h.2 l⟩
theorem level_function_mono {D : Datum2} {y} (h : PureShimuraBounds2.LevelFunction D R y) (p : 0 < R) (l : R ≤ R') : PureShimuraBounds2.LevelFunction D R' y := h.imp fun _ u =>
  ⟨fun i j => ⟨(u.1 i j).1.trans (Int.ofNat_le.2 l), (u.1 i j).2.trans (Int.ofNat_le.2 l)⟩,
    PureShimuraBounds2.ThetaChartSetup.change_of_basis_bound_antitone u.2 (one_div_le_one_div_of_le (Nat.cast_pos.2 p) (Nat.cast_le.2 l))⟩

theorem secondary_branch_of_bounded_inputs (a : OptimalSubvarietyInputs) (x₀ : LieAndAnalyticInputs) (y₀ : AuxiliaryConstructionInputs) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (two : ProductCompatibility4) (hAnalytic32 : EntrywiseAnalyticAt.automorphicFormsClosure) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2)
    {level8 : ℕ} (hκ : level8 ≤ 7) (hRelation3 : MixedShimura2.growthFunctionExists level8) (normExponent : MixedCoordinateModels.ProductModelAndOrbitCriterion level8) (quadratic_limit_of_bounded_defect : MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8) (al : MixedCoordinateModels.SliceSubvarietyAndDimension level8) (ju : MixedCoordinateModels.CurveCriterionForLift level8) : ShimuraComponentBounds.CountingEstimatesStep := by
  rintro Φ 𝒮 projectiveNumerator ⟨pd, slotDegree, cn, hContextCondition⟩ g M lv ⟨r, 𝔲, D, B⟩ φ R hRConditions
  have hLevelKappa : ZilberPink3.logT level8 g M := lv.mono hκ le_rfl
  have hLevelSix : ZilberPink3.logT 6 g M := lv.mono (by norm_num) le_rfl
  have M0 := lv.1
  have h3 : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (GrowthBounds.le_E 7 (g + 65536)))).trans lv.2
  obtain ⟨c₀, 𝒯, hg⟩ := hRelation3 g M hLevelKappa
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.grading_rep.2.1
  have hBRCondition : ShimuraComponentBounds.IsBoundedContext B R := hRConditions.2
  have hMLeR : M ≤ R := (GrowthBounds.le_E 95 M).trans hRConditions.1.1.1
  have inducedMap : g + r ≤ R := hRConditions.1.1.2
  obtain ⟨𝔰, s0, s1, s2, hScaleSpec⟩ : ∃ 𝔰 : PureShimuraBounds2.K.Sc, R = 𝔰.affineLineGrading 0 ∧ (∀ j, Φ (𝔰.affineLineGrading j) = 𝔰.affineLineGrading (j + 1)) ∧ (∀ j, PureShimuraBounds2.A 30 (𝔰.affineLineGrading j) ≤ 𝔰.affineLineGrading (4 + j)) ∧
      𝔰.affineLineGrading 99 = PureShimuraBounds2.hxPolar Φ R := ⟨scaleOfGrowthBound projectiveNumerator.inducedMap.toMonotoneWithAckermannLowerBound hBRCondition.1.1, rfl, fun j => ((scaleOfGrowthBound projectiveNumerator.inducedMap.toMonotoneWithAckermannLowerBound hBRCondition.1.1).succ_of_scale_by_q j).symm, fun j =>
    (PureShimuraBounds2.K.aLeM projectiveNumerator.inducedMap.toMonotoneWithAckermannLowerBound (n := 4) (by norm_num) _).trans_eq (Function.iterate_add_apply Φ 4 j R).symm, rfl⟩
  have i : ∀ {c}, c ≤ R → PureShimuraBounds2.K.levelPowerOperator 𝔰 c 0 := fun h => ⟨h.trans_eq s0⟩
  have up : ∀ j, R ≤ 𝔰.affineLineGrading j := fun j => s0.trans_le (𝔰.up j.zero_le)
  obtain ⟨hAtSelf, hAtM, hAtSum, hAuxBound, hBlockBound⟩ := And.intro (i le_rfl) (And.intro (i hMLeR) (And.intro (i (le_self_add.trans inducedMap))
    (And.intro (i (le_add_self.trans inducedMap)) (i hBRCondition.1.2.1.1))))
  obtain ⟨k₀, -, bs⟩ := (projectiveNumerator.nm.nm B.D M R hBRCondition.1 ⟨M0, h3, hMLeR⟩).bs
  have hb := ((𝒮.C B.D).base M M0 h3).1
  obtain ⟨r1, -, r2⟩ := projectiveNumerator.red B.D _ (datum_bound_mono hBRCondition.1 (up 0))
  replace r2 := (r2 M M0 (hMLeR.trans (up 0))).2
  rw [s1] at r1 r2
  have red : ∀ z ∈ B.X r, ∃ γ, FixesLowVectors γ ∧ ∃ δ ∈ B.D.level2 3, IsControlledPoint (𝔰.affineLineGrading 20) (modularAction γ δ z) := fun z h =>
    let ⟨γ, u, v⟩ := MixedShimura2.ParabolicLieAlgebraBounds.exists_low_fixing_reduction a.G.f.hLTwo a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput prod_pow_bounds h.1
    let ⟨δ, d, w⟩ := r1 _ h.2
    ⟨γ, u, δ, d, v, level_function_mono w (M0.trans_le (hMLeR.trans (up _))) 𝔰.up⟩
  obtain ⟨Γ, hGammaCardLe, hΓ⟩ := (MixedShimura2.SymmetricOrbitExtensions.toValueContext2 a.G a.l a.b).exists_bounded_level_representatives (g := g) (r := r) M0 h2
  obtain ⟨T, hTCardLe, hT⟩ := PureShimuraBounds2.ThetaChartSetup.exists_finset_bounded_matrices B.D.n (𝔰.affineLineGrading (0 + 1))
  obtain ⟨x₁, _, ex⟩ : ∃ x, PureShimuraBounds2.K.levelPowerOperator 𝔰 x 2 ∧ Fintype.card (Siegel2.LayeredIndex g M) = x := ⟨M ^ (g + g), ⟨le_affineLineGrading_of_le 𝔰 _ _⟩, by simp⟩
  obtain ⟨x₂, _, hCardEqXTwo⟩ : ∃ x, PureShimuraBounds2.K.levelPowerOperator 𝔰 x 2 ∧ Fintype.card (MixedShimura2.UpperIndex r) = x := ⟨_, ⟨le_trans (by
    rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (le_affineLineGrading_of_le 𝔰 (r * r + 1) _)⟩, rfl⟩
  replace hGammaCardLe : Γ.card ≤ x₁.factorial * (4 * M) ^ (x₂ * x₁) := by rw [← ex, ← hCardEqXTwo, ← Fintype.card_prod]; exact hGammaCardLe
  have hGammaCardBound : PureShimuraBounds2.K.levelPowerOperator 𝔰 Γ.card 9 := ⟨hGammaCardLe.trans (le_affineLineGrading_of_le 𝔰 _ _)⟩
  have hTCardBound : PureShimuraBounds2.K.levelPowerOperator 𝔰 T.card 9 := ⟨hTCardLe.trans (le_affineLineGrading_of_le 𝔰 _ _)⟩
  have nu : Γ.card * T.card * Fintype.card (MixedShimura2.UpperIndex r → Siegel2.LayeredIndex g M) * 𝔰.affineLineGrading (20 + 1) * 3 ≤ PureShimuraBounds2.hxPolar Φ R := by
    rw [Fintype.card_fun (α := MixedShimura2.UpperIndex r), ex, hCardEqXTwo]
    exact (le_affineLineGrading_of_le 𝔰 _ 99).trans_eq hScaleSpec
  have L := (l1 g r B).2
  have hCutEstimate := fun V (cut : GrowthBounds.IsCutOutByHomogeneousEquations (B.X r) (stateAt D.θ ((𝒮.C B.D).θ M)) Set.univ R V) S Q => exists_iterated_lift_of_card_bound (S := S) (Q := Q) (C := 𝔰.affineLineGrading (20 + 1))
    a x₀ trace_mul_neg l1 h3 hg D M0 (normExponent g M hLevelKappa r 𝔲 D h3 B _ _ _ hb).2 (fun p h =>
      (al g M hLevelKappa r 𝔲 D h3 B _ _ _ hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2) (quadratic_limit_of_bounded_defect g M hLevelKappa r 𝔲 D h3 B _ _ _ hb).2.2
    (ju g M hLevelKappa r 𝔲 D h3 B _ _ _ hb) red hΓ (T := T) (fun δ d => let ⟨t, u, _, w⟩ := r2 δ (roundedWeight_le_scaled x₀.lv _ (one_dvd 3) d)
      ⟨t, (hT t).2 u, by simpa using mul_mem d (inv_mem (roundedWeight_le_scaled x₀.lv _ h3 w)), w⟩) nu (cut.closure_subset2 subset_rfl)
    (modular_image_inter_equations a x₀ trace_mul_neg l1 hAnalytic32 M0 h2 (a.b.hMLeB2 g r M _ _ hg) D bs hRConditions.1.2.2.1 cut (le_affineLineGrading_of_le 𝔰 _ _) (le_affineLineGrading_of_le 𝔰 _ _))
  rw [← s1 20] at hCutEstimate
  refine ⟨fun e V e0 eisensteinSix cut k N F n1 hF => ?_, fun e V e0 eisensteinSix cut s hs k N F n1 hF => ?_⟩
  · have hV : Closed2 (B.X r) (coordForm (stateAt D.θ ((𝒮.C B.D).θ M))) V := cut.closure_subset2 subset_rfl
    have hInst3 := i eisensteinSix
    refine hCutEstimate V cut _ _ (counting_curve_of_bounded_locus a l1 cn hLevelSix φ (layered_index_bound_mono hRConditions (up 20))) 0 e0 (le_affineLineGrading_of_le 𝔰 _ _) () k N N F (Nat.one_le_cast.2 n1) le_rfl
      fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, hScaleEq22⟩ := hF p m
    obtain ⟨hZMem, hZCondition, -⟩ := vertical_locus_preserves_hull_and_dim a l1 D.symm (subset_of_closed6 hV v) u
    change toFamily2 M 𝔲 p = levelOrbit M (pairedLocus (B := B) (r := r) l x) at hScaleEq22
    rw [toFamily2, ← hZCondition] at hScaleEq22
    obtain ⟨γ₀, g1, δ₀, g2, w, hWMem, hZEqTransform⟩ := hScaleEq22.le (mem_orbit_hull ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z hZMem).1).1).1)
    obtain ⟨hWDomain, hSubset, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w hWMem
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((trace_mul_neg g r B).1 γ₀ (MixedShimura2.fixes_low_of_mem_level_group a.l g1) δ₀ (roundedWeight_le_scaled x₀.lv _ h3 g2)) ((trace_mul_neg g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, hRefinedCondition, hRefinedConclusion⟩ := t' l'
    obtain ⟨hTransformedMem, hTransformedCondition, hTransformedSpec, -⟩ := t2 w hWDomain
    rw [← show z = modularAction γ₀ δ₀ w from hZEqTransform] at hTransformedMem hTransformedCondition hTransformedSpec
    obtain ⟨-, t8, t9, -⟩ := hRefinedConclusion z hTransformedMem
    refine ⟨l'', t8 (hTransformedCondition ((((L _ _).1 v2).2 w).1 hWMem)), mono7 (hRefinedCondition _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (eval2 a x₀ trace_mul_neg l1 h3 routing_lower_bound exists_singleton_norm_lower_bound D.symm hTransformedMem (hTransformedSpec.ge.trans ?_))).trans (modular_action_preserves_canonical trace_mul_neg l1 D.symm i d hZMem).2.1.le)⟩
    rintro _ ⟨o, hOMem, rfl⟩
    exact hScaleEq22.ge ⟨γ₀, g1, δ₀, g2, o, hSubset.le hOMem, rfl⟩
  have hV : Closed2 (B.X r) (coordForm (stateAt D.θ ((𝒮.C B.D).θ M))) V := cut.closure_subset2 subset_rfl
  have hInst3 := i eisensteinSix
  obtain ⟨D₂, e₁, q, d₂⟩ := pd B.D B.D _ (datum_bound_mono hBRCondition.1 (up 0)) (datum_bound_mono hBRCondition.1 (up 0))
  obtain ⟨E₂, e₂, q₂, d₃⟩ := pd B.E B.E _ (datum_bound_mono hBRCondition.2.2.1 (up 0)) (datum_bound_mono hBRCondition.2.2.1 (up 0))
  rw [s1] at d₂ d₃
  obtain ⟨B₂, rfl, hContextSpec⟩ := projectiveNumerator.main_reduction (g + g) D₂ _ (le_affineLineGrading_of_le 𝔰 _ _) d₂
  have hReductionComparison := upper_threshold_of_core_bounds (projectiveNumerator.red B.E _ (datum_bound_mono hBRCondition.2.2.1 (up 0))).1 (projectiveNumerator.red B.E _ (datum_bound_mono hBRCondition.2.2.1 ((up _).trans (s1 0).ge))).2.1
  rw [s1] at hContextSpec hReductionComparison
  rw [s1] at hReductionComparison
  obtain ⟨⟨a₁, hFirstBound, hFirstSpec⟩, a₂, hSecondBound, hSecondSpec⟩ := And.intro (LinearGroup.HeightBoundedSubspaces.integral_descent_of_height_bounds B.E _ (𝔰.exists_model_with_given_periods 0) (datum_size_of_datum_bound (datum_bound_mono hBRCondition.2.2.1 (up 0)))) (LinearGroup.HeightBoundedSubspaces.integral_descent_of_height_bounds E₂ _ d₃.1 (datum_size_of_datum_bound d₃))
  obtain ⟨c, hCBound, hLower⟩ := exists_controlled_paired_exponent 𝔰 q₂ x₀ hReductionComparison hFirstSpec hSecondSpec ⟨𝔰.up⟩ ⟨(hFirstBound.trans (s2 _)).trans 𝔰.up⟩ ⟨(hSecondBound.trans (s2 _)).trans 𝔰.up⟩
  obtain ⟨n, hNBound, hNSpec⟩ := controlled_modular_pair_bound 𝔰 a l1 D.symm x₀ trace_mul_neg q hLower (slotDegree g r B B B₂ e₁ E₂ e₂ _ q q₂ (le_affineLineGrading_of_le 𝔰 _ _) (context_bound_mono hBRCondition (up _)) (context_bound_mono hBRCondition (up _)) hContextSpec
    (datum_bound_mono d₃ 𝔰.up)) hRConditions.1.2.2.2 hCBound ⟨(s1 _).le⟩ hAtSelf
  obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
  refine hCutEstimate V cut _ _ (counting_curve_of_paired_locus a l1 y₀ two hContextCondition hLevelSix φ (layered_index_bound_mono hRConditions (up 20)) q (context_bound_mono hContextSpec 𝔰.up)) n e0 (le_affineLineGrading_of_le 𝔰 _ _) ⟨_, r₁⟩ k ⌊N⌋₊ N F n1
    (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
  obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, hScaleEq22, hUCondition, v6, hVConclusion⟩ := hF p m
  exact (hNSpec _ s hs p (subset_of_closed6 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, hScaleEq22, hUCondition, Nat.cast_le.2 (Nat.le_floor v6), hVConclusion⟩
    z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, mono7 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
end MixedShimura3.J
