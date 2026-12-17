/- Reading edition
Defines summable domination profiles for functions on the domain. Summing auxiliary
functions over congruence translates as Poincaré-type series, it builds the bounded
auxiliary function for a transcendence basis and proves the analytic side assembly.
-/

import P.PureShimura.W.WronskianWeightedBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Place2
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura2.Datum2 PureShimura2.H PureShimura2.Z.logT
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance)
variable {s : ℕ} {w : smallCols s} {D : Datum2} {c : ThetaCoordinateChange D} {C : D.ThetaFamilyData} {k : ℕ}

variable (D) in
def IsSummableMajorant (Ψ : Vec2 D.n ℝ → ℝ) (e : ℕ) (u : D.level2 3 → ℝ) : Prop := (∀ y, 0 ≤ Ψ y) ∧ Summable u ∧ (∀ γ, 0 ≤ u γ) ∧ ∀ y ∈ D.X,
  (∀ γ : D.level2 3, Ψ (act2 γ.1 y) ≤ (1 + ‖y‖) ^ e * u γ) ∧ ∃ δ : D.level2 3, ∀ γ : D.level2 3, Ψ (act2 γ.1 y) ≤ u (γ * δ)
lemma exists_summable_growth_majorant (cn : ProjectiveThetaImageInvariance) (mult : SummableGramOverCongruence) (hTheta25 : ThetaDecayBeatsPolynomial) (coordForm : ∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) : ∃ e, ∀ (n : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ u, IsSummableMajorant D (fun y => C₀ * thetaGrowthWeight (C.θ 3) (C.𝒯 3) k n y * blockMinGram D y ^ e) e u := by
  obtain ⟨e, u, hSummable13, hu⟩ := mult D
  refine ⟨e, fun n C₀ C0 => ?_⟩
  obtain ⟨C₁, h⟩ := hTheta25 D _ _ _ k (first_index_card_le_two_pow_T C) coordForm (e + n)
  have hPowNonneg : ∀ y, 0 ≤ blockMinGram D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((hPowNonneg _).trans (hu _ EntrywiseAnalyticAt.P.base_point_mem_domain γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (weightFactor_nonneg n)) (hPowNonneg y), hSummable13.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have hPSpec := EntrywiseAnalyticAt.P.one_le_one_add_norm3 (act2 δ y)
  have hOneLeSum : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k := le_add_of_nonneg_right (by unfold EntrywiseAnalyticAt.blockMinGram; positivity)
  have hBoundC : thetaGrowthWeight (C.θ 3) (C.𝒯 3) k n y * (1 + ‖act2 δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [thetaGrowthWeight, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hPSpec (e.le_add_right n)) (pow_le_pow_right₀ hOneLeSum (n.le_add_left e))
      (by positivity) (by positivity)) Lower.normalizedSize_nonneg
  have hScaledBound := (le_mul_of_one_le_right (weightFactor_nonneg n) (one_le_pow₀ hPSpec)).trans hBoundC
  simp only [fun γ : D.level2 3 => weightFactor_invariant cn (first_index_card_le_two_pow_T C) coordForm γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left hScaledBound C0) (hu y m γ) (hPowNonneg _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.level2 3)⁻¹, fun γ => ?_⟩
  have := hu _ (action_mem_domain2 d m) (γ * (⟨δ, d⟩ : D.level2 3)⁻¹)
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, show (γ * (⟨δ, d⟩ : D.level2 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (weightFactor_nonneg n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBoundC C0) (u0 _)

variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {β : smallCols s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ} {F : (smallCols s → smallCols c.N) → smallCols s → ℂ} {Ψ : Vec2 D.n ℝ → ℝ}
  {u : D.level2 3 → ℝ} {p : Vec2 D.n ℝ} {U : RationalSubspace D.n} {z : smallCols s → smallCols c.N} (K : boundedAlgField (C.θ 3) i c₁ (D.subspaceSlice U p) F q m e' Ψ) (J : IsSummableMajorant D Ψ e u)
  (L : GradingRep M 𝒜) (hANonneg11 : 𝒜 0 = 1) (cast_val_of_dvd : ∀ α, HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L hANonneg11 cast_val_of_dvd p1
lemma galois_descent2 (h : coefficientSpace (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (l : HasCompatibleGaloisLift c z 𝒜 c₀ β w) :
    ∃ v : D.level2 M → ℝ, Summable v ∧ ∀ᶠ w' in 𝓝 w, ∀ γ : D.level2 M, ‖indicatorOnRegion c (D.subspaceSlice U p) F (actOnChart c γ z) w'‖ ≤ v γ := by
  obtain ⟨x, x1, indexEmbed⟩ := eventually_deriv_bounded h.1 i
  obtain ⟨a1, a2, -⟩ := l.self_of_nhds
  have hSummable13 : Summable fun γ : D.level2 M => u ⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩ := J.2.1.comp_injective
    (i := fun γ : D.level2 M => (⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩ : D.level2 3)) fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have hEventuallyLe : ∀ᶠ w' in 𝓝 w, 1 + ‖c.pt (z w')‖ ≤ 1 + ‖c.pt (z w)‖ + 1 := (continuousAt_const.add ((c.hAnalytic2.1 _ a2).continuousAt.comp
    a1.continuousAt).norm).eventually_le_const (lt_add_one _)
  refine ⟨_, (hSummable13.mul_left ((1 + ‖c.pt (z w)‖ + 1) ^ e)).mul_left (x ^ e'), ?_⟩
  filter_upwards [indexEmbed, l.eventually_nhds, h.2, hEventuallyLe] with w' indexEmbed l y r γ
  have := norm_cutoff_mul_le K J.1 L hANonneg11 cast_val_of_dvd l (A := standard_statement s) analyticAt_const x1 (fun j _ => indexEmbed j) c₁ γ.2
  have o := aeval_rat_eq_zero_of_mem y.1 (X (.inr (0, c₁, c₁)) - 1) (by
    rw [map_sub, aeval_X, map_one, show etaOfScale C M 𝒜 c₀ p _ = _ from congrFun (combinedCoords_level_three hANonneg11 c₁ p) c₁, embed2, div_self p1, sub_self])
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at o
  rw [o, show of (standard_statement s w') = 1 from Matrix.ext fun a b => by simp [standard_statement, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
    one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (((J.2.2.2 _ (pt_mem_of_mem_domain l.self_of_nhds.2.1)).1 ⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r e) (J.2.2.1 _))) (by positivity))
lemma wronskian_nonzero (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (level2 : uniformGeneralTypeBound) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, hBound6 c (C.θ 3) c₁ p I z →
      ∑' γ : D.level2 M, indicatorOnRegion c (D.subspaceSlice U p) F (actOnChart c γ z) (embed2 (C.θ 3) c₁ p ∘ I) ≠ 0) :
    HasBoundedAuxiliaryFunction (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (base_of_canonical L C).model.ratIndicator p hp
  obtain ⟨Ξ, hXiSum⟩ : ∃ Ξ : (smallCols s → _) → smallCols s → ℂ, ∀ β w z, HasCompatibleGaloisLift c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.level2 M, indicatorOnRegion c (D.subspaceSlice U p) F (actOnChart c γ z) w :=
    ⟨fun β w => ∑' γ : D.level2 M, indicatorOnRegion c (D.subspaceSlice U p) F (actOnChart c γ (Classical.epsilon fun z => HasCompatibleGaloisLift c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.eventuallyEq_nhds_of_unique_germ L exists_int_lift_of_reduction (Classical.epsilon_spec (p := fun z => HasCompatibleGaloisLift c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        tsum_cutoff_reindex f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (level2 D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L exists_int_lift_of_reduction level2 hp p0 hT h n m x0 e
    refine ⟨fun β' k => (hXiSum β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (hXiSum β w z l).symm, ?_, fun A x hxMem x1 indexEmbed j => ?_⟩
    · obtain ⟨v, hVMem7, hWitness⟩ := galois_descent2 K J L hANonneg11 cast_val_of_dvd p1 h l
      obtain ⟨r, hRPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hWitness.and l)
      exact (analyticAt_tsum hRPos hVMem7 (fun γ => differentiableOn_cutoff f2 fun w' k => ⟨analyticAt_actOnChart γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (actOnChart_mem_domain γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (hXiSum β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (pt_mem_of_mem_domain l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.level2 M => (⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩ : D.level2 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [hXiSum β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (norm_cutoff_mul_le K J.1 L hANonneg11 cast_val_of_dvd l hxMem x1 indexEmbed j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := exists_chart_lift_at_base (c := c) exists_int_lift_of_reduction level2 L hANonneg11 hp p0 h e
  rw [hXiSum β _ z l, e1]
  exact nz z b

omit K J L hANonneg11 cast_val_of_dvd p1
theorem analytic_side_assembly : AnalyticSideAssembly := by
  intro wronskian_frame_change hSelect sec hCoordModel hPeriodModel cn _ _ _ mult chart_translation_jacobian tb hTheta25 hLiftData exists_int_lift_of_reduction local_relation_propagation boundedMeasurable_holds level2 D C p hp c₁ p1
  obtain ⟨c, -⟩ := hCoordModel D
  obtain ⟨k, -, hk⟩ := (first_index_card_le_two_pow_T C).full
  have coordForm : ∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i := fun i =>
    mul_one k ▸ (hk 1 _).2 ⟨X i, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩
  obtain ⟨s, I, bas⟩ := exists_transcendence_basis (embed2 (C.θ 3) c₁ p)
  have ex : ∀ {M a} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ}, GradingRep M 𝒜 → 𝒜 0 = 1 → ∃ c₀, C.θ M p c₀ ≠ 0 ∧
      IntegralBasisChange (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧ ∃ β z, coefficientSpace (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β
        (embed2 (C.θ 3) c₁ p ∘ I) ∧ HasCompatibleGaloisLift c z 𝒜 c₀ β (embed2 (C.θ 3) c₁ p ∘ I) ∧ hBound6 c (C.θ 3) c₁ p I z := fun {M a 𝒜} L hANonneg11 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((base_of_canonical L C).model.ne p hp)
    have b : IntegralBasisChange (etaOfScale C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [IntegralBasisChange, show (etaOfScale C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (combinedCoords_level_three hANonneg11 c₁ p)]
      exact ⟨bas.1, fun j => ((level2 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, hFSpec, hf⟩ := sec s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ self_mem_frameVariety hFSpec
    obtain ⟨e, z, l, r⟩ := exists_chart_lift_at_base (c := c) exists_int_lift_of_reduction level2 L hANonneg11 hp p0 h (v.self_of_nhds self_mem_frameVariety).symm
    rw [e] at h l
    exact ⟨c₀, p0, b, β, z, h, l, r⟩
  obtain ⟨_, M₁, 𝒜₁, m1, a1, l1, -⟩ := boundedMeasurable_holds D 1 one_pos
  obtain ⟨-, -, -, -, z, -, -, hZSpec⟩ := ex (l1 _ m1 dvd_rfl) a1
  obtain ⟨v1, v2, -⟩ := c.bij.2 p hp
  have hZMem : z (embed2 (C.θ 3) c₁ p ∘ I) ∈ c.Ω := hZSpec.2.1 ▸ v1
  obtain ⟨U, hUSpec, hLocalSpec6, den⟩ := local_relation_propagation D 3 _ _ _ three_pos dvd_rfl (first_index_card_le_two_pow_T C) c s _ I z c₁ p hp bas hZSpec.1 hZSpec.2.1 p1 hZSpec.2.2
  obtain ⟨ρ, g, ind, tb⟩ := tb D c U p hUSpec
  obtain ⟨i, ρ', σ, P, hISpec⟩ := hSelect s c.N ρ (fun a w => D.idx5 (g a) (c.pt (z w))) z _
    (fun a => analyticAt_comp_pt hPeriodModel (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _) hZSpec.1 hZMem) hZSpec.1 (chart_lift_fderiv_injective hPeriodModel (first_index_card_le_two_pow_T C) hp p1 hZSpec) fun b h => ind b (den ρ g b h)
  obtain ⟨C₁, e₁, tb⟩ := tb s i ρ' σ P
  obtain ⟨T, hT, t0⟩ := (first_index_card_le_two_pow_T C).model.ratIndicator p hp
  obtain ⟨e, hj⟩ := exists_summable_growth_majorant cn mult hTheta25 coordForm
  obtain ⟨n, q, m, e', C₀, q0, C0, K⟩ := firstStage_bounded (c₁ := c₁) wronskian_frame_change hPeriodModel cn chart_translation_jacobian hLiftData (first_index_card_le_two_pow_T C) coordForm hp hT tb e
  obtain ⟨u, J⟩ := hj (1 + 2 * T.card) C₀ C0
  obtain ⟨a, M₀, 𝒜, m0, hANonneg11, L, cast_val_of_dvd⟩ := boundedMeasurable_holds D q q0
  have f1 := wronskianProduct_congr (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have hSumWeight := fun z' (b : hBound6 c (C.θ 3) c₁ p I z') γ => cutoff_congr (W := D.subspaceSlice U p) f1
    ((chart_lift_unique sec exists_int_lift_of_reduction (first_index_card_le_two_pow_T C) hp p1 bas hZSpec b).fun_comp fun v => c.cd (act2 γ (c.pt v)))
  obtain ⟨M, M0, d, nz⟩ := exists_level_tsum_ne_zero (a := fun γ => indicatorOnRegion c (D.subspaceSlice U p) (firstStageValue (C.θ 3) g P σ T c₁ n) (actOnChart c γ z) (embed2 (C.θ 3) c₁ p ∘ I)) m0 (by
    obtain ⟨c₀, -, -, β, z', h, l, b⟩ := ex (L _ m0 dvd_rfl) hANonneg11
    obtain ⟨v, hVMem7, hWitness⟩ := galois_descent2 K J (L _ m0 dvd_rfl) hANonneg11 cast_val_of_dvd p1 h l
    exact hVMem7.of_norm_bounded fun γ => (congrArg norm (hSumWeight z' b γ).symm).trans_le (hWitness.self_of_nhds γ)) (by
    rw [cutoff_congr (z := actOnChart c 1 z) (z' := z) f1 ((hZSpec.1.continuousAt.eventually (c.op.1.mem_nhds hZMem)).mono fun w h =>
      (congrArg c.cd (EntrywiseAnalyticAt.P.arithmeticAction_one_apply _)).trans (c.bij.1 _ h).2), indicatorOnRegion, if_pos hLocalSpec6, firstStageValue, hZSpec.2.1, v2]
    exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n hISpec))
  obtain ⟨c₀, p0, b, -⟩ := ex (L M M0 d) hANonneg11
  exact ⟨M, a, s, 𝒜, c₀, I, hANonneg11, L M M0 d, p0, b, wronskian_nonzero K J (L M M0 d) hANonneg11 cast_val_of_dvd p1 exists_int_lift_of_reduction level2 hp p0 f1 (analyticAt_wronskianProduct hPeriodModel cn (first_index_card_le_two_pow_T C) n)
    fun z' b' => (tsum_congr fun γ : D.level2 M => hSumWeight z' b' γ).trans_ne nz⟩

end PureShimura2.Z.Place2
