/- Reading edition
Shows that kernel bounds survive multiplication by a controlled factor and taking powers,
that summable dominating families transform under group translation, and assembles an
auxiliary analytic function from these estimates.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.PureShimura.P.PoincareSeriesAuxiliaryFunctions
import P.PureShimura.C.ChartTranslationJacobianIdentity
import P.PureShimura.A.AlgebraicLocalUniformization

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.Z.Place2
open PureShimura2 PureShimura2.Z PureShimura2.Z.Place2 Matrix Complex MvPolynomial Filter Topology Metric PureShimura2.Datum2 PureShimura2.H PureShimura2.Z.logT
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance)
variable {s : ℕ} {w : smallCols s} {D : Datum2} {c : ThetaCoordinateChange D} {k : ℕ}
section
variable {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {i ρ ρ' : ℕ} {g : Fin ρ → SquareMatrix D.n ℂ}
  {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : MultiIndex2 s i ≃ Fin ρ ⊕ Fin ρ'} {T : Finset κ} {c₁ : κ} {p : Vec2 D.n ℝ} {W : Set (Vec2 D.n ℝ)}
lemma firstStage_bounded (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cn : ProjectiveThetaImageInvariance) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C C' : ℝ} {e e₀ e' m q : ℕ}
    (hm : ∀ (A : smallCols s → Fin s → smallCols s) (h : smallCols s → ℂ) (f : MultiIndex2 s i → smallCols s → ℂ) p, AnalyticAt ℂ A p → AnalyticAt ℂ h p →
      (∀ μ, AnalyticAt ℂ (f μ) p) → generalizedWronskian A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (MultiIndex2 s i) * generalizedWronskian (standard_statement s) f p)
    (tb : ∀ y ∈ W, ∃ t, hasFamilySizeWithAdvice D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, DerivBounded A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖generalizedWronskian A (combinedEvalFamily c g P σ z) w‖ ^ 2 ≤ C * blockMinGram D y * x ^ e)
    (hj : ∀ t, hasFamilySizeWithAdvice D t → ∃ (α : SquareMatrix D.n ℚ) (i₀ : κ), HasBoundedDenominator D q α ∧ (∀ j, ‖embed2 θ i₀ (modularAction D α (t *ᵥ c.pt (c.cd p))) j‖ ≤ 1) ∧
      ∀ s (A : smallCols s → Fin s → smallCols s) (v : smallCols s → smallCols c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = c.cd p → 1 ≤ x →
        (∀ j, DerivBounded A i (fun w' => embed2 θ i₀ (modularAction D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧ (∀ j, DerivBounded A i (fun w' => v w' j - c.cd p j) w x') ∧
          thetaMonomialSum D θ 𝒯 (t *ᵥ c.pt (c.cd p)) * x' ^ (e * (k * (1 + 2 * T.card) + e₀)) ≤ C' * x ^ e') :
    boundedAlgField θ i c₁ W (firstStageValue θ g P σ T c₁ (c := c) (2 * (k * (1 + 2 * T.card) + e₀))) q (m * (2 * (k * (1 + 2 * T.card) + e₀))) e'
      fun y => |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'| * thetaGrowthWeight θ 𝒯 k (1 + 2 * T.card) y * blockMinGram D y ^ e₀ := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨_, _, hCn, -⟩ := (cn D).2.2.2.2
  have chart_translation_jacobian := Lattice5.chart_translation_jacobian
  intro z w a h v
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x hAnalytic41 x1 indexEmbed j => ?_⟩
  obtain ⟨x', hxMem, hxEq, rowSchedule⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x hAnalytic41 ((chart_translation_jacobian D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (indexEmbed j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (pt_mem_of_mem_domain h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w hAnalytic41 analyticAt_const (analyticAt_sectionFamily (g := g) (P := P) (σ := σ) hFinMod cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (pt_mem_of_mem_domain h))) T.card
  have := interval_power_estimate (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * embed2 θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [embed2, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq Lower.normalizedSize_eq_sum_norm_prod.symm))
    (hCn _ (pt_mem_of_mem_domain h)).1.le (hCn _ (pt_mem_of_mem_domain h)).2.1 Lower.normalizedSize_nonneg (zero_le_one.trans x1) (zero_le_one.trans hxMem)
    (tb z w A x' a hAnalytic41 (c.bij.1 _ h).2.symm v hxMem hxEq) rowSchedule
  refine (Eq.trans_le ?_ this).trans_eq (by unfold thetaGrowthWeight; change _ * (thetaMonomialSum D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show generalizedWronskian A (combinedEvalFamily c g P σ z) w = _ from e1, firstStageValue, mul_pow, ← pow_mul]
  congr 1; ring

lemma kernel_bound_pow_mul {F : (smallCols s → smallCols c.N) → smallCols s → ℂ} {q m e : ℕ} {Ψ Ψ₁ : Vec2 D.n ℝ → ℝ} (K : boundedAlgField θ i c₁ W F q m e Ψ) {ν : Vec2 D.n ℝ → ℂ} {U : ℝ}
    (h : ∀ y ∈ D.X, Ψ y * ‖ν y‖ = Ψ₁ y ∧ 0 ≤ Ψ₁ y ∧ Ψ₁ y ≤ U) (j : ℕ) :
    boundedAlgField θ i c₁ W (fun z w => (F z w * ν (c.pt (z w))) ^ (j + 1)) q (m * (j + 1)) (e * (j + 1)) fun y => U ^ j * Ψ₁ y := fun z w a o v => by
  obtain ⟨α, i₀, dq, le, rowSchedule⟩ := K z w a o v
  refine ⟨α, i₀, dq, le, fun A x hAnalytic41 x1 indexEmbed l => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h _ (pt_mem_of_mem_domain o)
  have := h2.trans h3
  by_cases n : θ (c.pt (z w)) c₁ = 0
  · rw [embed2, n, div_zero, mul_zero, norm_zero]; positivity
  have b1 := mul_le_mul_of_nonneg_right (rowSchedule A x hAnalytic41 x1 indexEmbed c₁) (norm_nonneg (ν (c.pt (z w))))
  have b2 := mul_le_mul_of_nonneg_right (rowSchedule A x hAnalytic41 x1 indexEmbed l) (norm_nonneg (ν (c.pt (z w))))
  rw [mul_assoc (x ^ e), h1, ← norm_mul] at b1 b2
  rw [embed2, div_self n, mul_one] at b1
  refine (Eq.trans_le ?_ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (b1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) j) b2
    (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [← norm_pow, ← norm_mul]
  congr 1; ring
end
lemma local_rules (pow : powerSumNonvanishing) {Γ : Type} [Group Γ] {a : Γ → ℂ} {g : Γ → ℝ} {μ : Γ → Γ → ℂ} {B : ℝ} {S : ℕ} (hStepAux5 : ∀ γ, 0 < g γ)
    (b : ∀ γ, ‖a γ‖ ≤ B * g γ) (a1 : a 1 ≠ 0) (h : ∀ δ γ, g γ * ‖μ δ γ‖ = g (δ⁻¹ * γ)) (hSummable13 : Summable g) (l : 2 * ∑' γ, g γ ≤ S * g 1) :
    ∃ δ j, j + 1 ≤ 8 * S ^ 2 ∧ ∑' γ, (a γ * μ δ γ) ^ (j + 1) ≠ 0 := by
  have rowSchedule : BddAbove (Set.range fun γ => ‖a γ‖ / g γ) := ⟨B, Set.forall_mem_range.2 fun γ => (div_le_iff₀ (hStepAux5 γ)).2 (b γ)⟩
  have p := (div_pos (norm_pos_iff.2 a1) (hStepAux5 1)).trans_le (le_ciSup rowSchedule 1)
  obtain ⟨δ, d⟩ := exists_lt_of_lt_ciSup (half_lt_self p)
  have e : ∀ γ, ‖a γ * μ δ γ‖ = ‖a γ‖ / g γ * g (δ⁻¹ * γ) := fun γ => by rw [← h, ← mul_assoc, div_mul_cancel₀ _ (hStepAux5 γ).ne', norm_mul]
  have k : ∀ γ, ‖a γ * μ δ γ‖ ≤ 2 * (‖a δ‖ / g δ) * g (δ⁻¹ * γ) := fun γ =>
    (e γ).trans_le (mul_le_mul_of_nonneg_right ((le_ciSup rowSchedule γ).trans (by linarith)) (hStepAux5 _).le)
  have s1 := ((Equiv.mulLeft δ⁻¹).hasSum_iff.2 hSummable13.hasSum).mul_left (2 * (‖a δ‖ / g δ))
  have s2 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) k s1.summable
  have q := (half_pos p).trans d
  obtain ⟨j, hjMem, hjNorm, hjSpec⟩ := pow _ (fun γ => a γ * μ δ γ) δ S s2.of_norm (norm_pos_iff.1 ((mul_pos q (hStepAux5 _)).trans_eq (e δ).symm))
    ((hasSum_le k s2.hasSum s1).trans (by rw [e, inv_mul_cancel]; nlinarith))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjMem.ne'
  exact ⟨δ, j, hjNorm, hjSpec⟩
variable {C : D.ThetaFamilyData}
lemma exists_summable_growth_majorant (cn : ProjectiveThetaImageInvariance) (hTheta25 : ThetaDecayBeatsPolynomial) (coordForm : ∀ i, D.IsAutomorphicForm 3 k fun y => C.θ 3 y i) {e : ℕ} {u : D.level2 3 → ℝ} (hSummable13 : Summable u)
    (hu : ∀ y ∈ D.X, ∀ γ : D.level2 3, blockMinGram D (act2 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ) (n : ℕ) (C₀ : ℝ) (C0 : 0 ≤ C₀) :
    ∃ u, IsSummableMajorant D (fun y => C₀ * thetaGrowthWeight (C.θ 3) (C.𝒯 3) k n y * blockMinGram D y ^ e) e u := by
  obtain ⟨C₁, h⟩ := hTheta25 D _ _ _ k (first_index_card_le_two_pow_T C) coordForm (e + n)
  have hStepAux5 : ∀ y, 0 ≤ blockMinGram D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((hStepAux5 _).trans (hu _ EntrywiseAnalyticAt.P.base_point_mem_domain γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (weightFactor_nonneg n)) (hStepAux5 y), hSummable13.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have hPSpec := EntrywiseAnalyticAt.P.one_le_one_add_norm3 (act2 δ y)
  have hOneLeSum : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * blockMinGram D y ^ k := le_add_of_nonneg_right (by unfold EntrywiseAnalyticAt.blockMinGram; positivity)
  have b1 : thetaGrowthWeight (C.θ 3) (C.𝒯 3) k n y * (1 + ‖act2 δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [thetaGrowthWeight, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hPSpec (e.le_add_right n)) (pow_le_pow_right₀ hOneLeSum (n.le_add_left e))
      (by positivity) (by positivity)) Lower.normalizedSize_nonneg
  have b2 := (le_mul_of_one_le_right (weightFactor_nonneg n) (one_le_pow₀ hPSpec)).trans b1
  simp only [fun γ : D.level2 3 => weightFactor_invariant cn (first_index_card_le_two_pow_T C) coordForm γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left b2 C0) (hu y m γ) (hStepAux5 _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.level2 3)⁻¹, fun γ => ?_⟩
  have := hu _ (action_mem_domain2 d m) (γ * (⟨δ, d⟩ : D.level2 3)⁻¹)
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, show (γ * (⟨δ, d⟩ : D.level2 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (weightFactor_nonneg n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1 C0) (u0 _)

lemma dominated_translate {Ψ : Vec2 D.n ℝ → ℝ} {e : ℕ} {u : D.level2 3 → ℝ} (J : IsSummableMajorant D Ψ e u) (δ : D.level2 3) {V : ℝ} (v : 0 ≤ V) :
    (IsSummableMajorant D (fun y => V * Ψ (act2 δ.1 y)) e fun γ => V * u (δ * γ)) ∧ ∀ y ∈ D.X, Ψ (act2 δ.1 y) ≤ ∑' γ, u γ := by
  obtain ⟨a, b, d, h⟩ := J
  refine ⟨⟨fun y => mul_nonneg v (a _), ((Equiv.mulLeft δ).summable_iff.2 b).mul_left V, fun γ => mul_nonneg v (d _), fun y m => ?_⟩,
    fun y m => (h y m).2.elim fun ε k => (k δ).trans (b.le_tsum _ fun _ _ => d _)⟩
  simp only [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]
  exact ⟨fun γ => (mul_le_mul_of_nonneg_left ((h y m).1 (δ * γ)) v).trans_eq (by ring),
    (h y m).2.imp fun ε k γ => mul_le_mul_of_nonneg_left ((k (δ * γ)).trans_eq (by rw [mul_assoc])) v⟩
section
variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {F : (smallCols s → smallCols c.N) → smallCols s → ℂ} {Ψ : Vec2 D.n ℝ → ℝ}
  {u : D.level2 3 → ℝ} {p : Vec2 D.n ℝ} {U : RationalSubspace D.n} (K : boundedAlgField (C.θ 3) i c₁ (D.subspaceSlice U p) F q m e' Ψ) (J : IsSummableMajorant D Ψ e u)
  (L : GradingRep M 𝒜) (hANonneg11 : 𝒜 0 = 1) (cast_val_of_dvd : ∀ α, HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L hANonneg11 cast_val_of_dvd p1
lemma wronskian_nonzero {R : ℕ} (hR : m + i + e' ≤ R) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (level2 : uniformGeneralTypeBound) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, hBound6 c (C.θ 3) c₁ p I z →
      ∑' γ : D.level2 M, indicatorOnRegion c (D.subspaceSlice U p) F (actOnChart c γ z) (embed2 (C.θ 3) c₁ p ∘ I) ≠ 0) :
    HasAuxiliaryAnalyticFunction R (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (base_of_canonical L C).model.ratIndicator p hp
  obtain ⟨Ξ, hXiSum⟩ : ∃ Ξ : (smallCols s → _) → smallCols s → ℂ, ∀ β w z, HasCompatibleGaloisLift c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.level2 M, indicatorOnRegion c (D.subspaceSlice U p) F (actOnChart c γ z) w :=
    ⟨fun β w => ∑' γ : D.level2 M, indicatorOnRegion c (D.subspaceSlice U p) F (actOnChart c γ (Classical.epsilon fun z => HasCompatibleGaloisLift c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.eventuallyEq_nhds_of_unique_germ L exists_int_lift_of_reduction (Classical.epsilon_spec (p := fun z => HasCompatibleGaloisLift c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        tsum_cutoff_reindex f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, hR, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (level2 D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L exists_int_lift_of_reduction level2 hp p0 hT h n m x0 e
    refine ⟨fun β' k => (hXiSum β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (hXiSum β w z l).symm, ?_, fun A x hAnalytic41 x1 indexEmbed j => ?_⟩
    · obtain ⟨v, hvMem, hv⟩ := galois_descent2 K J L hANonneg11 cast_val_of_dvd p1 h l
      obtain ⟨r, hRPos, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hv.and l)
      exact (analyticAt_tsum hRPos hvMem (fun γ => differentiableOn_cutoff f2 fun w' k => ⟨analyticAt_actOnChart γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (actOnChart_mem_domain γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (hXiSum β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (pt_mem_of_mem_domain l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.level2 M => (⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩ : D.level2 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [hXiSum β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (norm_cutoff_mul_le K J.1 L hANonneg11 cast_val_of_dvd l hAnalytic41 x1 indexEmbed j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, roundedWeight_le_scaled (residue_zero_iff_exists_nsmul L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := exists_chart_lift_at_base (c := c) exists_int_lift_of_reduction level2 L hANonneg11 hp p0 h e
  rw [hXiSum β _ z l, e1]
  exact nz z b

end
end PureShimuraBounds2.Z.Place2
