/- Reading edition
Defines weighted theta-Wronskian products and weight functions, proves their
nonnegativity, invariance and analyticity, and establishes uniqueness and injectivity of
analytic chart lifts at base points.
-/

import P.PureShimura.C.ChartActionsAndCutoffSums
import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Place2
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura2.Datum2 PureShimura2.H PureShimura2.Z.logT
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram ProjectiveThetaImageInvariance)
variable {s : ℕ} {w : smallCols s} {D : Datum2} {c : ThetaCoordinateChange D} {z : smallCols s → smallCols c.N} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {k i ρ ρ' : ℕ} {g : Fin ρ → SquareMatrix D.n ℂ} {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : MultiIndex2 s i ≃ Fin ρ ⊕ Fin ρ'}
  {T : Finset κ} {c₁ : κ} {p y : Vec2 D.n ℝ} {W : Set (Vec2 D.n ℝ)}

lemma interval_power_estimate {a t x g E V C C' X X' : ℝ} {τ k e₀ e e' : ℕ} (t0 : 0 ≤ t) (ta : t ≤ a) (x0 : 0 ≤ x) (hxLe2 : x ≤ E * a ^ τ) (hStepAux5 : 0 ≤ g)
    (g1 : g ≤ 1) (hENonneg5 : 0 ≤ E) (hXNonneg19 : 0 ≤ X) (hXPrimeNonneg : 0 ≤ X') (b1 : V ^ 2 ≤ C * g * X' ^ e)
    (b2 : E * X' ^ (e * (k * (1 + 2 * τ) + e₀)) ≤ C' * X ^ e') : t * x ^ 2 * V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤
      |C| ^ (k * (1 + 2 * τ) + e₀) * |C'| * X ^ e' * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by
  have a0 := t0.trans ta
  have h1 : V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤ (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg V) (b1.trans (by gcongr; exact le_abs_self C)) _
  have h2 : a * g ^ k ≤ 1 + a ^ 2 * g ^ k := by
    nlinarith [pow_le_one₀ (n := k) hStepAux5 g1, mul_nonneg (pow_nonneg hStepAux5 k) (sq_nonneg (a - 1)), mul_nonneg (pow_nonneg hStepAux5 k) a0]
  have h3 := b2.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg hXNonneg19 e'))
  calc _ ≤ a * (E * a ^ τ) ^ 2 * (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) :=
        mul_le_mul (by gcongr) h1 (by rw [pow_mul]; positivity) (by positivity)
    _ = |C| ^ (k * (1 + 2 * τ) + e₀) * (E * X' ^ (e * (k * (1 + 2 * τ) + e₀))) * (E * (a * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by ring
    _ ≤ |C| ^ (k * (1 + 2 * τ) + e₀) * (|C'| * X ^ e') * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by gcongr
    _ = _ := by ring
variable (θ g P σ T c₁) in
def firstStageValue (n : ℕ) (z : smallCols s → smallCols c.N) (w : smallCols s) : ℂ :=
  θ (c.pt (z w)) c₁ * (∏ j ∈ T, θ (c.pt (z w)) j) ^ 2 * generalizedWronskian (standard_statement s) (combinedEvalFamily c g P σ z) w ^ n
variable (θ 𝒯 k) in
def thetaGrowthWeight (n : ℕ) (y : Vec2 D.n ℝ) : ℝ := thetaMonomialSum D θ 𝒯 y * (1 + ‖θ y‖ ^ 2 * blockMinGram D y ^ k) ^ n
lemma weightFactor_nonneg (n : ℕ) : 0 ≤ thetaGrowthWeight θ 𝒯 k n y := mul_nonneg Lower.normalizedSize_nonneg (by unfold EntrywiseAnalyticAt.blockMinGram; positivity)
lemma weightFactor_invariant (cn : ProjectiveThetaImageInvariance) (b : D.Base 3 θ 𝒯) (coordForm : ∀ i, D.IsAutomorphicForm 3 k fun y => θ y i) {γ} (h : γ ∈ D.level2 3) (m : y ∈ D.X) (n : ℕ) :
    thetaGrowthWeight θ 𝒯 k n (act2 γ y) = thetaGrowthWeight θ 𝒯 k n y := by
  rw [thetaGrowthWeight, thetaGrowthWeight, Lattice5.ratioSum_congruence_invariant b m h, Lower.modular_transform coordForm h m, ← (EntrywiseAnalyticAt.P.finite_coord_valuations_below_one cn (Lower.isAut_unipotent_real h) m).2.2, norm_smul, norm_pow]
  congr 3; ring
lemma wronskianProduct_congr (n : ℕ) (z z' : smallCols s → smallCols c.N) (w : smallCols s) (e : z =ᶠ[𝓝 w] z') : firstStageValue θ g P σ T c₁ n z w = firstStageValue θ g P σ T c₁ n z' w := by
  rw [firstStageValue, firstStageValue, e.self_of_nhds, congr_eventually fun μ => e.mono fun w' h => ?_]
  unfold combinedEvalFamily
  cases σ μ <;> simp only [Sum.elim_inl, Sum.elim_inr, h]
lemma analyticAt_comp_pt (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) {f : Vec2 D.n ℝ → ℂ} (h : f ∈ D.polynomialGrowthFunctions) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) :
    AnalyticAt ℂ (fun w => f (c.pt (z w))) w := (hFinMod D c).elim fun _ q => ((q.2.2.2 f).1 h.1 _ m).comp a
lemma analyticAt_sectionFamily (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cn : ProjectiveThetaImageInvariance) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) (μ : MultiIndex2 s i) : AnalyticAt ℂ (combinedEvalFamily c g P σ z μ) w := by
  unfold combinedEvalFamily
  cases σ μ
  exacts [analyticAt_comp_pt hFinMod (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn _) a m, AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _]
lemma analyticAt_wronskianProduct (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cn : ProjectiveThetaImageInvariance) (b : D.Base 3 θ 𝒯) (n : ℕ) (z : smallCols s → smallCols c.N) (w : smallCols s) (a : AnalyticAt ℂ z w)
    (m : z w ∈ c.Ω) : AnalyticAt ℂ (firstStageValue θ g P σ T c₁ n z) w :=
  ((analyticAt_comp_pt hFinMod (b.holomorphic c₁) a m).mul ((Finset.analyticAt_fun_prod T fun j _ => analyticAt_comp_pt hFinMod (b.holomorphic j) a m).pow 2)).mul
    ((analyticAt_wronskian analyticAt_const (analyticAt_sectionFamily hFinMod cn a m)).pow n)
variable (θ i c₁ W) in
def boundedAlgField (F : (smallCols s → smallCols c.N) → smallCols s → ℂ) (q m e : ℕ) (Ψ : Vec2 D.n ℝ → ℝ) : Prop := ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω →
  (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → ∃ α i₀, HasBoundedDenominator D q α ∧ (∀ j, ‖embed2 θ i₀ (modularAction D α (c.pt (z w))) j‖ ≤ 1) ∧ ∀ A (x : ℝ),
    AnalyticAt ℂ A w → 1 ≤ x → (∀ j, DerivBounded A i (fun w' => embed2 θ i₀ (modularAction D α (c.pt (z w'))) j) w x) →
      ∀ j, ‖(of (A w)).det ^ m * F z w * embed2 θ c₁ (c.pt (z w)) j‖ ≤ x ^ e * Ψ (c.pt (z w))
lemma firstStage_bounded (wronskian_frame_change : WronskianDeterminant) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (cn : ProjectiveThetaImageInvariance) (chart_translation_jacobian : ChartTranslationJacobian) (aevalTower_aeval_scaled : GrowthStatement) (b : D.Base 3 θ 𝒯) (coordForm : ∀ i, D.IsAutomorphicForm 3 k fun y => θ y i)
    (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C : ℝ} {e : ℕ} (tb : ∀ y ∈ W, ∃ t, hasFamilySizeWithAdvice D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, DerivBounded A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖generalizedWronskian A (combinedEvalFamily c g P σ z) w‖ ^ 2 ≤ C * blockMinGram D y * x ^ e)
    (e₀ : ℕ) : ∃ (n q m e' : ℕ) (C₀ : ℝ), 0 < q ∧ 0 ≤ C₀ ∧
      boundedAlgField θ i c₁ W (firstStageValue θ g P σ T c₁ n) q m e' fun y => C₀ * thetaGrowthWeight θ 𝒯 k (1 + 2 * T.card) y * blockMinGram D y ^ e₀ := by
  obtain ⟨m, hm⟩ := wronskian_frame_change s i
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨q, e', C', q0, hj⟩ := aevalTower_aeval_scaled D κ θ 𝒯 k b coordForm c _ p1 i (e * (k * (1 + 2 * T.card) + e₀))
  obtain ⟨_, _, hCnSpec, -⟩ := (cn D).2.2.2.2
  refine ⟨2 * (k * (1 + 2 * T.card) + e₀), q, m * (2 * (k * (1 + 2 * T.card) + e₀)), e',
    |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'|, q0, by positivity, fun z w a h v => ?_⟩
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
    (hCnSpec _ (pt_mem_of_mem_domain h)).1.le (hCnSpec _ (pt_mem_of_mem_domain h)).2.1 Lower.normalizedSize_nonneg (zero_le_one.trans x1) (zero_le_one.trans hxMem)
    (tb z w A x' a hAnalytic41 (c.bij.1 _ h).2.symm v hxMem hxEq) rowSchedule
  refine (Eq.trans_le ?_ this).trans_eq (by unfold thetaGrowthWeight; change _ * (thetaMonomialSum D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show generalizedWronskian A (combinedEvalFamily c g P σ z) w = _ from e1, firstStageValue, mul_pow, ← pow_mul]
  congr 1; ring

variable {C : D.ThetaFamilyData} {M a : ℕ} {𝒜 : Fin (a + 1) → SquareMatrix D.n ℚ} {c₀ : Fin (C.r M)}
  {β : smallCols s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ}
lemma combinedCoords_level_three (h : 𝒜 0 = 1) (c₁ : Fin (C.r 3)) (y : Vec2 D.n ℝ) :
    (etaOfScale C M 𝒜 c₀ y ∘ fun j => .inr (0, c₁, j)) = embed2 (C.θ 3) c₁ y :=
  congrArg (embed2 (C.θ 3) c₁) ((congrArg (modularAction D · y) h).trans (modularAction_one2 y))
lemma norm_cutoff_mul_le {c₁ : Fin (C.r 3)} {F : (smallCols s → smallCols c.N) → smallCols s → ℂ} {q m e : ℕ} {Ψ : Vec2 D.n ℝ → ℝ} (K : boundedAlgField (C.θ 3) i c₁ W F q m e Ψ)
    (psiMap : ∀ y, 0 ≤ Ψ y) (L : GradingRep M 𝒜) (hANonneg11 : 𝒜 0 = 1) (cast_val_of_dvd : ∀ α, HasBoundedDenominator D q α → ∃ i, ∃ δ ∈ D.level2 3, α = castMap2 δ * 𝒜 i)
    (h : HasCompatibleGaloisLift c z 𝒜 c₀ β w) {A} {x : ℝ} (hAnalytic41 : AnalyticAt ℂ A w) (x1 : 1 ≤ x) (indexEmbed : ∀ j, ‖β w j‖ ≤ 1 → DerivBounded A i (fun w => β w j) w x)
    (j : Fin (C.r 3)) {γ} (hγ : γ ∈ D.level2 M) :
    ‖(of (A w)).det ^ m * indicatorOnRegion c W F (actOnChart c γ z) w * β w (.inr (0, c₁, j))‖ ≤ x ^ e * Ψ (act2 γ (c.pt (z w))) := by
  rw [← (actOnChart_mem_domain hγ h.self_of_nhds.2.1).2]
  replace h := h.modularAction L hγ
  generalize actOnChart c γ z = z at h ⊢
  obtain ⟨a1, a2, -, hNhdsSpec⟩ := h.self_of_nhds
  unfold indicatorOnRegion
  split_ifs with v
  · obtain ⟨α, i₀, dq, le, rowSchedule⟩ := K z w a1 a2 v
    obtain ⟨l, δ, d, rfl⟩ := cast_val_of_dvd α dq
    have e := fun j => h.mono fun w' k => (congrFun k.2.2.2 (.inr (l, i₀, j))).symm.trans (projEmbed_level_conj_invariant (first_joint_of_inputs L l) d (pt_mem_of_mem_domain k.2.1) i₀ j).symm
    rw [← hNhdsSpec, show etaOfScale C M 𝒜 c₀ _ _ = _ from congrFun (combinedCoords_level_three hANonneg11 c₁ _) j]
    exact rowSchedule A x hAnalytic41 x1 (fun j => (indexEmbed _ ((congrArg norm (e j).self_of_nhds).trans_le (le j))).congr (e j)) j
  · rw [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (psiMap _)
variable (c c₁ θ p) in
def hBound6 (I : Fin s → κ) (z : smallCols s → smallCols c.N) : Prop := AnalyticAt ℂ z (embed2 θ c₁ p ∘ I) ∧ z (embed2 θ c₁ p ∘ I) = c.cd p ∧
  coefficientSpace (embed2 θ c₁ p) I (fun w => embed2 θ c₁ (c.pt (z w))) (embed2 θ c₁ p ∘ I)
lemma chart_lift_unique (sec : AnalyticCurveStatement) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (bas : IntegralBasisChange (embed2 θ c₁ p) I)
    {z' : smallCols s → smallCols c.N} (h : hBound6 c θ c₁ p I z) (h' : hBound6 c θ c₁ p I z') : z' =ᶠ[𝓝 (embed2 θ c₁ p ∘ I)] z := by
  obtain ⟨f, hFSpec, hf⟩ := sec s κ _ I bas
  obtain ⟨β, -, u, -⟩ := hf _ self_mem_frameVariety hFSpec
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  exact eventuallyEq_nhds_of_unique_germ exists_int_lift_of_reduction three_pos dvd_rfl b h.1 h'.1 (h.2.1 ▸ p1) (by rwa [h.2.1, p2]) (h'.2.1.trans h.2.1.symm)
    ((h'.2.2.eventuallyEq_nhds_of_unique_germ (β' := β) (by simpa only [h'.2.1, p2] using u)).trans (h.2.2.eventuallyEq_nhds_of_unique_germ (by simpa only [h.2.1, p2] using u)).symm)
lemma chart_lift_fderiv_injective (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (h : hBound6 c θ c₁ p I z) :
    Function.Injective (fderiv ℂ z (embed2 θ c₁ p ∘ I)) := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  have a : AnalyticAt ℂ (fun v => embed2 θ c₁ (c.pt v) ∘ I) (z (embed2 θ c₁ p ∘ I)) := by
    rw [h.2.1]
    exact analyticAt_pi_iff.2 fun j => (analyticAt_comp_pt hFinMod (b.holomorphic _) analyticAt_id p1).div (analyticAt_comp_pt hFinMod (b.holomorphic _) analyticAt_id p1)
      (p2.symm ▸ n :)
  have := (a.differentiableAt.hasFDerivAt.comp _ h.1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (h.2.2.2.mono fun _ k => k.2))
  exact Function.LeftInverse.injective (g := fderiv ℂ (fun v => embed2 θ c₁ (c.pt v) ∘ I) _) fun v => DFunLike.congr_fun this v
lemma exists_chart_lift_at_base (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (level2 : uniformGeneralTypeBound) (L : GradingRep M 𝒜) (hANonneg11 : 𝒜 0 = 1) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {c₁ : Fin (C.r 3)}
    {I : Fin s → Fin (C.r 3)} (h : coefficientSpace (etaOfScale C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (e : β w = etaOfScale C M 𝒜 c₀ p) :
    w = embed2 (C.θ 3) c₁ p ∘ I ∧ ∃ z, HasCompatibleGaloisLift c z 𝒜 c₀ β w ∧ hBound6 c (C.θ 3) c₁ p I z := by
  obtain rfl : w = embed2 (C.θ 3) c₁ p ∘ I := by rw [← h.2.self_of_nhds.2, e, ← combinedCoords_level_three (c₀ := c₀) hANonneg11]; rfl
  obtain ⟨T, hT, t0⟩ := (base_of_canonical L C).model.ratIndicator p hp
  obtain ⟨z, l, z0⟩ := lift (c := c) L exists_int_lift_of_reduction level2 hp p0 hT h (e ▸ Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0) hp p0 e.symm
  have := coefficientSpace.comp (fun j => Sum.inr (0, c₁, j)) (I' := I) h
  rw [combinedCoords_level_three hANonneg11] at this
  exact ⟨rfl, z, l, l.self_of_nhds.1, z0, this.congr (l.mono fun w' k => by simp only [← k.2.2.2, combinedCoords_level_three hANonneg11])⟩

end PureShimura2.Z.Place2
