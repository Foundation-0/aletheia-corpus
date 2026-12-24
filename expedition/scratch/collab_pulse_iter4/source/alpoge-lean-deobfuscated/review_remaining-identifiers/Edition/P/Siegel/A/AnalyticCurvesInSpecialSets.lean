/- Reading edition
Combines rescaling of holomorphic curves in the unit disc, holomorphy of theta coordinates
along curves, countability of single orbits, and Zariski closure containment to assemble
algebraic size bounds.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem norm_scaled_lt {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    ‖(r : ℂ) * t‖ < r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have : ‖t‖ < 1 := by simpa using ht
  nlinarith [norm_nonneg t]

private theorem scaled_mem_unit_ball {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  exact (norm_scaled_lt hr ht).trans_le hr1

private theorem holomorphic_rescale {κ : Type} {f : ℂ → κ → ℂ} (hf : IsHolomorphicAtIdentity f) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsHolomorphicAtIdentity fun t => f ((r : ℂ) * t) := by
  intro i
  exact (hf i).comp ((differentiable_id.const_mul (r : ℂ)).differentiableOn)
    (fun t ht => scaled_mem_unit_ball hr hr1 ht)

private theorem transcendence_degree_rescale {κ : Type} {n : ℕ} {f : ℂ → κ → ℂ} (hf : HasTranscendenceDegreeAtMost n f) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : HasTranscendenceDegreeAtMost n fun t => f ((r : ℂ) * t) := by
  intro j
  obtain ⟨P, hP, h⟩ := hf j
  exact ⟨P, hP, fun t ht => h _ (scaled_mem_unit_ball hr hr1 ht)⟩

private theorem local_model_rescale {τ : ℂ → CoordinateFamily g} (hτ : LocalModelGrowth τ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    LocalModelGrowth fun t => τ ((r : ℂ) * t) := by
  obtain ⟨hDiff16, hs, t₁, ht₁, hNonzero⟩ := hτ
  refine ⟨holomorphic_rescale (f := partitionEntropy τ) hDiff16 hr hr1, fun t ht => hs _ (scaled_mem_unit_ball hr hr1 ht), ?_⟩
  by_contra hc
  push Not at hc
  apply hNonzero
  ext a b
  have han : AnalyticOnNhd ℂ (fun t => τ t a b) (Metric.ball 0 1) :=
    (hDiff16 (a, b)).analyticOnNhd Metric.isOpen_ball
  have hEventuallyEq8 : (fun t => τ t a b) =ᶠ[nhds 0] fun _ => τ 0 a b := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have hmem : (r : ℂ)⁻¹ * t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
      rw [mem_ball_zero_iff] at ht
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact ht
    have := hc _ hmem
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul, mul_zero] at this
    rw [this]
  exact han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self one_pos) hEventuallyEq8 ht₁

private theorem differentiableOn_theta_coord {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → CoordinateFamily g} (hτ : IsHolomorphicAtIdentity (partitionEntropy τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegelProof g) (i : LayeredIndex g M) :
    DifferentiableOn ℂ (fun t => thetaConstantAtLevel M (τ t) i) (Metric.ball 0 1) := by
  have h1 : DifferentiableOn ℂ (fun t => (fun a b => τ t a b : Fin g → Fin g → ℂ)) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => hτ (a, b)
  exact (hb.holomorphic i).comp h1 (fun t ht => hs t ht)

private theorem differentiableOn_coord_form {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hb : Base g M c 𝒯) {τ : ℂ → CoordinateFamily g} (hτ : IsHolomorphicAtIdentity (partitionEntropy τ))
    (hs : ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ siegelProof g) {f : CoordinateFamily g → ℂ} (hf : f ∈ F.coordForm (thetaConstantAtLevel M)) :
    DifferentiableOn ℂ (fun t => f (τ t)) (Metric.ball 0 1) := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  have hφ := differentiableOn_theta_coord hb hτ hs
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (hφ i)

private theorem factor_zero_of_mul_zero {f₁ f₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1)) (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1))
    (h : ∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t * f₂ t = 0) :
    (∀ t ∈ Metric.ball (0 : ℂ) 1, f₁ t = 0) ∨ ∀ t ∈ Metric.ball (0 : ℂ) 1, f₂ t = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨t₁, ht₁, hf₁⟩, t₂, ht₂, hf₂⟩ := hc
  have ha₁ := h₁.analyticOnNhd Metric.isOpen_ball
  have ha₂ := h₂.analyticOnNhd Metric.isOpen_ball
  have hEventuallyEq8 : f₂ =ᶠ[nhds t₁] 0 := by
    filter_upwards [(ha₁ t₁ ht₁).continuousAt.eventually_ne hf₁, Metric.isOpen_ball.mem_nhds ht₁]
      with t ht ht'
    exact (mul_eq_zero.1 (h t ht')).resolve_left ht
  exact hf₂ (ha₂.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    ht₁ hEventuallyEq8 ht₂)

private theorem orbit_singleton_countable (Γ : Subgroup (SubFamily g)) (p : CoordinateFamily g) : (orbitSet Γ {p}).Countable := by
  have : Countable (MatrixFamily g ℤ) := inferInstanceAs (Countable (SymplecticIndex g → SymplecticIndex g → ℤ))
  refine (Set.countable_range fun γ : SubFamily g => act2 γ.1 p).mono ?_
  rintro _ ⟨γ, -, _, rfl, rfl⟩
  exact ⟨γ, rfl⟩

private theorem image_ball_uncountable {τ : ℂ → CoordinateFamily g} (hτ : LocalModelGrowth τ) :
    ¬ (τ '' Metric.ball 0 1).Countable := by
  obtain ⟨hDiff16, -, t₁, ht₁, hNonzero⟩ := hτ
  obtain ⟨a, b, hab⟩ : ∃ a b, τ t₁ a b ≠ τ 0 a b := by
    by_contra h
    push Not at h
    exact hNonzero (Matrix.ext h)
  intro hTauCond
  set φ : ℂ → ℝ := fun t => ‖τ t a b - τ 0 a b‖ with hφ
  have hcont : ContinuousOn φ (Metric.ball 0 1) :=
    (((hDiff16 (a, b)).continuousOn).sub continuousOn_const).norm
  have hconn : IsPreconnected (φ '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ hcont
  have hc' : (φ '' Metric.ball 0 1).Countable := by
    have : φ '' Metric.ball 0 1 = (fun x : CoordinateFamily g => ‖x a b - τ 0 a b‖) '' (τ '' Metric.ball 0 1) := by
      rw [Set.image_image]
    rw [this]
    exact hTauCond.image _
  have hpos : 0 < φ t₁ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hIntervalSubsetImage : Set.Icc 0 (φ t₁) ⊆ φ '' Metric.ball 0 1 :=
    hconn.Icc_subset ⟨0, Metric.mem_ball_self one_pos, by simp [hφ]⟩ ⟨t₁, ht₁, rfl⟩
  have h0 := MeasureTheory.measure_mono_null hIntervalSubsetImage (hc'.measure_zero MeasureTheory.volume)
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

private theorem zariski_closure_subset {M : ℕ} {Y Z : Set (CoordinateFamily g)} (hDataZ : F.Closed2 (siegelProof g) (F.coordForm (thetaConstantAtLevel M)) Z)
    (hSubset38 : Y ⊆ Z) :
    {x ∈ siegelProof g | ∀ f ∈ F.coordForm (thetaConstantAtLevel M), (∀ y ∈ Y, f y = 0) → f x = 0} ⊆ Z := by
  obtain ⟨T, hT, rfl⟩ := hDataZ
  intro x hx
  exact ⟨hx.1, fun f hf => hx.2 f (hT hf) fun y hy => (hSubset38 hy).2 f hf⟩

end Siegel2

theorem Siegel2.AnalyticInputs2.algebraic_size_bounds2 : Siegel2.GramDeterminantBounds → Siegel2.SubvarietyBasicProperties → Siegel2.BlockLieProducts → Siegel2.SecondAuxIndex → Siegel2.DefiningMatrixHeightBound → Siegel2.LieDomainAlgebraicityAndIrreducibility → Siegel2.F.AdjointPairs → Siegel2.F.OperatorAnticommutators → Siegel2.F.ModelDimensionFormula → Siegel2.F.hNPos4 → Siegel2.LevelThreeSpecialSetDescription → Siegel2.HeightSizeComparisons → Siegel2.hMulLe17 := by
  intro hL2 _ hLBound hA2 hDefHeight hModular hK1 hK2 hCastEq hN1 hHeightSplitAux hFirst g M 𝒯 hLevelPos hAEstimate V 𝔥 N v τ w hV hAlong hw hw1 hw0
    hInit9 hadm hRadiusLt3 hτ
  have hZeroMemBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hps : τ 0 ∈ Siegel2.siegelProof g := hAlong.2.1 0 hZeroMemBall
  obtain ⟨c, c', η, -, -, -, -, -, hbase⟩ := hLevelPos.2.2
  have hA := hA2 g M 𝒯 hLevelPos
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 (hA.2.2.2.1 (τ 0) hps)
  have hcont : ContinuousAt (fun t => Siegel2.thetaConstantAtLevel M (τ t) c₀) 0 :=
    ((Siegel2.differentiableOn_theta_coord hbase hAlong.1 hAlong.2.1 c₀).differentiableAt
      (Metric.isOpen_ball.mem_nhds hZeroMemBall)).continuousAt
  obtain ⟨ε, hε, hNeOnBall⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_ne hc₀)
  set r : ℝ := min ε 1 with hrDef
  have hr : 0 < r := lt_min hε one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  set τ₁ : ℂ → Siegel2.CoordinateFamily g := fun t => τ ((r : ℂ) * t) with hτ₁
  set w₁ : ℂ → Siegel2.TensorMatrix g ℂ := fun t => w ((r : ℂ) * t) with hw₁
  have hmem : ∀ t ∈ Metric.ball (0 : ℂ) 1, (r : ℂ) * t ∈ Metric.ball (0 : ℂ) 1 :=
    fun t ht => Siegel2.scaled_mem_unit_ball hr hr1 ht
  have h0 : τ₁ 0 = τ 0 := by simp [hτ₁]
  have hTauOne : Siegel2.LocalModelGrowth τ₁ := Siegel2.local_model_rescale hAlong hr hr1
  have hNonzeroOnUnitBall : ∀ t ∈ Metric.ball (0 : ℂ) 1, Siegel2.thetaConstantAtLevel M (τ₁ t) c₀ ≠ 0 := by
    intro t ht
    refine hNeOnBall ?_
    rw [dist_zero_right]
    exact (Siegel2.norm_scaled_lt hr ht).trans_le (min_le_left _ _)
  obtain ⟨𝔩, hIdealProp, hws, hIdealEstimate⟩ := hAEstimate τ₁ c₀ hTauOne hNonzeroOnUnitBall
  rw [h0] at hIdealProp hws hIdealEstimate
  have hTauOneAux := hFirst g 𝔥 𝔩 N v τ₁ w₁ hTauOne.1 (Siegel2.holomorphic_rescale hw hr hr1) (Siegel2.transcendence_degree_rescale hw1 hr hr1)
    (by simpa [hw₁] using hw0) hInit9 (by rwa [h0]) (by rwa [h0])
    (fun t ht => by rw [h0]; exact ⟨hws t ht, (hτ _ (hmem t ht)).2⟩)
  rw [h0] at hTauOneAux
  set Y : Set (Siegel2.CoordinateFamily g) := τ₁ '' Metric.ball 0 1 with hY
  set W : Set (Siegel2.CoordinateFamily g) :=
    {x ∈ Siegel2.siegelProof g | ∀ f ∈ Siegel2.F.coordForm (Siegel2.thetaConstantAtLevel M), (∀ y ∈ Y, f y = 0) → f x = 0} with hW
  have hHeightDef := hDefHeight g M 𝒯 hLevelPos
  have hYX : Y ⊆ Siegel2.siegelProof g := by
    rintro _ ⟨t, ht, rfl⟩
    exact hTauOne.2.1 t ht
  have hYW : Y ⊆ W := fun y hy => ⟨hYX hy, fun f _ hf => hf y hy⟩
  have hTauZeroMemY : τ 0 ∈ Y := ⟨0, hZeroMemBall, h0⟩
  have hpW : τ 0 ∈ W := hYW hTauZeroMemY
  have hWCond : Siegel2.F.Subvariety2 (Siegel2.siegelProof g) (Siegel2.F.coordForm (Siegel2.thetaConstantAtLevel M)) W := by
    refine (hK2 _ _ _ _ _ hHeightDef).1 Y hYX ⟨_, hTauZeroMemY⟩ ?_
    intro f hf f' hf' hff'
    have hd := Siegel2.differentiableOn_coord_form hbase hTauOne.1 hTauOne.2.1 hf
    have hd' := Siegel2.differentiableOn_coord_form hbase hTauOne.1 hTauOne.2.1 hf'
    rcases Siegel2.factor_zero_of_mul_zero hd hd' (fun t ht => hff' _ ⟨t, ht, rfl⟩) with h | h
    · left
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
    · right
      rintro _ ⟨t, ht, rfl⟩
      exact h t ht
  have hWV : W ⊆ V := Siegel2.zariski_closure_subset hV (by
    rintro _ ⟨t, ht, rfl⟩
    exact (hτ _ (hmem t ht)).1)
  obtain ⟨hCastCond, hCastAtPoint⟩ := hCastEq _ _ _ _ _ hHeightDef
  have hprime := ((hK2 _ _ _ _ _ hHeightDef).2 c₀).1 W hWCond ⟨_, hpW, hc₀⟩
  have hCastAtW := hCastAtPoint W c₀ hWCond ⟨_, hpW, hc₀⟩
  set a := Siegel2.F.dim (Siegel2.siegelProof g) (Siegel2.F.coordForm (Siegel2.thetaConstantAtLevel M)) W with ha
  have hAlongDim : Siegel2.HasTranscendenceDegreeAtMost a fun t => Siegel2.valueRatio M c₀ (τ₁ t) := by
    intro j
    have hnot : ¬ Siegel2.F.indepModIdeal (Siegel2.F.hSegment (Siegel2.thetaConstantAtLevel M) c₀ W) j := by
      intro hind
      have := ((hK1 _ _ hprime.1).1 (a + 1)).2 ⟨j, hind⟩
      omega
    simp only [Siegel2.F.indepModIdeal, not_forall] at hnot
    obtain ⟨R, hRCond, hR⟩ := hnot
    refine ⟨R, hR, fun t ht => ?_⟩
    have hx : Siegel2.F.embed2 (Siegel2.thetaConstantAtLevel M) c₀ (τ₁ t) ∈
        Siegel2.F.embed2 (Siegel2.thetaConstantAtLevel M) c₀ '' {x ∈ W | Siegel2.thetaConstantAtLevel M x c₀ ≠ 0} :=
      ⟨τ₁ t, ⟨hYW ⟨t, ht, rfl⟩, hNonzeroOnUnitBall t ht⟩, rfl⟩
    have := (MvPolynomial.mem_vanishingIdeal_iff.1 hRCond) _ hx
    simpa [MvPolynomial.aeval_rename, Siegel2.F.embed2, Siegel2.valueRatio, Function.comp_def] using this
  have hIdealBound := hIdealEstimate _ a hTauOneAux hAlongDim
  obtain ⟨admissibleLevel, hadm₂, hLevelCond, -, hAdmissibleAux2⟩ := (hLBound g (τ 0)).2.2.1 𝔩 hIdealProp
  have hAdmissibleBound := ((hLBound g (τ 0)).2.1 𝔥 hadm).2.2.2.2.2 hRadiusLt3.le
  rw [← hAdmissibleBound] at hAdmissibleAux2
  have hle : Siegel2.hFinMod admissibleLevel (τ 0) ≤ Siegel2.sd (τ 0) + a := by omega
  obtain ⟨hLevelAdmissible, hLevelAux6, -⟩ := (hLBound g (τ 0)).2.1 admissibleLevel hadm₂
  obtain ⟨hS₂, hSetAux6⟩ := (hModular g M 𝒯 hLevelPos).1 admissibleLevel (τ 0) hLevelAdmissible
  have hOneAction : ∀ x : Siegel2.CoordinateFamily g, Siegel2.act2 (1 : Siegel2.SubFamily g).1 x = x := by
    intro x
    rw [(hL2 g).1]
    simpa [Siegel2.intToRat] using ((hL2 g).2.2.1 x).1
  have hWSubset2 : W ⊆ Siegel2.orbitSet (Siegel2.diagonal_equalizer_stable g M) (Siegel2.lieLocus admissibleLevel (τ 0)) := Siegel2.zariski_closure_subset hS₂.1 (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, (Siegel2.diagonal_equalizer_stable g M).one_mem, τ₁ t, ?_, (hOneAction _).symm⟩
    rw [← hLevelAux6]
    exact hLevelCond (hws t ht))
  have hOrbitCond : Siegel2.IsSpecialSet (Siegel2.diagonal_equalizer_stable g M) (Siegel2.orbitSet (Siegel2.diagonal_equalizer_stable g M) (Siegel2.lieLocus admissibleLevel (τ 0))) :=
    ((hHeightSplitAux g M 𝒯 hLevelPos).1 _).2 ⟨admissibleLevel, τ 0, hadm₂, rfl⟩
  have hmono := (hN1 _ _ _ hCastCond).2.2.2.1
  obtain ⟨hPointSpec5, hPointAux5, -⟩ := (hLBound g (τ 0)).2.2.2 hps
  obtain ⟨hO, -⟩ := (hModular g M 𝒯 hLevelPos).1 ⊥ (τ 0) hPointSpec5
  rw [hPointAux5] at hO
  have hSingletonOrbitSubset : Siegel2.orbitSet (Siegel2.diagonal_equalizer_stable g M) {τ 0} ⊆ W := by
    rintro x ⟨γ, hγ, y, rfl, rfl⟩
    rw [← hA.2.2.2.2.2.1 W hWCond.1]
    exact ⟨γ, hγ, τ 0, hpW, rfl⟩
  have hSingletonOrbitNe : Siegel2.orbitSet (Siegel2.diagonal_equalizer_stable g M) {τ 0} ≠ W := by
    intro hOrbitEq
    exact Siegel2.image_ball_uncountable hTauOne
      (((Siegel2.orbit_singleton_countable _ _).mono (hOrbitEq ▸ hYW)))
  have hOneLeDim : 1 ≤ a := by
    have := ((hN1 _ _ _ hCastCond).2.2.2.2 _ hO).2 W hWCond (ssubset_of_subset_of_ne hSingletonOrbitSubset hSingletonOrbitNe)
    omega
  refine ⟨W, hWCond, hpW, hWV, hOneLeDim, fun x hx => ?_⟩
  obtain ⟨hPointHeight, -, -⟩ := (hHeightSplitAux g M 𝒯 hLevelPos).2.2 x hx.1
  obtain ⟨-, hPointBound4, -⟩ := (hHeightSplitAux g M 𝒯 hLevelPos).2.2 (τ 0) hps
  have h1 := hmono _ _ (hPointHeight.2 ⟨hOrbitCond, hWSubset2 hx⟩)
  have h2 : Siegel2.F.dim (Siegel2.siegelProof g) (Siegel2.F.coordForm (Siegel2.thetaConstantAtLevel M)) (Siegel2.pointSpecialClosure M (τ 0)) = Siegel2.sd (τ 0) := hPointBound4
  have h3 : Siegel2.F.dim (Siegel2.siegelProof g) (Siegel2.F.coordForm (Siegel2.thetaConstantAtLevel M)) (Siegel2.orbitSet (Siegel2.diagonal_equalizer_stable g M) (Siegel2.lieLocus admissibleLevel (τ 0))) =
      Siegel2.hFinMod admissibleLevel (τ 0) := hSetAux6
  omega
