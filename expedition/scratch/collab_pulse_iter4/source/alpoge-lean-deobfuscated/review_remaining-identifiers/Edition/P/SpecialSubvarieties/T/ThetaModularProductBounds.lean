/- Reading edition
Combines Siegel domain estimates, Petersson-weight invariance, and exponential decay
against polynomial growth to show products of theta monomials with modular form powers are
homogeneous theta quotients.
-/

import P.SpecialSubvarieties.T.ThetaReductionSubstatements

set_option autoImplicit false

noncomputable section
namespace Siegel4.ThetaModularProducts
open Matrix Complex
open Siegel2 hiding IsForm2 forms2
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w M k : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → CoordinateFamily g → CoordinateFamily g} {j : G → CoordinateFamily g → ℂ} {G₀ : Subgroup G}
  {𝒯 : Finset (Finset (LayeredIndex g M))} {f : CoordinateFamily g → ℂ}

structure PointCountHypotheses : Prop where
  l1 : coefficientNorm2
  routing_lower_bound : GramDeterminantBounds
  hBlock5 : BlockLieProducts
  metricBounds : placesFour
  hReduced18 : ReductionTheoryFacts
  a2 : SecondAuxIndex
  st : ModularAndThetaFormPowerComparison
  finiteTranslates2 : FiniteTranslatesMeetingReducedSet
  ac : BoundedThetaActionMatrices

theorem arithmeticAction_mul_apply (routing_lower_bound : GramDeterminantBounds) (γ δ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) := by
  obtain ⟨a1, a2, -, hAction11⟩ := routing_lower_bound g
  rw [a1, a1, a1, ← ((hAction11 _ (a2 δ).1).2 τ h).2.2 _ (a2 γ).1]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

theorem action_inv_action2 (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 γ⁻¹.1 (act2 γ.1 τ) = τ := by
  rw [← arithmeticAction_mul_apply routing_lower_bound _ _ h, inv_mul_cancel, (routing_lower_bound g).1]
  refine Eq.trans ?_ ((routing_lower_bound g).2.2.1 τ).1
  congr 1
  exact Matrix.map_one _ Int.cast_zero Int.cast_one

theorem action_mem_and_transforms (ac : BoundedThetaActionMatrices) (γ : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 γ.1 τ ∈ siegelProof g ∧
    hcLe2 (act2 γ.1 τ) = graphPoint γ * hcLe2 τ * (graphPoint γ)⁻¹ ∧ ‖(den γ.1 τ).det‖ ^ 2 * ((act2 γ.1 τ).map im).det = (τ.map im).det := by
  obtain ⟨a1, a2, -, hAction11⟩ := ac g
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, -⟩ := (hAction11 _ (a2 γ)).2.2 τ h
  rw [(a1 γ τ).1] at b1 b2 first_index_card_le_two_pow_T
  rw [(a1 γ τ).2] at first_index_card_le_two_pow_T
  exact ⟨b1, b2, first_index_card_le_two_pow_T⟩

theorem trace_sandwich_le_sq {n : Type} [Fintype n] (P Q : Matrix n n ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : Matrix n n ℝ) (x : ℝ),
    (∀ p q, |Y p q| ≤ x) → ((P * Y * Q)ᵀ * (P * Y * Q)).trace ≤ K * x ^ 2 := by
  refine ⟨∑ q, ∑ p, (∑ t, ∑ s, |P p s| * |Q t q|) ^ 2, by positivity, fun Y x h => ?_⟩
  simp only [trace, diag_apply, Matrix.mul_apply (M := (P * Y * Q)ᵀ), transpose_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun p _ => ?_
  rw [← sq, ← mul_pow, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_))
  rw [abs_mul, abs_mul, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (h s t) (by positivity)

theorem exp_decay_mul_poly_bounded {δ : ℝ} (h : 0 < δ) (n : ℕ) : ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-(δ * t)) * (1 + t) ^ n ≤ K := by
  refine ⟨n.factorial * Real.exp δ / δ ^ n, fun t ht => ?_⟩
  have := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) n
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at this
  rw [le_div_iff₀ (by positivity), Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem siegel_domain_bounds (metricBounds : placesFour) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 < B ∧ ∀ ρ : CoordinateFamily g, IsReduced3 c ρ → 0 ≤ imaginaryTrace ρ ∧
    (∀ p q, |hcLe2 ρ p q| ≤ B * (1 + imaginaryTrace ρ)) ∧ 1 ≤ B * (ρ.map im).det ∧ (ρ.map im).det ≤ B * (1 + imaginaryTrace ρ) ^ g := by
  obtain ⟨c', h', h⟩ := metricBounds g c hc
  have hcInvPos := inv_pos.2 hc
  have hcPrimeInvPos := inv_pos.2 h'
  have p1 : (0 : ℝ) ≤ g.factorial * c'⁻¹ ^ g := by positivity
  have p2 : (0 : ℝ) ≤ g.factorial * c⁻¹ ^ g := by positivity
  refine ⟨c⁻¹ + c'⁻¹ + g.factorial * c'⁻¹ ^ g + g.factorial * c⁻¹ ^ g, by linarith, fun ρ r => ?_⟩
  have hImNonneg : ∀ i, 0 ≤ (ρ i i).im := fun i => hc.le.trans (r.2.1 i)
  have t0 : 0 ≤ imaginaryTrace ρ := Finset.sum_nonneg fun i _ => hImNonneg i
  have b1 : ∀ p q, |(ρ p q).im| ≤ c⁻¹ * (1 + imaginaryTrace ρ) := fun p q => by
    rw [le_inv_mul_iff₀ hc]
    linarith [r.2.2.1 p q, show (ρ p p).im ≤ imaginaryTrace ρ from
      Finset.single_le_sum (f := fun i => (ρ i i).im) (fun i _ => hImNonneg i) (Finset.mem_univ p)]
  have b2 : ∀ p q, |(hcLe2 ρ + empty2 (ρ.map im)) p q| ≤ c'⁻¹ := fun p q => by
    rw [← mul_one c'⁻¹, le_inv_mul_iff₀ h']
    exact (h ρ r).2 p q
  have d0 : 0 < (ρ.map im).det := r.1.2.det_pos
  refine ⟨t0, fun p q => ?_, ?_, ?_⟩
  · have first_index_card_le_two_pow_T : |empty2 (ρ.map im) p q| ≤ c⁻¹ * (1 + imaginaryTrace ρ) := by
      have : 0 ≤ c⁻¹ * (1 + imaginaryTrace ρ) := by positivity
      rcases p with p | p <;> rcases q with q | q <;> simp [empty2, b1, this]
    have hAbsSub := abs_sub ((hcLe2 ρ + empty2 (ρ.map im)) p q) (empty2 (ρ.map im) p q)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at hAbsSub
    nlinarith [b2 p q]
  · have := Matrix.det_le (A := (ρ.map im)⁻¹) (abv := AbsoluteValue.abs) (x := c'⁻¹) fun p q => by
      simpa [hcLe2, empty2] using b2 (.inr p) (.inl q)
    rw [det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply, abs_of_pos (inv_pos.2 d0), Fintype.card_fin,
      nsmul_eq_mul, inv_le_iff_one_le_mul₀ d0] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) d0.le)
  · have := Matrix.det_le (A := ρ.map im) (abv := AbsoluteValue.abs) b1
    rw [AbsoluteValue.abs_apply, abs_of_pos d0, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem petersson_weight_invariant (d : ActionCompatibilityData 𝔥 a j w) (γ : G) {τ : CoordinateFamily g} (t : τ ∈ domain2 𝔥) (x : ℂ) :
    ‖j γ τ ^ k * x‖ ^ 2 * ((a γ τ).map im).det ^ (w * k) = ‖x‖ ^ 2 * (τ.map im).det ^ (w * k) := by
  rw [pow_mul, pow_mul, ← d.wittVariables γ τ t, norm_mul, norm_pow]
  ring

theorem petersson_bound_on_translate (H : PointCountHypotheses) (S : HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯) (hf : IsForm2 𝔥 a j w G₀ k f) {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ τ ∈ domain2 𝔥, ∀ γ : SubFamily g, IsReduced3 c (act2 γ.1 τ) →
      ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + imaginaryTrace (act2 γ.1 τ)) ^ n := by
  obtain ⟨τ₀, t₀, Y, hY, y2⟩ := S.chartData2.ne
  obtain ⟨n1, hn1, -⟩ := (H.hBlock5 g τ₀).2.1 𝔥 ⟨t₀, S.chartData2.sp, (((H.l1 g).1 τ₀ t₀).2.2.2.2 Y).1 y2 ▸ hY⟩
  have fin := H.finiteTranslates2 g c 𝔥 τ₀ hc n1
  rw [← hn1] at fin
  haveI := (H.a2 g M 𝒯 S.grading_rep).2.2.1
  obtain ⟨C, n, hC⟩ := hf.tagCoordMap
  obtain ⟨B, hBPos, hB⟩ := siegel_domain_bounds (g := g) H.metricBounds hc
  choose K K0 hK using fun γ : SubFamily g => trace_sandwich_le_sq (graphPoint γ⁻¹) (graphPoint γ⁻¹)⁻¹
  let φ : SubFamily g → Set (CoordinateFamily g) × (SubFamily g ⧸ diagonal_equalizer_stable g M) := fun γ => (act2 γ.1 '' domain2 𝔥, γ)
  obtain ⟨L, hL⟩ := ((fin.prod Set.finite_univ).image fun x => K (Function.invFun φ x)).bddAbove
  refine ⟨|C| * (1 + |L| * B ^ 2) ^ n, 2 * n, by positivity, fun τ t γ r => ?_⟩
  have kl := (hL ⟨φ γ, ⟨⟨⟨γ, rfl⟩, _, ⟨τ, t, rfl⟩, r⟩, trivial⟩, rfl⟩).trans (le_abs_self L)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (Function.invFun_eq (f := φ) ⟨γ, rfl⟩)
  dsimp only at kl
  generalize Function.invFun φ (φ γ) = β at kl e1 e2
  obtain ⟨σ, s, e⟩ : act2 γ.1 τ ∈ act2 β.1 '' domain2 𝔥 := e1.superset ⟨τ, t, rfl⟩
  have hConj10 : act2 β⁻¹.1 (act2 γ.1 τ) = σ := by rw [← e, action_inv_action2 H.routing_lower_bound β s.1]
  obtain ⟨γ', m, x⟩ := S.sep _ (QuotientGroup.eq.1 e2) τ t (by rwa [arithmeticAction_mul_apply H.routing_lower_bound _ _ t.1, hConj10])
  have hActEq : a γ' τ = σ := by rw [(x τ t).1, arithmeticAction_mul_apply H.routing_lower_bound _ _ t.1, hConj10]
  obtain ⟨t0, b1, -⟩ := hB _ r
  have b2 := hK β _ _ b1
  rw [← (action_mem_and_transforms H.ac β⁻¹ r.1).2.1, hConj10] at b2
  have hTraceNonneg : 0 ≤ ((hcLe2 σ)ᵀ * hcLe2 σ).trace := Finset.sum_nonneg fun p _ =>
    Finset.sum_nonneg (s := Finset.univ) fun q _ => mul_self_nonneg (hcLe2 σ q p)
  rw [← petersson_weight_invariant S.chartData2 γ' t, ← hf.inv γ' m τ t, hActEq, pow_mul _ 2, mul_assoc, ← mul_pow]
  refine (hC σ s _ ((((H.l1 g).1 σ s.1).2.2.2.2 _).2 rfl)).trans
    (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by linarith) ?_ n) (by positivity) (abs_nonneg C))
  nlinarith [mul_le_mul_of_nonneg_right kl (sq_nonneg (B * (1 + imaginaryTrace (act2 γ.1 τ))))]

theorem intermediate_bounds_of_final_bound (H : PointCountHypotheses) (S : HasLocalProductExpansion 𝔥 a j w G₀ M 𝒯) (hf : IsForm2 𝔥 a j w G₀ k f) : ∃ (C δ : ℝ) (n : ℕ), 0 ≤ C ∧ 0 < δ ∧
    ∀ τ ∈ domain2 𝔥, ∃ t : ℝ, 0 ≤ t ∧ ‖f τ‖ ^ 2 ≤ C * (1 + t) ^ n * ‖thetaConstantAtLevel M τ‖ ^ (4 * (w * k)) ∧
      (∀ T ∈ 𝒯, ‖ratIndicator M T τ‖ ≤ C * Real.exp (-(δ * t)) * ‖thetaConstantAtLevel M τ‖ ^ 4 ^ g) ∧
      ‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det ≤ C * (1 + t) ^ g := by
  obtain ⟨M0, -, c₁, c, η, hc, cc, -, red, -, bs⟩ := id S.grading_rep
  obtain ⟨C, n, C0, hC⟩ := petersson_bound_on_translate H S hf hc
  obtain ⟨B, hBPos, hB⟩ := siegel_domain_bounds (g := g) H.metricBounds hc
  obtain ⟨D, δ, δ0, hD⟩ := bs.decay
  have p1 : 0 ≤ C * (B / δ ^ 4) ^ (w * k) := by positivity
  have p2 : 0 ≤ |D| / δ ^ 4 ^ g := by positivity
  have hTermNonneg : 0 ≤ |D| ^ 4 * B := by positivity
  refine ⟨C * (B / δ ^ 4) ^ (w * k) + |D| / δ ^ 4 ^ g + |D| ^ 4 * B, δ, n, by linarith, δ0, fun τ t => ?_⟩
  obtain ⟨γ, r⟩ := red τ t.1
  replace r := (H.hReduced18 g).2.1 _ _ _ hc cc r
  obtain ⟨t0, -, b1, b2⟩ := hB _ r
  obtain ⟨⟨i, d1⟩, d2, d3⟩ := hD _ r
  have d0 : 0 < (τ.map im).det := t.1.2.det_pos
  have hDetPos : 0 < ((act2 γ.1 τ).map im).det := r.1.2.det_pos
  have e : ‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det = ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ 4 * ((act2 γ.1 τ).map im).det := by
    rw [← (action_mem_and_transforms H.ac γ t.1).2.2, pow_mul ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ 2 2, (H.a2 g M 𝒯 S.grading_rep).2.2.2.2.2.2.1 γ τ t.1]
    ring
  refine ⟨_, t0, ?_, fun T hT => ?_, ?_⟩
  · have l1 : 1 ≤ B / δ ^ 4 * (‖thetaConstantAtLevel M τ‖ ^ 4 * (τ.map im).det) := by
      rw [e, div_mul_eq_mul_div, one_le_div (by positivity), mul_left_comm]
      exact (pow_le_pow_left₀ δ0.le (d1.trans (norm_le_pi_norm _ i)) 4).trans
        (le_mul_of_one_le_right (by positivity) b1)
    refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos d0 (w * k))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C * (B / δ ^ 4) ^ (w * k) ≤ _ by linarith) (by positivity)) (by positivity))
    refine ((hC τ t γ r).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l1 (n := w * k)))).trans_eq ?_
    rw [mul_pow, mul_pow, pow_mul _ 4]
    ring
  · obtain ⟨π, ζ, z, tt, hMono⟩ := bs.mono γ
    obtain ⟨s, -, hs⟩ := hMono τ t.1
    have hNormScale : ∀ i, ‖thetaConstantAtLevel M (act2 γ.1 τ) (π i)‖ = ‖s‖ * ‖thetaConstantAtLevel M τ i‖ := fun i => by
      rw [hs, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z i) (by positivity), mul_one]
    have hProdBound := d3 _ (tt T hT)
    simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hNormScale, Finset.prod_mul_distrib, Finset.prod_const,
      bs.card T hT] at hProdBound
    have hDeltaLe : δ ≤ ‖s‖ * ‖thetaConstantAtLevel M τ‖ := by
      obtain ⟨i, rfl⟩ := π.surjective i
      exact (d1.trans_eq (hNormScale i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (norm_nonneg s))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show |D| / δ ^ 4 ^ g ≤ _ by linarith) (Real.exp_pos _).le) (by positivity))
    rw [ratIndicator, norm_prod, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ δ0.le hDeltaLe _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
    rw [mul_pow, ← mul_assoc, mul_comm _ (‖s‖ ^ _)]
    exact mul_le_mul_of_nonneg_right (hProdBound.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le))
      (by positivity)
  · rw [e]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (abs_nonneg D)).2 fun i =>
      (d2 i).trans (le_abs_self D)) 4) b2 hDetPos.le (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem isHomogeneous_prod_vars (l : GradingRep g M 𝒯) {T : Finset (LayeredIndex g M)} (hT : T ∈ 𝒯) :
    (∏ i ∈ T, MvPolynomial.X i : MvPolynomial (LayeredIndex g M) ℂ).IsHomogeneous (4 ^ g) := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := l
  simpa [bs.card T hT] using MvPolynomial.IsHomogeneous.prod T (fun i => MvPolynomial.X i) (fun _ => 1)
    fun i _ => MvPolynomial.isHomogeneous_X ℂ i

theorem thetaModularProducts_of_hypotheses (H : PointCountHypotheses) : ThetaModularProducts := by
  rintro g 𝔥 G _ a j w G₀ M 𝒯 S f ⟨k, hf⟩ T hT
  obtain ⟨e, e0, -, st⟩ := H.st g M 𝒯 S.grading_rep
  obtain ⟨-, -, -, nz, -, -, -, hLast⟩ := H.a2 g M 𝒯 S.grading_rep
  have ch : IsBoundedThetaForm M (4 ^ g) (ratIndicator M T) := by
    convert hLast _ _ (isHomogeneous_prod_vars S.grading_rep hT) using 1
    funext τ
    simp [ratIndicator]
  refine ⟨2 * e, 4 ^ g + 4 * (w * k) * e, by omega, (ch.holomorphic.mono fun τ t => t.1).mul (hf.holo.pow _),
    fun τ t τ' t' s hs => ?_, ?_⟩
  · obtain ⟨-, -, _, _, _, -, -, -, -, -, bs⟩ := S.grading_rep
    obtain ⟨δ, m, rfl⟩ := bs.sep τ t.1 τ' t'.1 ⟨s, fun z => nz τ' t'.1 (by rw [hs, z, zero_smul]), hs⟩
    obtain ⟨γ, u, x⟩ := S.sep δ m τ t t'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (nz τ t.1)
    have e1 := (st 1 _ (MvPolynomial.isHomogeneous_X ℂ i)).inv δ m τ t.1
    simp only [MvPolynomial.eval_X, hs, Pi.smul_apply, smul_eq_mul, mul_pow, mul_one] at e1
    have e2 := mul_right_cancel₀ (pow_ne_zero _ hi) e1
    have hConj10 : (j γ τ ^ k) ^ (2 * e) = s ^ (4 * (w * k) * e) :=
      calc _ = (j γ τ ^ 2) ^ (k * e) := by ring
        _ = (s ^ (2 * e)) ^ (2 * w * k) := by rw [(x τ t).2, e2]; ring
        _ = _ := by ring
    rw [ch.inv τ t.1 _ t'.1 s hs, ← (x τ t).1, hf.inv γ u τ t, mul_pow, hConj10]
    ring
  · obtain ⟨C, δ, n, C0, δ0, h⟩ := intermediate_bounds_of_final_bound H S hf
    obtain ⟨K, hK⟩ := exp_decay_mul_poly_bounded δ0 (n * e)
    refine ⟨C * C ^ e * K, fun τ t => ?_⟩
    obtain ⟨x, x0, h1, h2, -⟩ := h τ t
    rw [norm_mul, norm_pow, pow_mul]
    refine (mul_le_mul (h2 T hT) (pow_le_pow_left₀ (by positivity) h1 e) (by positivity) (by positivity)).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK x x0)
        (show 0 ≤ C * C ^ e by positivity)) (by positivity)))
    generalize 4 ^ g = q
    generalize 1 + x = z
    ring

end Siegel4.ThetaModularProducts
