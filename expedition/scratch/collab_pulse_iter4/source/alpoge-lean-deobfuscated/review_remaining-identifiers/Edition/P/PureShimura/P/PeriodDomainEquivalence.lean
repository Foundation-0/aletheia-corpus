/- Reading edition
Develops the quadratic-form equivalence relation on the period domain, covering
reflexivity, symmetry, transitivity and invariance under automorphisms. It derives
polynomial distortion bounds for analytic discs and chains, and proves the domain bounds.
-/

import P.PureShimura.A.AnalyticFiberLiftsAndChartGeneration
import P.PureShimura.A.AutomorphismsAndHolomorphicCharts
import P.PureShimura.G.GramFactorContinuityAndBounds
import P.PureShimura.B.BoundedDomainChartGrowth
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.L.LatticeActionImages
import P.MixedShimura.A.AlgebraicGermAndMatrixSpanReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.encodedChartWitness
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt chain_zero_iff chain_succ_iff chain_one_iff)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open PureShimura2.N (isAutomorphismMatrix)
open PureShimura2.L (hgZero2)
variable {D : Datum2} {y y' y'' : Vec2 D.n ℝ} {κ κ' : ℝ} {a a' : SquareMatrix D.n ℝ}

theorem posDef_succ_smul_sub_of_form_le (h : y ∈ D.X) : (D.twistedKillingForm y).PosDef := (L.mem_periods_of_mem_domain h).2
theorem twistedKillingForm_nonneg (h : y ∈ D.X) (x : Vec2 D.n ℝ) : 0 ≤ x ⬝ᵥ D.twistedKillingForm y *ᵥ x :=
  let ⟨_, s0, hs⟩ := FunctionalTranscendence.BoundedDomainChart.exists_pos_quadratic_lower (posDef_succ_smul_sub_of_form_le h); (mul_nonneg s0.le (sq_nonneg _)).trans (hs x)
theorem eqv_refl3 : Eqv D 1 y y := fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩
theorem eqv_symm2 (h : Eqv D κ y y') : Eqv D κ y' y := fun x => (h x).symm
theorem eqv_of_le (m : y ∈ D.X) (m' : y' ∈ D.X) (l : κ ≤ κ') (h : Eqv D κ y y') : Eqv D κ' y y' := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right l (twistedKillingForm_nonneg m x)), (h x).2.trans (mul_le_mul_of_nonneg_right l (twistedKillingForm_nonneg m' x))⟩
theorem eqv_trans2 (k : 0 ≤ κ) (k' : 0 ≤ κ') (h : Eqv D κ y y') (h' : Eqv D κ' y' y'') : Eqv D (κ * κ') y y'' := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 k').trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 k).trans_eq (by ring))⟩
theorem twistedKillingForm_action_invariant (h : isAutomorphismMatrix D a) (y x : Vec2 D.n ℝ) : x ⬝ᵥ D.twistedKillingForm (a *ᵥ y) *ᵥ x = (a⁻¹ *ᵥ x) ⬝ᵥ D.twistedKillingForm y *ᵥ (a⁻¹ *ᵥ x) := by
  rw [EntrywiseAnalyticAt.P.twisted_killing_transpose_conj h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
theorem eqv_automorphism_mulVec (h : isAutomorphismMatrix D a) (e : Eqv D κ y y') : Eqv D κ (a *ᵥ y) (a *ᵥ y') := fun x => by
  rw [twistedKillingForm_action_invariant h, twistedKillingForm_action_invariant h]; exact e _
theorem isAutomorphism_of_mem_congruence {γ : IntGL D.n} (h : γ ∈ D.level2 3) : hasFamilySizeWithAdvice D (hgZero2 ℝ γ) :=
  have k := (((L.canonical_heights_holds3 D 3).1 γ).1 h).1
  ⟨⟨isUnit_det_of_right_inverse (L.cast_integral_matrix_inv_products γ).1, L.cast_matrix_intertwines_ad k⟩, fun y hy => k.2.subset ⟨y, hy, rfl⟩⟩
theorem arithmeticAction_mem_of_terms (γ : D.level2 3) (h : y ∈ D.X) : act2 γ.1 y ∈ D.X := (isAutomorphism_of_mem_congruence γ.2).2 y h
theorem eqv_arithmeticAction (γ : D.level2 3) (e : Eqv D κ y y') : Eqv D κ (act2 γ.1 y) (act2 γ.1 y') := eqv_automorphism_mulVec (isAutomorphism_of_mem_congruence γ.2).1 e
theorem arithmeticAction_mul_apply {n : ℕ} (γ δ : IntGL n) (y : Vec2 n ℝ) : act2 (γ * δ) y = act2 γ (act2 δ y) :=
  (congrArg (· *ᵥ y) (L.cast_integral_matrix_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticAction_one_apply {n : ℕ} (y : Vec2 n ℝ) : act2 1 y = y := (congrArg (· *ᵥ y) L.cast_integral_matrix_one).trans (one_mulVec y)
theorem arithmetic_action_inv_apply2 {n : ℕ} (γ : IntGL n) (y : Vec2 n ℝ) : act2 γ⁻¹ (act2 γ y) = y := by rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]
theorem translateWitt (h : y ∈ D.X) : ∃ a, hasFamilySizeWithAdvice D a ∧ a *ᵥ D.y₀ = y :=
  let ⟨Y, _, _, e⟩ := (L.cayley_param_bijection _ D.L D.y₀ D.mem).2.2.2.2.2.1 y h; ⟨_, L.exp_ad_preserves_domain D Y, e.symm⟩
theorem inv_mulVec_mulVec_cancel (h : isAutomorphismMatrix D a) (x : Vec2 D.n ℝ) : a⁻¹ *ᵥ a *ᵥ x = x ∧ a *ᵥ a⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.1, mul_nonsing_inv _ h.1, one_mulVec, and_self]

theorem abs_dotProduct_le_card_mul2 {n : ℕ} {u v : Vec2 n ℝ} {A B : ℝ} (h : ∀ i, |u i| ≤ A) (h' : ∀ i, |v i| ≤ B) : |u ⬝ᵥ v| ≤ n * (A * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans_eq (by simp))

theorem scale2 (K : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨j + k, fun B h => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hj.le.trans (pow_le_pow_left₀ zero_le_two h j)) (by positivity)

theorem partitionEntropy (D : Datum2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, isAutomorphismMatrix D a → ∀ y ∈ D.X, ∀ i j, |a i j| ≤ K * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖)) := by
  obtain ⟨C, h⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_by_orbit (D := D)
  refine ⟨D.n * C ^ 2, by positivity, fun a ha y m i j => ?_⟩
  obtain ⟨b, hb, rfl⟩ := translateWitt m
  have := abs_dotProduct_le_card_mul2 (fun k => (h (a * b) ⟨det_mul a b ▸ ha.1.mul hb.1.1, L.harm.mul ha.2 hb.1.2⟩ i k).1) fun k => (h b hb.1 k j).2
  rw [← mulVec_mulVec] at this
  exact ((congrArg (fun M : SquareMatrix D.n ℝ => |M i j|) (mul_nonsing_inv_cancel_right b a hb.1.1)).symm.trans_le this).trans_eq (by ring)

theorem low (D : Datum2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D.X, ∀ x, ‖x‖ ^ 2 ≤ K * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.twistedKillingForm y *ᵥ x) := by
  obtain ⟨C, h⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_by_orbit (D := D)
  obtain ⟨s, s0, hs⟩ := FunctionalTranscendence.BoundedDomainChart.exists_pos_quadratic_lower (posDef_succ_smul_sub_of_form_le (D := D) FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem)
  refine ⟨(D.n * C) ^ 2 / s, by positivity, fun y m x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := translateWitt m
  obtain ⟨w, rfl⟩ : ∃ w, b *ᵥ w = x := ⟨_, (inv_mulVec_mulVec_cancel hb.1 x).2⟩
  have := pow_le_pow_left₀ (norm_nonneg (b *ᵥ w)) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
    (abs_dotProduct_le_card_mul2 (fun k => (h b hb.1 i k).1) (norm_le_pi_norm w)).trans (le_abs_self _)) 2
  rw [twistedKillingForm_action_invariant hb.1, (inv_mulVec_mulVec_cancel hb.1 w).1]
  refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hs w) (by positivity)))
  rw [sq_abs]
  field_simp

theorem mul_eq_smul_one_of_reverse (m : y ∈ D.X) (m' : y' ∈ D.X) (h : ad D.L ℝ y *ᵥ y' = 0) : y = y' := by
  have p := L.mem_periods_of_mem_domain m
  obtain ⟨b, hb, e⟩ := (L.hermitianDomain_complexModel_eq_image p).1.subset (L.component_eq_domain m ▸ m')
  have e1 := (L.cayley_eq_iff hb).1 e.symm
  have t : L.twistMatrix D.L y *ᵥ y' = y' := by
    rw [L.twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero]
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at e1
  have e2 := congrArg (L.twistMatrix D.L y *ᵥ ·) e1
  simp only [mulVec_sub, mulVec_add, (L.isAut_involution p.1).monoElt, show L.twistMatrix D.L y *ᵥ b = -b from hb.1, t, L.involution_mulVec_self, L.ad_neg,
    neg_mulVec] at e2
  exact smul_right_injective _ (two_ne_zero' ℝ) (show (2 : ℝ) • y = (2 : ℝ) • y' by linear_combination (norm := module) -e1 - e2)

theorem gram_bound_holds : heightComparison3 := fun D => by
  obtain ⟨K, K0, hK⟩ := low D
  obtain ⟨K', K1, hK'⟩ := partitionEntropy D
  have hBasePointSpec := twistedKillingForm_nonneg (D := D) FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem D.y₀
  obtain ⟨c, hc⟩ := scale2 (K * 4 * (D.y₀ ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ D.y₀)) 3
  obtain ⟨c', hc'⟩ := scale2 (K' * 4) (c + 1)
  refine ⟨c + c', fun y m => ⟨posDef_succ_smul_sub_of_form_le m, fun y' m' => ⟨mul_eq_smul_one_of_reverse m m', fun κ e => ⟨fun γ h => eqv_arithmeticAction ⟨γ, h⟩ e, fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have hOneLeB : 1 ≤ B := one_le_two.trans h1
  have hOneLeBPow := one_le_pow₀ hOneLeB (n := c)
  have n1 : ‖y'‖ ≤ B ^ c := by
    obtain ⟨b, hb, rfl⟩ := translateWitt m'
    have := (e (b *ᵥ D.y₀)).2
    rw [twistedKillingForm_action_invariant hb.1, (inv_mulVec_mulVec_cancel hb.1 _).1] at this
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ ≤ _ := hK y m _
      _ ≤ K * (2 * B) ^ 2 * (B * (D.y₀ ⬝ᵥ D.twistedKillingForm D.y₀ *ᵥ D.y₀)) := by
        gcongr
        · exact twistedKillingForm_nonneg m _
        · linarith
        · exact this.trans (mul_le_mul_of_nonneg_right h2 hBasePointSpec)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ _ := le_self_pow₀ hOneLeBPow two_ne_zero
  have neg_one_zpow_mul_self3 : K' * ((1 + ‖y'‖) * (1 + ‖y‖)) ≤ B ^ (c + c') :=
    calc _ ≤ K' * ((2 * B ^ c) * (2 * B)) := by gcongr <;> linarith
      _ ≤ B ^ c' := le_trans (le_of_eq (by ring)) (hc' B h1)
      _ ≤ _ := pow_le_pow_right₀ hOneLeB (Nat.le_add_left _ _)
  refine ⟨n1.trans (pow_le_pow_right₀ hOneLeB (Nat.le_add_right _ _)), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact (hK' _ (isAutomorphism_of_mem_congruence h).1 y m i j).trans (e' ▸ neg_one_zpow_mul_self3 :)
  · have := hK' _ (isAutomorphism_of_mem_congruence (inv_mem h)).1 y' m' i j
    rw [show hgZero2 ℝ γ⁻¹ *ᵥ y' = y from e' ▸ arithmetic_action_inv_apply2 γ y, mul_comm (1 + ‖y‖)] at this
    exact this.trans neg_one_zpow_mul_self3

theorem chartBound_scale (D : Datum2) : Nonempty (FunctionalTranscendence.ThetaCoordinateChange D) := FunctionalTranscendence.MatrixAnalyticity.ex L.cayley_param_bijection L.lie_domain_chart_structure MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums D

theorem compare_of_coordinate_dependence (c : FunctionalTranscendence.ThetaCoordinateChange D) : ∃ K : ℝ, 0 < K ∧ ∀ v η, K * ‖v - c.cd D.y₀‖ ≤ η → η ≤ 1 / 2 → Eqv D (1 + 2 * η) D.y₀ (c.pt v) := by
  obtain ⟨m, e, -⟩ := c.bij.2 _ FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem
  obtain ⟨s, s0, hs⟩ := FunctionalTranscendence.BoundedDomainChart.exists_pos_quadratic_lower (posDef_succ_smul_sub_of_form_le (D := D) FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem)
  have hAnalytic2 : FunctionalTranscendence.MatrixAnalyticity.AnalyticMatrixAt ℝ (fun v => D.twistedKillingForm (c.pt v)) (c.cd D.y₀) :=
    .neg2 (.mul (.const _) (.add (.const _) (.smul (.exists_lattice_matrix_factorization (.ad D.L (c.hAnalytic2.1 _ m))) 2)))
  obtain ⟨C, C0, h⟩ := (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hAnalytic2 i) : AnalyticAt ℝ
    (fun v i j => D.twistedKillingForm (c.pt v) i j) _).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  refine ⟨D.n ^ 2 * C / s + 1 / δ, by positivity, fun v η h1 h2 x => ?_⟩
  have n := norm_nonneg (v - c.cd D.y₀)
  have n1 : 0 ≤ D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ := by positivity
  have neg_one_zpow_mul_self3 : 0 ≤ 1 / δ * ‖v - c.cd D.y₀‖ := by positivity
  rw [add_mul] at h1
  have h3 := h (y := v) (by
    rw [dist_eq_norm, ← div_lt_one δ0, div_eq_inv_mul, ← one_div]; linarith)
  rw [e] at h3
  have h4 : |x ⬝ᵥ (D.twistedKillingForm (c.pt v) - D.twistedKillingForm D.y₀) *ᵥ x| ≤ _ := abs_dotProduct_le_card_mul2 (norm_le_pi_norm x) fun i => abs_dotProduct_le_card_mul2
    (fun j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h3)) (norm_le_pi_norm x)
  have h5 := h4.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul (show D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ ≤ η by linarith)
    (hs x) (by positivity) (by linarith)))
  rw [sub_mulVec, dotProduct_sub, abs_le] at h5
  have q0 := twistedKillingForm_nonneg (D := D) FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.basePoint_mem x
  have hEtaNonneg : 0 ≤ η := by linarith
  have := mul_nonneg hEtaNonneg q0
  exact ⟨by linarith, by nlinarith [mul_nonneg this (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h5.1 hEtaNonneg]⟩

theorem exists_uniform_eqv_bound_on_ball (D : Datum2) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℂ → Vec2 D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨c⟩ := chartBound_scale D
  obtain ⟨K, K0, h⟩ := compare_of_coordinate_dependence c
  obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  obtain ⟨ρ, hRhoPos, hρ⟩ := c.op.2.2.1.subset_closedBall_lt 0 (c.cd D.y₀)
  refine ⟨K * ρ, by positivity, fun β z R m hAnalytic2 t ht l => ?_⟩
  obtain ⟨a, ha, e⟩ := translateWitt (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := EntrywiseAnalyticAt.P.inv_of_admissible ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (inv_mulVec_mulVec_cancel ha.1 _).1
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((LinearGroup.Ab.biquadratic_eval_difference_bounds c L.cayley_param_bijection L.lie_domain_chart_structure ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends F _).comp (hAnalytic2 u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ) d (fun u hu => by
    beta_reduce; rw [e']; exact hρ (c.bij.2 _ (ha'.2 _ (m hu))).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := eqv_automorphism_mulVec ha.1 (h _ _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) l)
  rwa [e, (c.bij.2 _ (ha'.2 _ (m ht))).2.1, (inv_mulVec_mulVec_cancel ha.1 _).2] at this

theorem comparisonBound_scale : AnalyticDiscDistortionBound := fun D => by
  obtain ⟨K, K0, h⟩ := exists_uniform_eqv_bound_on_ball D
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * K)
  refine ⟨c, fun β z R m hAnalytic2 t ht => ?_⟩
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have hStepNorm : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [hStepNorm] at l hn ⊢
  have hNormWNonneg := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact eqv_refl3
  | succ k ih =>
    have hSuccMulNormLe := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) hNormWNonneg
    have hKMulNormNonneg : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have hRadiusPos : 0 < r := by linarith
    have hOuterRadiusPos : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, hStepNorm]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (hAnalytic2.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ hRadiusPos]; linarith)
    rw [add_sub_cancel_left] at this
    have := eqv_trans2 (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (eqv_of_le (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self hRadiusPos))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div hRadiusPos.ne', div_le_div_iff₀ hRadiusPos r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ hRadiusPos.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]

variable {g : ActionDatum}
theorem analytic_disc_action {a : SubmoduleReindexing g} (ha : a.IsAnalyticDisc) (γ : SubFamily g) : (a.modularAction γ).IsAnalyticDisc :=
  ⟨ha.1, (action_analyticOnNhd γ).comp ha.2.1 ha.2.2, fun _ h => action_mem_domain4 γ (ha.2.2 h)⟩
theorem chain_action {k : ℕ} {a b : SubmoduleReindexing g} (h : RelChain IntegralAdjoints k a b) (γ : SubFamily g) : RelChain IntegralAdjoints k (a.modularAction γ) (b.modularAction γ) :=
  h.map (SubmoduleReindexing.modularAction γ) fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨analytic_disc_action h1 γ, analytic_disc_action h2 γ, h3, h4, fun _ ht => congrArg (act5 γ) (h5 ht)⟩
theorem integralAdjoints_of_eqOn {a b : SubmoduleReindexing g} (ha : a.IsAnalyticDisc) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    IntegralAdjoints a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem cellsFromWires (u : AnalyticDiscDistortionBound) (D : Datum2) : ∃ c : ℕ, ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) (a : SubmoduleReindexing g), a.IsAnalyticDisc → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := (u D).imp fun c h g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqv_of_le (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.hAnalytic2 j).comp ha.2.1 ha.2.2) t b)

theorem selectCoordinateBlock : boundedPrimeChain := fun u _ D => (cellsFromWires u D).imp fun c h g R k a ha => by
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, hLCond, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => chain_zero_iff.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := chain_succ_iff.1 hb
      have r := h1.1
      have hCenterMemHalfBall : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ hCenterMemHalfBall j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) hCenterMemHalfBall, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact eqv_trans2 (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : RelChain IntegralAdjoints (L.length * (k + 1) + 1) a (a.modularAction L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact chain_one_iff.2 (integralAdjoints_of_eqOn ha rfl rfl fun t _ => (action_one7 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (hLCond δ List.mem_cons_self)).trans (chain_action (ih fun x hx => hLCond x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (chain_one_iff.2 (integralAdjoints_of_eqOn (b := a.modularAction (δ.1 * L.prod.1)) (analytic_disc_action (analytic_disc_action ha _) _) rfl rfl fun t ht =>
          (action_mul13 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.mono_of_refl (by gcongr) (integralAdjoints_of_eqOn (analytic_disc_action ha _) rfl rfl fun _ _ => rfl)

end PureShimura2.FinitenessEstimates.encodedChartWitness
