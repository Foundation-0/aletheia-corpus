/- Reading edition
Defines normalized monomial size and records invariance, nonnegativity and card bounds. It
proves polynomial growth and congruence transformation of theta, then assembles two-sided
exponential theta size bounds on profile sets.
-/

import P.PureShimura.L.LojasiewiczHeightComparisons
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.L.LatticeActionImages
import P.PureShimura.D.DomainCayleySurjectivity
set_option autoImplicit false
noncomputable section

namespace PureShimura2.Z.Lower
open Matrix Complex Filter Topology Metric PureShimura2.H
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance blockMinGram domainActionMatrix)
open PureShimura2.EntrywiseAnalyticAt.P (arithmeticAction_mul_apply arithmeticAction_one_apply arithmeticAction_mem_of_terms finite_coord_valuations_below_one)
open Siegel2 (ex NonzeroScalarProportional)
variable {D : Datum2} {κ : Type} [Fintype κ] {𝒯 : Finset (Finset κ)} {u u' : κ → ℂ} {θ : Vec2 D.n ℝ → κ → ℂ}

def productNorm (𝒯 : Finset (Finset κ)) (u : κ → ℂ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖u i‖ / ‖u‖
theorem normalizedSize_proportional_invariant (h : NonzeroScalarProportional u u') : productNorm 𝒯 u' = productNorm 𝒯 u := by
  obtain ⟨s, s0, rfl⟩ := h
  simp only [productNorm, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
theorem normalizedSize_eq_sum_norm_prod : productNorm 𝒯 u = ∑ T ∈ 𝒯, ‖∏ i ∈ T, u i‖ / ‖u‖ ^ T.card := by
  simp only [productNorm, Finset.prod_div_distrib, Finset.prod_const, norm_prod]
theorem normalizedSize_nonneg : 0 ≤ productNorm 𝒯 u := by unfold productNorm; positivity
theorem normalizedSize_le_card : productNorm 𝒯 u ≤ 𝒯.card := (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => (Finset.prod_le_prod₀
  (fun _ _ => by positivity) fun i _ => div_le_one_of_le₀ (norm_le_pi_norm u i) (norm_nonneg _)).trans_eq
    Finset.prod_const_one).trans_eq (nsmul_one _)
theorem exists_poly_growth (h : ∀ i, (fun y => θ y i) ∈ D.polynomialGrowthFunctions) :
    ∃ (B : ℝ) (e : ℕ), 1 ≤ B ∧ ∀ y ∈ D.X, ‖θ y‖ ≤ B * (1 + ‖y‖) ^ e := by
  choose C c h using fun i => (h i).2
  exact ⟨1 + ∑ i, |C i|, ∑ i, c i, le_add_of_nonneg_right (by positivity), fun y hy =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (h i y hy).trans (mul_le_mul (((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))).trans
        (le_add_of_nonneg_left zero_le_one)) (pow_le_pow_right₀ (EntrywiseAnalyticAt.P.one_le_one_add_norm3 y) (Finset.single_le_sum
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity))⟩
theorem exp_neg_le_of_poly_bound {s C B y : ℝ} {e : ℕ} (h : Real.exp (-(C * (1 + y))) ≤ B * (1 + y) ^ e * s) (s0 : 0 ≤ s) (hBNonneg : 0 ≤ B)
    (hyPos : 0 ≤ y) : Real.exp (-((C + e + B) * (1 + y))) ≤ s := by
  refine fin (u := C * (1 + y) + e * y) ?_ s0 hBNonneg hyPos (by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  rw [neg_add, Real.exp_add, Real.exp_neg (e * y), mul_inv_le_iff₀ (Real.exp_pos _), Real.exp_nat_mul, mul_right_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((add_comm _ _).trans_le (Real.add_one_le_exp y)) e) hBNonneg) s0)
theorem normalize_permutation_endpoints {C : ℝ} (C0 : 0 < C) (n : ℕ) : ∃ P : ℝ, ∀ x : ℝ, 0 ≤ x → Real.exp (-(x / C)) * (1 + x) ^ n ≤ P := by
  refine ⟨Real.exp (1 / C) * n.factorial * C ^ n, fun x x0 => ?_⟩
  have := Real.pow_div_factorial_le_exp ((1 + x) / C) (by positivity) n
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), add_div, Real.exp_add] at this
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact this.trans_eq (by ring)
theorem mem_domain_of_mem_profile {a : D.NilpotentConeData} {y : Vec2 D.n ℝ} (h : y ∈ a.set) : y ∈ D.X := let ⟨_, _, _, _, t⟩ := h; t.1
theorem isAut_unipotent_real {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) : IsAut2 D.L D.y₀ γ := (((L.canonical_heights_holds3 D M).1 γ).1 h).1

theorem exists_theta_exponential_decay (a : D.NilpotentConeData) {Θ : (Fin a.m → ℂ) × Vec2 D.n ℂ → κ → ℂ} (h : a.Ext 3 θ 𝒯 Θ)
    (ne : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ C : ℝ, ∀ y ∈ a.set, ∃ s : ℝ, 0 ≤ s ∧ productNorm 𝒯 (θ y) ≤ C * Real.exp (-s) ∧ ‖y‖ ≤ C * (1 + s) := by
  obtain ⟨hAnalyticOnUniv, z, η, hEtaSpec, par⟩ := h
  have cS := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).prod (a.hCompact2.1.image_of_continuousOn
    (((L.bounded_frobenius_prime_holds D).1 _ (mem_connectedComponentIn D.mem)).1.mono a.hCompact2.2))
  obtain ⟨ε, ε0, hε⟩ := cS.exists_forall_le' hAnalyticOnUniv.continuousOn.norm fun p hp => norm_pos_iff.2 (ne p hp)
  choose K hK using fun T : Finset κ => LocallyLipschitzOn.exists_lipschitzOnWith_of_compact cS
    (f := fun p => ∏ i ∈ T, Θ p i) fun p hp =>
      let ⟨K, t, ht, l⟩ := (Finset.analyticAt_fun_prod T fun i _ =>
        analyticAt_pi_iff.1 (hAnalyticOnUniv p hp) i).contDiffAt.exists_lipschitzOnWith
      ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, l⟩
  obtain ⟨A, hAPos, hA⟩ := vertexProduct a
  have K0 : 0 ≤ ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card := by positivity
  have c0 : (0 : ℝ) ≤ 𝒯.card := Nat.cast_nonneg _
  refine ⟨A + 𝒯.card + ∑ T ∈ 𝒯, (K T : ℝ) / ε ^ T.card, ?_⟩
  rintro y ⟨t, t0, x, hx, tr⟩
  refine ⟨‖t‖, norm_nonneg _, ?_, (hA t t0 x hx y tr).2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  rcases isEmpty_or_nonempty (Fin a.m) with _ | _
  · rw [Subsingleton.elim t 0, norm_zero, neg_zero, Real.exp_zero, mul_one]
    exact normalizedSize_le_card.trans (by linarith)
  obtain ⟨j, hj⟩ := Finite.exists_max t
  rw [normalizedSize_proportional_invariant ((par x hx).self_of_nhdsWithin (a.hCompact2.2 hx) _ y (fun j => (neg_lt_zero.2 hEtaSpec).trans_le
    (by simpa using t0 j)) tr), normalizedSize_eq_sum_norm_prod]
  have hExNormLe : ∀ j, ‖ex (I * t j / (2 * (3 : ℕ)))‖ ≤ Real.exp (-t j) := fun j => (norm_ex_imag 3 _).trans_le (Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (t0 j)
    push_cast
    linarith))
  have hExNormBound := (hExNormLe j).trans (Real.exp_le_exp.2 (neg_le_neg ((pi_norm_le_iff_of_nonneg (t0 j)).2 fun i =>
    (Real.norm_of_nonneg (t0 i)).trans_le (hj i))))
  replace hExNormLe := fun j => (hExNormLe j).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))
  generalize hq : (fun j => ex (I * t j / (2 * (3 : ℕ)))) = q
  simp only [congrFun hq] at hExNormLe hExNormBound
  have m : (q, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 hExNormLe), x, hx, rfl⟩
  have m' : (Function.update q j 0, D.co D.y₀ x) ∈ closedBall (0 : Fin a.m → ℂ) 1 ×ˢ (D.co D.y₀ '' a.K) :=
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rcases eq_or_ne i j with rfl | n
      exacts [by simp, by simpa only [Function.update_of_ne n] using hExNormLe i]), x, hx, rfl⟩
  have d : dist q (Function.update q j 0) ≤ ‖q j‖ := (dist_pi_le_iff (norm_nonneg _)).2 fun i => by
    rcases eq_or_ne i j with rfl | n
    exacts [by simp, by simp [Function.update_of_ne n]]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T hT => ?_
  have := (hK T).dist_le_mul _ m _ m'
  rw [z _ m' T hT ⟨j, Function.update_self ..⟩, dist_zero_right, dist_prod_same_right] at this
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (this.trans (mul_le_mul_of_nonneg_left (d.trans hExNormBound) (K T).2)) (pow_pos ε0 _)
    (pow_le_pow_left₀ ε0.le (hε _ m) _)

open MvPolynomial in
theorem theta_size_bound_assembly : ThetaSizeBoundAssembly := by
  intro lo sys D κ _ θ 𝒯 b c
  obtain ⟨k, -, full⟩ := b.full
  obtain ⟨C₁, h₁⟩ := lo D 3 𝒯 (fun T => k * T.1.card) (fun T y => ∏ i ∈ T.1, θ y i) c three_pos
    (fun T => (full _ _).2 ⟨∏ i ∈ T.1, X i, by
      simpa using IsHomogeneous.prod T.1 X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i, fun y _ => by simp⟩)
    fun y hy => let ⟨T, a, n⟩ := b.model.ratIndicator y hy; ⟨⟨T, a⟩, n⟩
  obtain ⟨B, e, hBOne, hB⟩ := exists_poly_growth b.holomorphic
  obtain ⟨𝒞, bounds_pull, cast_val_of_dvd, ext⟩ := b.low
  choose! C hC using fun a ha => (ext a ha).elim fun _ h => exists_theta_exponential_decay a h.1 h.2
  obtain ⟨C₂, h₂⟩ := (bounds_pull.image C).bddAbove
  obtain ⟨C₃, h₃⟩ := sys D c
  obtain ⟨E, hEPos, e1, e2, hEBound⟩ : ∃ E : ℝ, 0 < E ∧ C₁ + (e * Fintype.card κ : ℕ) + B ^ Fintype.card κ ≤ E ∧
      |C₃| * (1 + |C₂|) ≤ E ∧ |C₂| * Real.exp 1 ≤ E := ⟨max 1 (max _ (max _ _)), lt_max_of_lt_left one_pos,
    le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))⟩
  refine ⟨E, hEPos, fun y hy => ⟨(Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right e1 (by positivity)))).trans
    (exp_neg_le_of_poly_bound (s := productNorm 𝒯 (θ y)) ((h₁ y hy).trans ?_) normalizedSize_nonneg (by positivity) (norm_nonneg y)), ?_⟩⟩
  · rw [Finset.sum_coe_sort 𝒯 fun T => ‖∏ i ∈ T, θ y i‖, normalizedSize_eq_sum_norm_prod, Finset.mul_sum, pow_mul, ← mul_pow]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← mul_div_assoc, le_div_iff₀' (pow_pos (norm_pos_iff.2 (b.model.ne y (mem_domain_of_mem_profile hy))) _)]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (hB y (mem_domain_of_mem_profile hy)) _).trans (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le hBOne (one_le_pow₀ (EntrywiseAnalyticAt.P.one_le_one_add_norm3 y))) T.card_le_univ)) (norm_nonneg _)
  obtain ⟨γ, g, a, ha, m⟩ := cast_val_of_dvd y (mem_domain_of_mem_profile hy)
  obtain ⟨s, s0, s1, s2⟩ := hC a ha _ m
  have l := (h₂ ⟨a, ha, rfl⟩).trans (le_abs_self C₂)
  have := h₃ _ (mem_domain_of_mem_profile m) γ⁻¹ (isAut_unipotent_real (inv_mem g))
  rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply] at this
  have hNormDivELe : ‖y‖ / E ≤ 1 + s := (div_le_iff₀' hEPos).2 ((this hy).trans ((mul_le_mul (le_abs_self C₃)
    (show _ ≤ (1 + |C₂|) * (1 + s) by nlinarith [mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ 1 + s)])
      (by positivity) (abs_nonneg _)).trans ((mul_assoc _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_right e2 (by positivity)))))
  rw [normalizedSize_proportional_invariant ((b.sep y (mem_domain_of_mem_profile hy) _ (mem_domain_of_mem_profile m)).2 ⟨γ, g, rfl⟩)] at s1
  refine s1.trans ((mul_le_mul l (Real.exp_le_exp.2 (show -s ≤ 1 + -(‖y‖ / E) by linarith)) (Real.exp_pos _).le
    (abs_nonneg _)).trans ?_)
  rw [Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hEBound (Real.exp_pos _).le

theorem modular_transform {M k : ℕ} (coordForm : ∀ i, D.IsAutomorphicForm M k fun y => θ y i) {γ : IntGL D.n} (g : γ ∈ D.level2 M) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) :
    θ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k • θ y := funext fun i => (coordForm i).2 γ g y hy

theorem normalization_scale (hLocal41 : ThetaRatioExponentialBounds) (cn : ProjectiveThetaImageInvariance) : ThetaDecayBeatsPolynomial := by
  intro D κ _ θ 𝒯 k b coordForm c
  obtain ⟨B, e, hBOne, hB⟩ := exists_poly_growth b.holomorphic
  obtain ⟨𝒞, bounds_pull, cast_val_of_dvd, -⟩ := b.low
  obtain ⟨_, _, hConstantAux, -⟩ := (cn D).2.2.2.2
  choose C C0 hC using hLocal41 D κ θ 𝒯 b
  choose P hP using fun a => normalize_permutation_endpoints (C0 a) ((1 + e * 2) * c)
  obtain ⟨E, hE⟩ := (bounds_pull.image fun a => C a * (2 * B ^ 2) ^ c * P a).bddAbove
  refine ⟨E, fun y hy => ?_⟩
  obtain ⟨γ, g, a, ha, m⟩ := cast_val_of_dvd y hy
  refine ⟨γ, g, le_trans ?_ (hE ⟨a, ha, rfl⟩)⟩
  have x := mem_domain_of_mem_profile m
  have hWeightedNormInvariant : ‖θ y‖ ^ 2 * blockMinGram D y ^ k = ‖θ (act2 γ y)‖ ^ 2 * blockMinGram D (act2 γ y) ^ k := by
    rw [modular_transform coordForm g hy, norm_smul, norm_pow, ← (finite_coord_valuations_below_one cn (isAut_unipotent_real g) hy).2.2]
    ring
  have hValueInvariant : thetaMonomialSum D θ 𝒯 y = thetaMonomialSum D θ 𝒯 (act2 γ y) := (normalizedSize_proportional_invariant ((b.sep y hy _ x).2 ⟨γ, g, rfl⟩)).symm
  rw [hWeightedNormInvariant, hValueInvariant]
  generalize act2 γ y = y at m x
  have hYBound := (hConstantAux y x).1
  have c0 := C0 a
  have hWeightedNormBound : 1 + ‖θ y‖ ^ 2 * blockMinGram D y ^ k ≤ 2 * (B * (1 + ‖y‖) ^ e) ^ 2 := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hBOne (one_le_pow₀ (EntrywiseAnalyticAt.P.one_le_one_add_norm3 y))))
      ((mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hYBound.le (hConstantAux y x).2.1)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hB y x) 2))
  calc _ ≤ C a * Real.exp (-(‖y‖ / C a)) * ((1 + ‖y‖) * (2 * (B * (1 + ‖y‖) ^ e) ^ 2)) ^ c :=
        mul_le_mul (hC a y m).2 (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hWeightedNormBound (by positivity)) c)
          (by positivity) (by positivity)
    _ = C a * (2 * B ^ 2) ^ c * (Real.exp (-(‖y‖ / C a)) * (1 + ‖y‖) ^ ((1 + e * 2) * c)) := by
        generalize 1 + ‖y‖ = w
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hP a _ (norm_nonneg y)) (by positivity)

end PureShimura2.Z.Lower
