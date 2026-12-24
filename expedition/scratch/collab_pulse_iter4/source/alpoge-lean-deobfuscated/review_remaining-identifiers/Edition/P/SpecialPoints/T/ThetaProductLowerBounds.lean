/- Reading edition
Bounds the coefficients of monomial products and shows that nonvanishing projectivized
theta products yield a lower bound 1 ≤ B^(|T|+1) times a theta weight sum, plus supporting
arithmetic estimates.
-/

import P.SpecialPoints.A.AlgebraicFramesAndSpecializationLifts
import P.PureShimura.N.NumberFieldHeightComparison
import P.PureShimura.W.WronskianWeightedBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.Z
open PureShimura2 PureShimura2.Z PureShimura2.H PureShimura2.Z.logT MvPolynomial
open Siegel2.F (AlgNumbers definingIdealOver embed2)
open MixedShimura2.Special2 (projectiveHeight logRootDiscriminant2)
open Module (finrank)
theorem prod_X_coeff_bound {κ ι : Type} [Fintype κ] {R : ℕ} (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (e : ι → κ) {T : Finset ι} (c : T.card ≤ R) :
    productCoeff (A 1 R) (∏ j ∈ T, X (e j) : MvPolynomial κ ℂ) := polynomial_bound_mono2 (AlgebraicHeight.boundedPoly_prod n c fun _ _ => AlgebraicHeight.poly_bound_X (K.P.eq_zero_of_zsmul_eq_zero b) _) (AlgebraicHeight.iterate_le_A_one_of_large b)
theorem prod_projective_coords_ne_zero {κ α : Type} {θ : α → κ → ℂ} {p c} {T : Finset κ} (t : ∏ j ∈ T, θ p j ≠ 0) (n : θ p c ≠ 0) : ∏ j ∈ T, embed2 θ c p j ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j m => div_ne_zero (Finset.prod_ne_zero_iff.1 t j m) n
theorem one_le_pow_mul_theta_weight {D : Datum2} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 T p c} {B : ℝ} (m : T ∈ 𝒯) (n : θ p c ≠ 0)
    (t : ∏ j ∈ T, embed2 θ c p j ≠ 0) (h : ∀ j, ‖embed2 θ c p j‖ ≤ B) (h' : ‖(∏ j ∈ T, embed2 θ c p j)⁻¹‖ ≤ B) :
    1 ≤ B ^ (T.card + 1) * thetaMonomialSum D θ 𝒯 p := by
  have n0 := norm_pos_iff.2 n
  have n1 := n0.trans_le (norm_le_pi_norm _ c)
  have hBNonneg := (norm_nonneg _).trans h'
  have a : ‖θ p‖ ≤ B * ‖θ p c‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (div_le_iff₀ n0).1 ((norm_div _ _).ge.trans (h j))
  have b : ‖∏ j ∈ T, embed2 θ c p j‖ ≤ B ^ T.card * ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖ := by
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with j
    rw [embed2, norm_div, ← mul_div_assoc, div_le_div_iff₀ n0 n1]
    nlinarith [mul_le_mul_of_nonneg_left a (norm_nonneg (θ p j))]
  rw [← norm_one (α := ℂ), ← inv_mul_cancel₀ t, norm_mul, pow_succ', mul_assoc]
  exact mul_le_mul h' (b.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun T => ∏ j ∈ T, ‖θ p j‖ / ‖θ p‖)
    (fun _ _ => by positivity) m) (by positivity))) (norm_nonneg _) hBNonneg
theorem mul_le_pow_mul_of_exponent_bound {h l r : ℝ} {a b c d : ℕ} (hrZeroCond : 0 ≤ r) (h1 : h ≤ a * l) (h2 : l ≤ (d + 2) ^ b * (r + 1)) (e : a + b + 1 ≤ c) :
    h * d ≤ (d + 2) ^ c * (r + 1) := by
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have a1 : (a : ℝ) ≤ (d + 2) ^ a := by exact_mod_cast (Nat.lt_pow_self (by omega)).le
  have := mul_le_mul ((h1.trans (mul_le_mul_of_nonneg_left h2 a.cast_nonneg)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
    (show (d : ℝ) ≤ d + 2 by linarith) d0 (by positivity)
  exact (this.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) e) (by positivity))
theorem cartan_eq_neg_one {x y z G : ℕ} (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + 1 ≤ A 1 G ∧ x * y ≤ A 1 G ∧ x + (y + 1) * (z * z) ≤ A 1 G :=
  ⟨ad_cube_zero_real_cast (by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]), ad_cube_zero_real_cast (by nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]),
    ad_cube_zero_real_cast (by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul b (Nat.mul_le_mul c c)])⟩
theorem nested_iterate_le_integer_log_height {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R i : ℕ} (h : i ≤ 2 ^ R) : F^[25] ((F^[60])^[i] (F^[9] R)) ≤ integerLogHeight (hxPolar F) R := by
  have : 2 ^ R ≤ hxPolar F R := (scale2 (by omega) (by omega)).trans ((A_le_of_ground_relation g (by omega) R).trans (iterate_mono_left (j := 1) g (by omega) R))
  have := @Nat.one_le_two_pow R
  rw [integerLogHeight, ← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  exact (iterate_mono_left g (by omega) R).trans_eq (congrFun (Function.iterate_mul F 99 _) R)
attribute [local irreducible] A
theorem budget (level2 : uniformGeneralTypeBound) (h0 : MixedShimura2.Special2.GlobalSections2) (hCombined3 : ThetaMatrixArithmetic.IntegralScalingHeightBound) : HeightFromDiscriminant := by
  intro hModelBound polynomial_bezout_preparation hHeightBound bounded_equiv_of_indep_specialization hCountingBound hEventualHeightBound plus normalized_theta_chart_bounds union_density_of_piece_bounds D C c F R g hPolynomialInput
  classical
  refine ⟨_, le_rfl, fun y k _ r hi hr => ?_⟩
  obtain ⟨hSizeCondition, sz, -⟩ := hPolynomialInput.sz
  obtain ⟨c₁, n₁⟩ := Function.ne_iff.1 ((first_index_card_le_two_pow_T C).model.ne y hi.1)
  obtain ⟨i, hi', s, I, η, pre, hModelSpec, ind⟩ := hModelBound _ (embed2 (C.θ 3) c₁ y) F^[60] (F^[9] R) (linear_log_le_sq hSizeCondition (iterate_mono_left g (Nat.zero_le 9) R))
    (fun j => IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hi.2.2.2 j c₁⟩ : k)))
    fun n => (A_le_of_ground_relation g (by omega) n).trans (iterate_mono_left (j := 1) g (by omega) n)
  have hCardLeR : Fintype.card (Fin (C.r 3)) ≤ R := (Fintype.card_fin _).trans_le (le_add_self.trans sz)
  have fin := nested_iterate_le_integer_log_height g (hi'.trans (Nat.pow_le_pow_right two_pos hCardLeR))
  have hBaseLeIterate : F^[9] R ≤ (F^[60])^[i] (F^[9] R) := Function.id_le_iterate_of_id_le (iterate_mono_left g (Nat.zero_le 60)) i _
  rw [Function.iterate_succ_apply'] at ind
  generalize (F^[60])^[i] (F^[9] R) = Y at pre ind fin hBaseLeIterate
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ j, F^[j] Y = G j := ⟨_, fun _ => rfl⟩
  have up : ∀ {i j}, i ≤ j → G i ≤ G j := fun h => by rw [← hG, ← hG]; exact iterate_mono_left g h Y
  have st : ∀ t {k} j {l}, k ≤ 9 * t → t + j ≤ l → A k (G j) ≤ G l := fun t k j l h h' =>
    le_trans (by rw [← hG, ← hG]; exact ack_iterate_le_growth_iterate g t j Y h) (up h')
  have hYEqGZero : Y = G 0 := hG 0
  have hIterateNineGFour : F^[9] (G 4) = G 13 := by rw [← hG, ← hG]; exact (Function.iterate_add_apply F 9 4 Y).symm
  rw [hG] at ind fin
  rw [hYEqGZero] at pre hBaseLeIterate
  have hRLeG : ∀ j, R ≤ G j := fun j => (iterate_mono_left g (Nat.zero_le 9) R).trans (hBaseLeIterate.trans (up j.zero_le))
  have bG := fun j => linear_log_le_sq hSizeCondition (hRLeG j)
  have cr := fun j => hCardLeR.trans (hRLeG j)
  obtain ⟨_, _, _, l1, -⟩ := hPolynomialInput.fin 1 one_pos
  have hThetaChartBound := is_type_invariant_mono (normalized_theta_chart_bounds D C _ _ _ _ (bG 0) (l1.mono ((g.mono ((cartan_eq_neg_one le_rfl (Nat.zero_le R) le_rfl).1.trans (A_le_of_ground_relation g (by omega) R))).trans
    ((iterate_mono_left (j := 2) g (by omega) R).trans hBaseLeIterate))) c₁).1 (st 1 0 (by omega) le_rfl)
  replace pre := pre.mono (st 1 0 (by omega) le_rfl)
  obtain ⟨p₀, hp₀, n₀, rfl⟩ := hThetaChartBound _ _ _ _ (bounded_equiv_of_indep_specialization s _ η I _ (bG 1) (cr 1) pre _ hModelSpec (indep_anti ind (st 1 1 le_rfl (by omega)))) ⟨y, hi.1, n₁, rfl⟩
  obtain ⟨T, hT, t0⟩ := (first_index_card_le_two_pow_T C).model.ratIndicator p₀ hp₀
  have hCardTLeR := T.card_le_univ.trans hCardLeR
  obtain ⟨τ, hTauCondition, hTauSpec⟩ := hCountingBound s _ _ _ _ (bG 2) (Fintype.card_sum.trans_le ((cartan_eq_neg_one (cr 0) (Nat.zero_le _) le_rfl).1.trans (st 1 0 (by omega) (by omega))))
    ((pre.inv2 polynomial_bezout_preparation (bG 1) (cr 1) (P := fun _ : Unit => ∏ j ∈ T, X j) fun _ => ⟨polynomial_bound_mono2 (prod_X_coeff_bound (bG 0) (cr 0) id (hCardTLeR.trans (hRLeG 0)))
      (st 1 0 (by omega) le_rfl), by simpa only [map_prod, eval_X] using prod_projective_coords_ne_zero t0 n₀⟩).mono (st 1 1 (by omega) le_rfl))
  obtain ⟨p', hp', n', e'⟩ := (K.everyAtom.exists_int_lift_of_reduction _ _ _ (bG 1) (cr 1) hThetaChartBound).2.2 τ (fun z a => hTauCondition z (mem_algebraic_numbers_of_bound a)) _ ⟨p₀, hp₀, n₀, rfl⟩
  have hProdEqTauProd : ∏ j ∈ T, embed2 (C.θ 3) c₁ p' j = τ (∏ j ∈ T, embed2 (C.θ 3) c₁ p₀ j) := by rw [e', map_prod]; rfl
  have low := one_le_pow_mul_theta_weight hT n' (hProdEqTauProd.trans_ne ((map_ne_zero τ).2 (prod_projective_coords_ne_zero t0 n₀))) (B := A 1 (G 2)) (fun j => by rw [e']; exact hTauSpec (.inl j)) (by
    rw [hProdEqTauProd, ← map_inv₀]; simpa only [Sum.elim_inr, map_prod (eval _), eval_X] using hTauSpec (.inr ()))
  obtain ⟨γ, hγ, hGammaRelation⟩ := (hPolynomialInput.con p' hp').2
  have pr := theta_proportional_under_congruence (first_index_card_le_two_pow_T C) hγ hp'
  have e1 : definingIdealOver AlgNumbers (embed2 (C.θ 3) c₁ (act2 γ p')) = definingIdealOver AlgNumbers (embed2 (C.θ 3) c₁ p₀) := by
    rw [show embed2 (C.θ 3) c₁ (act2 γ p') = embed2 (C.θ 3) c₁ p' from funext (ratio_eq_of_proportional2 pr c₁), e', vanishing_ideal_eq_of_aut_fixing_alg τ hTauCondition]
  have x1 : A 1 (G 2) ^ (T.card + 1) * R ≤ G 3 := ((cartan_eq_neg_one (scale2 (b := A 1 (G 2)) le_self_add (Nat.add_le_add ((hCardTLeR.trans (hRLeG 2)).trans (le_ack_iterate2 1 _))
    (by omega))) ((hRLeG 2).trans ((le_ack_iterate2 1 _).trans (le_ack_iterate2 1 _))) le_rfl).2.1.trans_eq (by rw [A_apply_A, A_apply_A])).trans (st 1 2 (by omega) le_rfl)
  obtain ⟨p, hp, p1, e2, M, a, 𝒜, c₀, hBlockCoordinate, p0, hDecompData⟩ := plus D C c F R g hPolynomialInput _ (action_mem_domain2 hγ hp') c₁ s (G 3) I ((ne_zero_iff_of_proportional3 pr c₁).2 n') (by
    refine le_trans ?_ (Nat.cast_le.2 x1)
    push_cast
    exact (le_mul_of_one_le_left (norm_nonneg _) low).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hGammaRelation (by positivity))))
    (pre.of_dist_le2 e1).right_independent_of_basis_change
  replace hBlockCoordinate := hBlockCoordinate.mono hBaseLeIterate
  replace pre := pre.of_dist_le2 (e2.trans e1)
  obtain ⟨L, hLevelSpec⟩ := hBlockCoordinate.lv
  have hBlockEqEmbedding := fun x => PureShimura2.Z.Place2.combinedCoords_level_three (c₀ := c₀) hLevelSpec c₁ x
  have hBlockCompEqEmbedding : (etaOfScale C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = embed2 (C.θ 3) c₁ p ∘ I := congrArg (· ∘ I) (hBlockEqEmbedding p)
  have pm : FrameReduction (G 2) (etaOfScale C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
    rw [FrameReduction, hBlockCompEqEmbedding]
    exact ⟨pre.1, fun j => (polynomial_bezout_preparation s _ _ I _ (bG 1) (cr 1) pre _ (isAlgebraicOverCoords_mono4 ((normalized_theta_chart_bounds D C _ _ _ _ (bG 0) hBlockCoordinate c₁).2 p hp p1 c₀ j)
      (st 1 0 (by omega) le_rfl))).mono (st 1 1 (by omega) le_rfl)⟩
  have z := hBlockCoordinate.sz.1
  have hCardSumLeGOne : Fintype.card (Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3)) ≤ G 1 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (cartan_eq_neg_one (by omega) (by omega) (by omega)).2.2.trans (st 1 0 (by omega) le_rfl)
  obtain ⟨T', hT', t1⟩ := (PureShimura2.Z.Place2.base_of_canonical L C).model.ratIndicator p hp
  obtain ⟨y', hYAuxCondition, y2, hYAuxSpec⟩ := pm.ext polynomial_bezout_preparation (bG 2) (hCardSumLeGOne.trans (up (by omega))) (P := fun _ : Unit => ∏ j ∈ T', X (.inl j)) (fun _ =>
    ⟨polynomial_bound_mono2 (prod_X_coeff_bound (bG 1) hCardSumLeGOne _ ((card_finset_fin_le T').trans (le_trans (by omega) (up (Nat.zero_le 1))))) (st 1 1 (by omega) le_rfl), by
      rw [map_prod]; simp only [eval_X]; exact prod_projective_coords_ne_zero t1 p0⟩) hHeightBound (K.P.eq_zero_of_zsmul_eq_zero (bG 2) (k := 1)) (fun j => .inr (0, c₁, j)) (I' := I) rfl
    (x := embed2 (C.θ 3) c₁ y) (by rw [hBlockEqEmbedding, combinedVector, e2.trans e1]; exact hModelSpec) (indep_anti ind (st 1 2 (by omega) (by omega)))
  obtain ⟨x, hx, x0, rfl⟩ := (level2 D C M _ 𝒜 c₀ L p hp p0).1 y' hYAuxCondition ⟨T', hT', by simpa only [map_prod, eval_X] using hYAuxSpec ()⟩
  have hEmbeddingEq := (hBlockEqEmbedding x).symm.trans y2
  obtain ⟨k', _, hKAuxCondition, hKAuxRelation, hKAuxSpec⟩ := union_density_of_piece_bounds D C _ M a 𝒜 (bG 20) (hBlockCoordinate.mono (up (by omega))) y k r hi hr x hx (proportional_of_div_eq n₁ (fun u => one_ne_zero
    ((div_self n₁).symm.trans ((congrFun hEmbeddingEq c₁).symm.trans (by rw [embed2, u, div_zero])))) (congrFun hEmbeddingEq)) c₀
  have hrZeroCond : 0 ≤ r := by simpa using hr ∅ (by simp)
  obtain ⟨h, Ξ, m, l, e, B, b, hDecompData⟩ := hDecompData
  have key := hEventualHeightBound s _ _ _ _ (bG 13) (hCardSumLeGOne.trans (up (by omega))) (pm.mono (up (by omega)))
    _ (fun j => .inr (0, c₁, j)) k' (fun j => ⟨_, hKAuxCondition j⟩) (cr 13) (fun b => ⟨I b, rfl⟩) ⟨c₁, (congrFun (hBlockEqEmbedding p) c₁).trans (div_self p1)⟩
    ⟨h, Ξ, m, l, e, B, b.trans ((g.mono.iterate 9 ((le_self_add.trans (cartan_eq_neg_one (hRLeG 3) le_rfl le_rfl).1).trans
      (st 1 3 (by omega) le_rfl))).trans_eq hIterateNineGFour), hDecompData⟩ hYAuxCondition (indep_iff_indep_complex_coe.2 (by
        rw [← y2] at ind; exact indep_anti ind (st 8 13 (by omega) (by omega)))) fun z a => hKAuxRelation z (algebraic_bound_mono a (st 7 13 (by omega) le_rfl))
  exact PureShimura2.Z.SizeAtMost2.exists_integral_monic_minpoly_lift h0 hCombined3 hi n₁ (by positivity) (mul_le_pow_mul_of_exponent_bound hrZeroCond ((congrArg projectiveHeight y2).ge.trans key) hKAuxSpec
    (((cartan_eq_neg_one (st 8 13 (l := 24) (by omega) (by omega)) (st 4 20 (by omega) le_rfl) le_rfl).1.trans (st 1 24 (by omega) le_rfl)).trans fin))
end PureShimuraBounds2.Z
