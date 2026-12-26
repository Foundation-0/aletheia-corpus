/- Reading edition
Uses a maximum-principle bound on the closed upper half-plane, polynomial growth of
twisted evaluations and congruence invariance of the normalized norm to bound forms
uniformly on reduction domains.
-/

import P.PureShimura.U.UnipotentFlowFactorAnalysis
import P.PureShimura.C.CongruenceClassCountingBounds
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.H
open Matrix Complex Filter Topology
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice Control BoundedEquationFamily)
open N (isAutomorphismMatrix movesTo)
open N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
open EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul isAutomorphism_e2_shift blockMinGram_mul_norm_sq_eq e2_zero3 matrixPointMap_mem_subalgebra eq_mulVec_of_movesTo_real analyticAt_comp_holomorphic indicatorWeight)
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one integral_automorph_props base_point_mem_domain)
open U
open scoped N.NilpotentOrbitDegeneration

theorem norm_le_of_upper_halfplane_bound {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

variable {D : Datum2} {x h : Vec2 D.n ℝ} {f : Vec2 D.n ℝ → ℂ} {k M : ℕ} {P : IntGL D.n} {T : ℝ}
theorem exists_congruence_translate_bounded (T : ℝ) (M0 : 0 < M) : ∃ R, ∀ x P, BoundedSubdatumReduction D x P T → ∃ γ ∈ D.level2 M, ‖act2 γ x‖ ≤ R := by
  by_cases t : 2 ≤ T
  swap
  · exact ⟨0, fun x P s => absurd s.2.1 t⟩
  have hSqLeCube : (0 : ℤ) < M := by exact_mod_cast M0
  obtain ⟨S, -, h⟩ := weightLevelSet le_rfl t (A := {p : Vec2 D.n ℝ × IntGL D.n // BoundedSubdatumReduction D p.1 p.2 T}) (·.1.1) (·.1.2) (·.2)
    (fun a (i : Fin D.n × Fin D.n) => ((a.1.2.1 i.1 i.2 % M : ℤ) : ℝ)) (N := fun _ => M) (fun _ => M.cast_nonneg) fun a i => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ hSqLeCube.ne')).trans_le (Int.emod_lt_of_pos _ hSqLeCube).le
  refine ⟨∑ a ∈ S, ∑ i, T ^ (D.n + hIdem4 D.n) * ‖coordinateVector2 a.1.2 i‖, fun x P s => ?_⟩
  obtain ⟨a, m, g, e⟩ := h ⟨(x, P), s⟩
  refine ⟨_, Subgroup.subset_closure ⟨isAut_of_mem_congruence g, fun p q => ?_⟩, le_trans ?_ (Finset.single_le_sum
    (f := fun a : {p : Vec2 D.n ℝ × IntGL D.n // BoundedSubdatumReduction D p.1 p.2 T} => ∑ i, T ^ (D.n + hIdem4 D.n) * ‖coordinateVector2 a.1.2 i‖) (fun _ _ => by positivity) m)⟩
  · rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (Int.cast_injective (int_eq_of_abs_sub_lt_one ⟨_, rfl⟩ ⟨_, rfl⟩ (e (p, k)))).symm) _
  rw [← (coordinateVector2 a.1.2).sum_repr (act2 _ x)]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (congrArg abs (basis_change_repr_eq x i)).trans_le (exists_fourth_roots t (s.projective_chart_result_of_embedding le_rfl ((hodge_self_le_dim (L.mem_periods_of_mem_domain s.1)).trans (natCast_le_pow2 le_rfl t)) i) le_rfl)
theorem norm_invariant_congruence_action (h : D.IsAutomorphicForm M k f) {γ} (i : γ ∈ D.level2 M) (m : x ∈ D.X) : norm2 D k f (act2 γ x) = norm2 D k f x :=
  normFromZero_action_eq (isAut_of_mem_congruence i) m (by rw [h.2 γ i x m, norm_mul, norm_pow]; rfl)
theorem norm_bounded_on_reduction_domain (T : ℝ) (M0 : 0 < M) (h : D.IsAutomorphicForm M k f) : ∃ C, ∀ x P, BoundedSubdatumReduction D x P T → norm2 D k f x ≤ C := by
  obtain ⟨R, r⟩ := exists_congruence_translate_bounded (D := D) T M0
  obtain ⟨A, e, b⟩ := h.1.2
  refine ⟨|A| * (1 + R) ^ e, fun x P s => ?_⟩
  obtain ⟨γ, i, l⟩ := r x P s
  have m := EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (isAut_of_mem_congruence i) s.1
  exact (norm_invariant_congruence_action h i s.1).ge.trans ((normFromZero_le_norm m).trans ((b _ m).trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg A))))
theorem boundedSubdatum_of_exp_step (s : BoundedSubdatumReduction D x P T) {Z : Vec2 D.n ℝ} {ρ : ℝ} (z : 𝐐[D, x] Z Z ≤ ρ) (m : nilpotentExp Z *ᵥ x ∈ D.X) :
    BoundedSubdatumReduction D (nilpotentExp Z *ᵥ x) P ((1 + 8 * (D.n * (1 + ρ) ^ 2)) * T) := by
  have C := height_bound_of_offdiag s.1
  have hZTrans := (C.nonneg8 Z).trans z
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have t := s.2.1
  have hK6 := hodge_self_le_dim (L.mem_periods_of_mem_domain s.1)
  have k1_2 := (C.weightedProductSum Z x).trans (mul_le_mul z hK6 (C.nonneg8 x) hZTrans)
  have k2 := (C.weightedProductSum Z _).trans (mul_le_mul z k1_2 (C.nonneg8 _) hZTrans)
  have hLower8 := C.norm_add_le6 (x + ⁅Z, x⁆) ((2⁻¹ : ℝ) • ⁅Z, ⁅Z, x⁆⁆)
  rw [← quadExpMap_mulVec, N.A.cartanForm_smul] at hLower8
  refine ⟨m, by nlinarith [mul_nonneg n0 (sq_nonneg (1 + ρ))], fun i => (composeLeft C _ _).trans (mul_le_mul ?_ (s.2.2 i) (C.nonneg8 _)
    (by positivity))⟩
  linarith [C.norm_add_le6 x ⁅Z, x⁆, mul_nonneg hZTrans n0, mul_nonneg hZTrans (mul_nonneg hZTrans n0)]
theorem twisted_eval_sq_mul_gram_bounded (T ρ : ℝ) (M0 : 0 < M) (h : D.IsAutomorphicForm M k f) : ∃ C, ∀ x P (a : D.NilpotentConeData) c (s : ℝ), BoundedSubdatumReduction D x P T →
    (∀ j, 𝐐[D, x] (frameZeroSet (a.N j)) (frameZeroSet (a.N j)) ≤ ρ) → ‖slashAction2 a c k f x s‖ ^ 2 * blockMinGram D x ^ k ≤ C := by
  obtain ⟨C, b⟩ := norm_bounded_on_reduction_domain ((1 + 8 * (D.n * (1 + D.n ^ 2 * ((2 * M) ^ 2 * |ρ|)) ^ 2)) * T) M0 h
  refine ⟨C ^ 2, fun x P a c s S q => ?_⟩
  have hSqLeCube : (0 : ℝ) < 2 * M := by positivity
  obtain ⟨γ, g1, g2, hGamma⟩ := indicatorWeight idealUnit a M fun j => ⌊s * c j / (2 * M)⌋
  have t := related_expFlow_point a (fun j => s * c j - ⌊s * c j / (2 * M)⌋ * (2 * M)) S.1 1
  have t' := (rational_action_mul idealUnit S.1 (isAut_flow _ _ _) t (integral_automorph_props g2).1).1 ((integral_automorph_props g2).2.2 _ t.1)
  rw [show domainActionMatrix D γ * G a _ _ = G a c s by
    rw [hGamma, G, G, ← (idealUnit D).2.1]
    exact congrArg (fun z => D.e2 (a.coordVal z)) (funext fun j => by simp only [permutationTags, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  have e := norm_slash_sq_eq (f := f) (k := k) S.1 t'
  rw [ofReal_im, mul_zero, ofReal_zero, mul_zero, norm_flowFactor_zero, norm_invariant_congruence_action h g1 t.1] at e
  refine e.trans_le (pow_le_pow_left₀ weightedNorm_nonneg2 (b _ P (boundedSubdatum_of_exp_step S ?_ t.1)) 2)
  have m : (a.m : ℝ) ≤ D.n := by exact_mod_cast (by simpa using a.ind.fintype_card_le_finrank : a.m ≤ D.n)
  rw [one_smul]
  refine ((height_bound_of_offdiag S.1).cartanForm_sum_le_card_sq (A := (2 * M) ^ 2 * |ρ|) fun j _ => ?_).trans (by rw [Finset.card_fin]; gcongr)
  rw [N.A.cartanForm_smul]
  exact mul_le_mul (pow_le_pow_left₀ (Int.sub_floor_div_mul_nonneg _ hSqLeCube) (Int.sub_floor_div_mul_lt _ hSqLeCube).le 2)
    ((q j).trans (le_abs_self ρ)) ((height_bound_of_offdiag S.1).nonneg8 _) (sq_nonneg _)
variable (hx : x ∈ D.X)
include hx
theorem twisted_eval_polynomial_growth {a : D.NilpotentConeData} {c : Vec2 a.m ℝ} (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, movesTo D (G a c ζ) x y) (hf : f ∈ D.polynomialGrowthFunctions) :
    ∃ (A : ℝ) (e : ℕ), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖slashAction2 a c k f x ζ‖ ≤ A * (1 + ‖ζ‖) ^ e := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, _, c1, -⟩ := (dist_sq_le_of_segment D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c1 _ base_point_mem_domain).2.2.2.2
  obtain ⟨B, b, hBMem, hB⟩ := EntrywiseAnalyticAt.Y.exists_polynomial_bound_e2 a dist_sq_le_of_segment
  have hStepAux5 := blockMinGram_pos hx
  refine ⟨|A| * (1 + C * (B * (1 + ‖permutationTags c‖) ^ b) ^ 2 / blockMinGram D x) ^ e / blockMinGram D x ^ k, b * 2 * e, fun ζ z => ?_⟩
  obtain ⟨y, t⟩ := T ζ z
  have k1_2 := norm_monotone_imaginary hx T le_rfl (mul_nonneg zero_le_two z)
  rw [ofReal_zero, mul_zero, norm_flowFactor_zero] at k1_2
  have k2 : ‖slashAction2 a c k f x ζ‖ * blockMinGram D x ^ k ≤ ‖f y‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, ← norm_slash_sq_eq hx t]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (pow_le_one₀ hStepAux5.le (hTrivial hx)) two_ne_zero).trans
      (pow_le_pow_left₀ hStepAux5.le k1_2 k)) (sq_nonneg _)) weightedNorm_nonneg2).2.trans (normFromZero_le_norm t.1)
  have hLower8 := (hB (ζ • permutationTags c) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖ζ • permutationTags c‖ ≤ (1 + ‖permutationTags c‖) * (1 + ‖ζ‖) by rw [norm_smul]; linarith [norm_nonneg ζ, norm_nonneg (permutationTags c)]) b) hBMem)
  have hPowEq19 : ‖y‖ ≤ C * (B * (1 + ‖permutationTags c‖) ^ b) ^ 2 / blockMinGram D x * (1 + ‖ζ‖) ^ (b * 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hStepAux5, pow_mul, mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left k1_2 (norm_nonneg y)).trans ?_
    rw [← finiteness_branch_of_auxiliary_results hx t, ← mul_assoc]
    exact mul_le_mul (c1 y t.1).2.2.1 (pow_le_pow_left₀ (norm_nonneg _) hLower8 2) (sq_nonneg _) C0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_mul _ _ e, ← mul_pow]
  exact k2.trans ((hA y t.1).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ζ) : (1 : ℝ) ≤ 1 + ‖ζ‖) (n := b * 2)]) e) (by positivity) (abs_nonneg A)))
open L Finset in
theorem uniform_genus_bound_of_auxiliaries (m : h ∈ D.pp x) : ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → Vec2 D.n ℝ) (Y : Vec2 D.n ℝ), Lie.OrthogonalTripotentDecomposition D.L x h τ κ ∧
    ad D.L ℝ (∑ j, κ j) *ᵥ Y = Y ∧ D.IsAdjointDomainShift (I • permutationTags Y) x (NormedSpace.exp (ad D.L ℝ h) *ᵥ x) ∧
      ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.IsAdjointDomainShift (I • permutationTags (σ • Y)) x y := by
  obtain ⟨s, e, l, -, hO, o', t2⟩ := level_three_special_set_spec_holds D x hx h m
  have p := mem_periods_of_mem_domain hx
  have o : Package D.L x e := ⟨o'.stabilizer_proj_eq_of_cond_indep, o'.combined_hypotheses, o'.sl2⟩
  obtain rfl : h = diagonalEqualizer D.L x e l := t2.trans (sum_congr rfl fun i _ => by rw [realPeriodCoords, smul_smul, mul_comm]; rfl)
  refine ⟨s, l, fun a => realPeriodCoords D.L x (e a), ∑ i, (-2 * (Real.exp (l i) - 1)) • e i, ⟨rfl, fun a => ⟨(hO a).1, fun z => (hO a).2 ?_,
    mem_pp_iff.2 (isOdd_realPeriodCoords p _), ?_⟩, fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ?_, ?_, fun σ z => ?_⟩
  · rw [← o.pre_finiteness_statement_holds a, z, ad_zero, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.ad_coord_apply_base p, mulVec_sub, o.pre_finiteness_statement_holds, o.ad_coord_apply_self p, mulVec_sub, mulVec_neg, o.pre_finiteness_statement_holds,
      o.ad_coord_apply_self p, neg_neg]
  · have := o.logHeight2 p (Pi.single a 1) (Pi.single a' 1)
    rwa [diagonalEqualizer_single, diagonalEqualizer_single] at this
  · rw [Lie.monoElt, Lie.monoElt, o.ad_coord_apply_base p, mulVec_sub, o.finiteness_statement_holds d, o.ad_coord_apply_of_ne p d, sub_self]
  · have := o.ad_cubic_relation p (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [diagonalEqualizer, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := o.ad_diagonal_mulVec_basis fun _ => 1
    simp only [diagonalEqualizer, one_smul] at this
    simp only [mulVec_sum, mulVec_smul, this]
  · obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hodgeMetric_posDef2 p) ((diagonal_sum_anti_fixed (e := e) p l).sym p)
    have a := o.map_mem2 p _ c Real.exp
    simp only [← (ex_eq_exp_value c).1, Real.exp_neg, Real.exp_zero, one_smul] at a
    convert scaled_integrality_transitivity_holds D _ e (fun i => Real.exp (l i)) x hx o' fun i => Real.exp_pos _ using 1
    rw [a, hyPos, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.exceptionRateNNReal D x = twistMatrix D.L x from rfl]; module)
  · rw [show σ • ∑ i, (-2 * (Real.exp (l i) - 1)) • e i = ∑ i, (-2 * (1 + σ * (Real.exp (l i) - 1) - 1)) • e i from
      smul_sum.trans (sum_congr rfl fun i _ => by module)]
    exact ⟨_, scaled_integrality_transitivity_holds D _ e (fun i => 1 + σ * (Real.exp (l i) - 1)) x hx o' fun i => by
      linarith [mul_nonneg z (sub_nonneg.2 (Real.one_le_exp (hO i).1.le))]⟩
omit hx

theorem subgroup_bound_of_coset_cover (hDescent6 : cellEigenspaceBounds) : BoundTransferStatement := fun D T M k f M0 hf => by
  obtain ⟨c₀, -, hDescent6⟩ := hDescent6 D.n
  obtain ⟨C, b⟩ := twisted_eval_sq_mul_gram_bounded T (T ^ c₀) M0 hf
  refine ⟨√(C * ((2 ^ (D.n * 2)) ^ 2) ^ k), fun y x h S => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := exists_reduction_data2 S
  have hx := K.1
  obtain ⟨s, τ, κ, Y, F, e, t, u⟩ := uniform_genus_bound_of_auxiliaries hx S.pt.2.2.1
  obtain ⟨a, a1, a2⟩ := (hDescent6 D le_rfl T 1 y x h s τ κ one_pos S F).2.2.1
  obtain ⟨c, rfl⟩ : ∃ c, combinedVector a c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((a1.top Y).1 e)
  replace t : movesTo D (G a c I) x y := by rw [G, nilpotentSum_smul_eq, S.pt.2.2.2]; exact t
  replace u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, movesTo D (G a c ζ) x y := fun ζ z => movesTo_of_imaginary_part hx (by
    rw [G, nilpotentSum_smul_eq, show (I * ζ.im) • permutationTags (combinedVector a c) = I • permutationTags (ζ.im • combinedVector a c) from funext fun i => by simp [permutationTags, mul_assoc]]
    exact u _ z)
  obtain ⟨A, e, g⟩ := twisted_eval_polynomial_growth (k := k) hx u hf.1
  have hStepAux5 := blockMinGram_pos hx
  have hK6 := fun s => b x P a c s K fun j => domainPairMatrix_eq_quadForm x _ ▸ a2 j
  have k1_2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_of_upper_halfplane_bound (M := √(C / blockMinGram D x ^ k))
    (fun ζ z => (u ζ z).elim fun _ t => (analyticAt_slash hx t hf.1.1).differentiableAt) g fun s =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (hK6 s))) 2
  have C0 : 0 ≤ C := le_trans (by positivity) (hK6 0)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at k1_2
  have k2 := flowFactor_root_ratio_bound hx (S := {ζ | 0 ≤ ζ.im}) u (u := I * (2 * I.im : ℝ)) (v := I) (t := 2⁻¹) (by norm_num) (by norm_num) fun r m => by
    have m : r.im < 0 := not_le.1 m
    have k := norm_add_le (I - r) I
    have k' := (le_abs_self _).trans (abs_im_le_norm (I - r))
    rw [sub_im, I_im] at k'
    rw [norm_I] at k
    rw [show I * (2 * I.im : ℝ) - r = I - r + I by rw [I_im]; push_cast; ring]
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at k2
  have hLower8 := gram_mul_norm_sq_eq hx t
  have hRatioNonneg : 0 ≤ rho2 D y x := div_nonneg (mul_pos (blockMinGram_pos t.1) hStepAux5).le (sq_nonneg _)
  have hPowEq19 : ‖automorphyFactor5 a c x (I * (2 * I.im : ℝ))‖ * rho2 D y x ≤ blockMinGram D x * (2 ^ (D.n * 2)) ^ 2 :=
    le_of_mul_le_mul_right (by
      rw [mul_assoc, hLower8, mul_left_comm, mul_assoc, ← mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k2 2) hStepAux5.le) (pow_pos (norm_pos_iff.2 (flowFactor_ne_zero hx t)) 2)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← norm_slash_sq_eq hx t, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hPowEq19 k) (sq_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right k1_2 (by positivity)

end PureShimura2.SubdataAndModularForms.H
