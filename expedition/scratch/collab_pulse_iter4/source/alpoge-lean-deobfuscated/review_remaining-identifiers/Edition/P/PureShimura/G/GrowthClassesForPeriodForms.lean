/- Reading edition
Characterizes polynomial-growth functions on the domain, bounds homogeneous polynomials
and affine entries linearly, and shows period determinant forms grow polynomially and stay
invariant along chart moves.
-/

import P.PureShimura.A.ApproximableFamiliesAndCongruenceLifts
import P.PureShimura.R.RationalLagrangiansForNilpotentFamilies
import P.PureShimura.U.UpperHalfPlaneBoundsForForms
import P.PureShimura.T.TransportOfCuspDataByGroup

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.U
open Matrix Complex
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient toR IsInfinitesimallySymplectic complex_structure_properties gram_bounds extendModuli thetaConstantAtLevel)
open W (realSquareMatrix reindexRat IsTrivialOn norm2 isIrreducibleDatum)
open EntrywiseAnalyticAt (blockMinGram domainActionMatrix)
open EntrywiseAnalyticAt.Y (grw transportCuspData chosenPoint_eq rational_action_mul indicatorWeight)
open EntrywiseAnalyticAt.P (integral_automorph_props)
open R (rhoLinear rho_linear_apply)
open H (idealUnit combinedVector G slashAction2 nilpotentExp blockMinGram_pos hTrivial)
open N (movesTo)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 isAut_unipotent_real)
open scoped N.NilpotentOrbitDegeneration
variable {D : Datum2} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {𝒥 f : Vec2 D.n ℝ → ℂ}
  {Γ : Subgroup (IntGL D.n)} {S : Matrix (SymplecticIndex g) (Fin g) ℝ}

abbrev ExistsWronskianGaloisScalar (D : Datum2) := grw (fun y : D.X => 1 + ‖y.1‖) fun y => EntrywiseAnalyticAt.P.one_le_one_add_norm3 y.1
theorem mem_poly_growth_iff : f ∈ D.polynomialGrowthFunctions ↔ D.IsHolomorphicAtIdentity f ∧ (fun y : D.X => f y) ∈ ExistsWronskianGaloisScalar D := and_congr_right' ⟨fun ⟨C, e, h⟩ => ⟨|C|, e, abs_nonneg C,
  fun y => (h y y.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩, fun ⟨C, e, _, h⟩ => ⟨C, e, fun y m => h ⟨y, m⟩⟩⟩
theorem mem_growth_of_sq_le {φ : D.X → ℂ} {ψ : D.X → ℝ} (a : (fun y => (ψ y : ℂ)) ∈ ExistsWronskianGaloisScalar D) (h : ∀ y, ‖φ y‖ ^ 2 ≤ ψ y) : φ ∈ ExistsWronskianGaloisScalar D :=
  let ⟨C, e, c, k⟩ := add_mem (one_mem (ExistsWronskianGaloisScalar D)) a
  ⟨C, e, c, fun y => le_trans (by
    refine le_trans ?_ (re_le_norm _)
    simp only [Pi.add_apply, Pi.one_apply, add_re, one_re, ofReal_re]
    nlinarith [h y]) (k y)⟩
theorem affine_entry_linear_bound {ι κ : Type} [Fintype ι] [Fintype κ] (F : Vec2 D.n ℝ →ₗ[ℝ] ι → κ → ℝ) (c : ι → κ → ℝ) :
    ∃ C > 0, ∀ y i j, |(F y + c) i j| ≤ C * (1 + ‖y‖) := ⟨‖LinearMap.toContinuousLinearMap F‖ + ‖c‖ + 1, by positivity, fun y i j =>
  ((norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans (norm_add_le_of_le ((LinearMap.toContinuousLinearMap F).le_opNorm y) le_rfl))).trans
    (by nlinarith [norm_nonneg (LinearMap.toContinuousLinearMap F), norm_nonneg y, mul_nonneg (norm_nonneg c) (norm_nonneg y)])⟩
theorem norm_eval_le_pow {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) : ∃ C, ∀ v, ‖MvPolynomial.eval v P‖ ≤ C * ‖v‖ ^ k :=
  ⟨∑ μ ∈ P.support, ‖P.coeff μ‖, fun v => by
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun μ m => ?_
    rw [norm_mul, norm_prod, ← h (MvPolynomial.mem_support_iff.1 m), Finsupp.weight_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact norm_le_pi_norm v _⟩

theorem translate_norm_bounded (a : D.NilpotentConeData) (R : Finset (IntGL D.n)) : ∃ ρ, ∀ δ ∈ R, ∀ c, ‖c‖ ≤ 6 → ∀ x ∈ a.K, ‖act2 δ (nilpotentExp ((1 : ℝ) • combinedVector a c) *ᵥ x)‖ ≤ ρ := by
  have hContSum : Continuous (combinedVector a) := continuous_finset_sum _ fun j _ => (continuous_apply j).smul continuous_const
  have hContAd : Continuous (ad D.L ℝ) := (PureShimura2.L.adLinear D.L ℝ).continuous_of_finiteDimensional
  have hCont : Continuous (nilpotentExp (D := D)) := (continuous_const.add hContAd).add ((hContAd.pow 2).const_smul (2⁻¹ : ℝ))
  obtain ⟨ρ, h⟩ := ((isCompact_closedBall (0 : Vec2 a.m ℝ) 6).prod a.hCompact2.1).exists_bound_of_continuousOn
    (f := fun u (δ : R) => act2 δ.1 (nilpotentExp ((1 : ℝ) • combinedVector a u.1) *ᵥ u.2)) (continuous_pi fun δ => continuous_const.matrix_mulVec
      ((hCont.comp ((hContSum.comp continuous_fst).const_smul (1 : ℝ))).matrix_mulVec continuous_snd)).continuousOn
  exact ⟨ρ, fun δ d c l x m => (norm_le_pi_norm (fun δ : R => act2 δ.1 (nilpotentExp ((1 : ℝ) • combinedVector a c) *ᵥ x)) ⟨δ, d⟩).trans
    (h (c, x) ⟨mem_closedBall_zero_iff.2 l, m⟩)⟩
theorem norm_bounded_along_moves (L : GradingRep D Γ Y) (hf : coefficientSpace D Γ 1 k f) (a : D.NilpotentConeData) : ∃ C, ∀ x ∈ a.K, ∀ c (s : ℝ) y, movesTo D (G a c s) x y → norm2 D k f y ≤ C := by
  obtain ⟨R, -, hR⟩ := exists_coset_representatives4 L
  obtain ⟨ρ, hρ⟩ := translate_norm_bounded a R
  obtain ⟨A, e, a0, hA⟩ := (mem_poly_growth_iff.1 (mem_coefficientSpace_iff2.1 hf).1).2
  refine ⟨A * (1 + ρ) ^ e, fun x m c s y t₀ => ?_⟩
  have hx := a.hCompact2.2 m
  obtain ⟨γ, g1, g2, hComp10⟩ := indicatorWeight idealUnit a 3 fun j => ⌊s * c j / 6⌋
  have t := H.related_expFlow_point a (fun j => s * c j - ⌊s * c j / 6⌋ * 6) hx 1
  have t' := (rational_action_mul idealUnit hx (H.isAut_flow _ _ _) t (integral_automorph_props g2).1).1 ((integral_automorph_props g2).2.2 _ t.1)
  rw [show domainActionMatrix D γ * G a _ _ = G a c s by
    rw [hComp10, G, G, ← (idealUnit D).2.1]
    exact congrArg (fun z => D.e2 (a.coordVal z)) (funext fun j => by
      simp only [permutationTags, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  obtain ⟨δ, d1, d2, d3⟩ := hR _ (inv_mem g1)
  have m' := EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (isAut_unipotent_real d2) t.1
  rw [← ModularFunctionBounds.GradedRelations.normFromZero_action_eq H.dist_sq_le_of_segment (L.1 d3) t₀.1 ((mem_coefficientSpace_iff2.1 hf).2 _ d3 _ t₀.1), ← chosenPoint_eq idealUnit hx (H.isAut_flow _ _ _) t₀,
    chosenPoint_eq idealUnit hx (H.isAut_flow _ _ _) t', ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel_right]
  refine (H.normFromZero_le_norm m').trans ((hA ⟨_, m'⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
    (hρ δ d1 _ ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => ?_) x m)) e) a0))
  exact (abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (by norm_num))).trans_le (Int.sub_floor_div_mul_lt _ (by norm_num)).le

variable (h : ApproximableFamily D 1 r τ B q)
include h
theorem rho_lie_hom (u v : Vec2 D.n ℝ) : IsInfinitesimallySymplectic (rhoLinear r u) ∧ rhoLinear r u * rhoLinear r v - rhoLinear r v * rhoLinear r u = rhoLinear r ⁅u, v⁆ := h.lie u v (reindex_one2 u) (reindex_one2 v)
theorem exists_entry_bound2 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι (SymplecticIndex g) ℝ) (E : Matrix (SymplecticIndex g) κ ℝ) :
    ∃ C > 0, ∀ y ∈ D.X, ∀ i j, |(A * hcLe2 (τ y) * E) i j| ≤ C * (1 + ‖y‖) := by
  obtain ⟨ζ, -, -, -, e⟩ := h.lieCenter
  refine (affine_entry_linear_bound ⟨⟨fun y => A * (2 : ℝ) • rhoLinear r y * E, fun u v => by rw [map_add, smul_add, Matrix.mul_add, Matrix.add_mul]; rfl⟩,
    fun c u => show A * (2 : ℝ) • rhoLinear r (c • u) * E = c • (A * (2 : ℝ) • rhoLinear r u * E) by
      rw [map_smul, smul_comm, Matrix.mul_smul, Matrix.smul_mul]⟩ (A * ζ * E)).imp fun C => And.imp_right fun k y m i j => ?_
  rw [(e y (mem_trivialOn_one m)).2, Matrix.mul_add, Matrix.add_mul]
  exact k y i j
theorem det_form_mem_growth (S : Matrix (SymplecticIndex g) (Fin g) ℝ) : (fun y : D.X => (periodDeterminant (τ y) S : ℂ)) ∈ ExistsWronskianGaloisScalar D := by
  obtain ⟨C, c0, k⟩ := exists_entry_bound2 h (-(Sᵀ * J (Fin g) ℝ)) S
  refine ⟨g.factorial * C ^ g, g, by positivity, fun y => ?_⟩
  have := det_le (abv := AbsoluteValue.abs) (k y y.2)
  rwa [Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_assoc, Matrix.neg_mul, Matrix.mul_assoc Sᵀ, ← Matrix.mul_neg, AbsoluteValue.abs_apply,
    ← Real.norm_eq_abs, ← norm_real] at this

theorem rho_frame_mul_zero (a : D.NilpotentConeData) (m : x ∈ a.K) (i j : Fin a.m) : rhoLinear r (frameZeroSet (a.N i)) * rhoLinear r (frameZeroSet (a.N j)) = 0 := by
  obtain ⟨ζ, -, -, -, e⟩ := h.lieCenter
  obtain ⟨R, hR⟩ := a.rowSchedule
  have k : ∀ c : Vec2 a.m ℝ, (∀ j, 0 ≤ c j) → rhoLinear r (combinedVector a c) * rhoLinear r (combinedVector a c) = 0 := fun c c0 => Matrix.ext fun u v => by
    have hContLin := (rhoLinear r).continuous_of_finiteDimensional
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec2 D.n ℝ) R).exists_bound_of_continuousOn (f := fun w =>
      ((((2 : ℝ) • rhoLinear r w + ζ) * rhoLinear r (combinedVector a c) + rhoLinear r (combinedVector a c) * ((2 : ℝ) • rhoLinear r w + ζ)) u v,
        (((2 : ℝ) • rhoLinear r w + ζ) * ((2 : ℝ) • rhoLinear r w + ζ) + 1) u v)) (Continuous.continuousOn (by fun_prop))
    by_contra z
    have z0 := abs_pos.2 z
    obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ 2 * |C| < t * |(rhoLinear r (combinedVector a c) * rhoLinear r (combinedVector a c)) u v| :=
      ⟨2 * |C| / _ + 1, le_add_of_nonneg_left (by positivity), by rw [add_mul, div_mul_cancel₀ _ z0.ne']; linarith⟩
    have p : ∀ j, 0 ≤ t * c j := fun j => mul_nonneg (by linarith) (c0 j)
    obtain ⟨y, hy⟩ := a.pos (fun j => I * (t * c j : ℝ)) (fun j => by simpa using p j) x (a.hCompact2.2 m)
    have k1_2 := norm_prod_le_iff.1 ((hC _ (mem_closedBall_zero_iff.2 (hR _ p x m y hy))).trans (le_abs_self C))
    have k2 := ((complex_structure_properties g).1 _ (periodPoint_mem_siegel h hy.1)).1
    rw [show (∑ j, (t * c j / 2) • fun i => (a.N j i : ℝ)) = (t / 2) • combinedVector a c by
      simp only [combinedVector, Finset.smul_sum, smul_smul, H.frameZeroSet_intVec_eq_cast, div_mul_eq_mul_div], show (2 : ℝ) • rhoLinear r (y + (t / 2) • combinedVector a c) + ζ =
        hcLe2 (τ y) + t • rhoLinear r (combinedVector a c) by rw [(e y (mem_trivialOn_one hy.1)).2, map_add, map_smul, rho_linear_apply]; module] at k1_2
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, k2, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_le] at k1_2
    rcases abs_cases ((rhoLinear r (combinedVector a c) * rhoLinear r (combinedVector a c)) u v) with ⟨w, -⟩ | ⟨w, -⟩ <;> rw [w] at t2 <;>
      nlinarith [k1_2.1.1, k1_2.1.2, k1_2.2.1, k1_2.2.2, abs_nonneg C]
  have s : ∀ i j : Fin a.m, (0 : ℝ) ≤ (Pi.single i 1 : Vec2 a.m ℝ) j := fun i j => by by_cases e : j = i <;> simp [e]
  have k1_2 := fun i => k _ (s i)
  have k2 := k (Pi.single i 1 + Pi.single j 1) fun l => add_nonneg (s i l) (s j l)
  have hLower8 := (rho_lie_hom h (frameZeroSet (a.N i)) (frameZeroSet (a.N j))).2
  rw [show combinedVector a _ = combinedVector a (Pi.single i 1) + combinedVector a (Pi.single j 1) by simp only [combinedVector, Pi.add_apply, add_smul, Finset.sum_add_distrib],
    map_add, add_mul, mul_add, mul_add, k1_2, k1_2, H.frameVariable_single, H.frameVariable_single] at k2
  rw [bracket_castIntVec, (a.stabilizer_proj_eq_of_cond_indep i j i).1, show frameZeroSet 0 = 0 from map_zero (castIntVecHom _), map_zero] at hLower8
  linear_combination (norm := module) (2 : ℝ)⁻¹ • k2 + (2 : ℝ)⁻¹ • hLower8

theorem det_form_invariant_moves (a : D.NilpotentConeData) : ∃ S, IsIntegralLagrangian S ∧ ∀ x ∈ a.K, ∀ c (s : ℝ) y, movesTo D (G a c s) x y → periodDeterminant (τ y) S = periodDeterminant (τ x) S := by
  have e : ∀ j, toR (∑ k, (a.N j k : ℚ) • r k) = rhoLinear r (frameZeroSet (a.N j)) := fun j => Matrix.ext fun u v => by
    simp [toR, rhoLinear, Fintype.linearCombination_apply, Matrix.sum_apply]
  let ι : MatrixFamily g ℚ →+* MatrixFamily g ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  obtain ⟨S, s1, s2⟩ := exists_lagrangian_reduction (n := fun j : a.K × Fin a.m => ∑ k, (a.N j.2 k : ℚ) • r k) (fun j => inj (by
    rw [map_add, map_mul, map_mul, map_zero, show ι (J (Fin g) ℚ) = J (Fin g) ℝ by ext (i | i) (j | j) <;> simp [ι, J, one_apply, apply_ite]]
    exact (e j.2 ▸ (rho_lie_hom h _ 0).1 : IsInfinitesimallySymplectic (toR _)))) fun i j => inj ((map_mul ι _ _).trans
      ((congrArg₂ _ (e _) (e _)).trans ((rho_frame_mul_zero h a i.1.2 _ _).trans (map_zero ι).symm)))
  refine ⟨S, s1, fun x m c s y t => congrArg det (sub_eq_zero.1 ?_)⟩
  have z : rhoLinear r (s • combinedVector a c) * S = 0 := by
    simp only [combinedVector, map_smul, map_sum, Matrix.smul_mul, Matrix.sum_mul, ← e, fun j => s2 (⟨x, m⟩, j), smul_zero, Finset.sum_const_zero]
  have k : ∀ v : Vec2 D.n ℝ, Sᵀ * (J (Fin g) ℝ * rhoLinear r ⁅s • combinedVector a c, v⁆) * S = 0 := fun v => by
    rw [← (rho_lie_hom h _ v).2, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_right (rho_lie_hom h _ v).1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, z, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg]
    rw [← Matrix.mul_assoc, ← transpose_mul, z, transpose_zero, Matrix.zero_mul, neg_zero, sub_zero]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, extendModuli, extendModuli, neg_sub_neg, ← neg_sub, ← mul_sub, R.biquadratic_eval_difference_bounds h (mem_trivialOn_one t.1) (mem_trivialOn_one (a.hCompact2.2 m)),
    EntrywiseAnalyticAt.Y.eq_mulVec_of_movesTo_real (H.flow_real_eq_map a c s ▸ t :), H.quadExpMap_mulVec, add_assoc, add_sub_cancel_left]
  simp only [map_add, map_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, k,
    smul_zero, add_zero, neg_zero]

variable (exceptionRateNNReal : thetaChar D 1 τ p b 𝒥)
include exceptionRateNNReal
theorem mul_eval_mem_polynomialGrowthFunctions {𝒯 : _} (L : Siegel2.GradingRep g M 𝒯) {P : MvPolynomial _ ℂ} (a : P.IsHomogeneous (2 * b)) :
    (fun y => 𝒥 y * MvPolynomial.eval (thetaConstantAtLevel M (τ y)) P) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨C₀, c0, e⟩ := exceptionRateNNReal.norm2
  obtain ⟨_, -, C, c1, k⟩ := exists_lower_upper_bounds L
  obtain ⟨C₁, c2, k1_2⟩ := exists_entry_bound2 h (1 : MatrixFamily g ℝ) (J (Fin g) ℝ)
  obtain ⟨C₂, k2⟩ := norm_eval_le_pow a
  obtain ⟨C₃, c, hLower8, -⟩ := (H.dist_sq_le_of_segment D).2.2.2.2
  simp only [Matrix.one_mul] at k1_2
  refine mem_poly_growth_iff.2 ⟨(HasLocalProductExpansion.holomorphic D).mul_mem exceptionRateNNReal.holomorphic.1 (holomorphic_comp_period_map h exceptionRateNNReal ((Siegel2.theta_level_group_properties g M 𝒯 L).2.2.2.2.2.2.2 _ P a).holomorphic),
    mem_growth_of_sq_le (ψ := fun y => C₀ * C₂ ^ 2 * (C * C₁ ^ g) ^ b * |C₃| ^ p * (1 + ‖y.1‖) ^ (g * b + c * p))
      ⟨_, _, by positivity, fun y => ((norm_real _).trans (abs_of_nonneg (by positivity))).le⟩ fun y => ?_⟩
  have n0 := (periodPoint_mem_siegel h y.2).2.det_pos
  have hStepAux5 := blockMinGram_pos y.2
  have n1 : 0 ≤ nu2 M (τ y) := by rw [nu2]; positivity
  calc _ = ‖𝒥 y‖ ^ 2 * ‖MvPolynomial.eval (thetaConstantAtLevel M (τ y)) P‖ ^ 2 * 1 ^ p := by rw [one_pow, mul_one, ← mul_pow, ← norm_mul]
    _ ≤ ‖𝒥 y‖ ^ 2 * (C₂ * ‖thetaConstantAtLevel M (τ y)‖ ^ (2 * b)) ^ 2 * (|C₃| * (1 + ‖y.1‖) ^ c * blockMinGram D y) ^ p := by
      gcongr
      exacts [k2 _, (hLower8 y y.2).2.2.2.1.trans (by gcongr; exact le_abs_self _)]
    _ = C₀ * C₂ ^ 2 * nu2 M (τ y) ^ b * (|C₃| * (1 + ‖y.1‖) ^ c) ^ p := by
      rw [mul_pow _ (blockMinGram D y), mul_comm _ (blockMinGram D y ^ p), mul_mul_mul_comm, e y (mem_trivialOn_one y.2), nu2]
      ring
    _ ≤ C₀ * C₂ ^ 2 * (C * (C₁ * (1 + ‖y.1‖)) ^ g) ^ b * (|C₃| * (1 + ‖y.1‖) ^    c) ^ p := by
      gcongr
      exact (k _ (periodPoint_mem_siegel h y.2)).2 _ (by positivity) (k1_2 y y.2)
    _ = _ := by
      beta_reduce
      generalize 1 + ‖y.1‖ = t
      ring

theorem chart2 (L : GradingRep D Γ Y) (hf : coefficientSpace D Γ 1 (p * k) f) (a : D.NilpotentConeData) : ∃ S C, IsIntegralLagrangian S ∧ ∀ y ∈ a.set,
    norm2 D (p * k) f y ^ 2 * periodDeterminant (τ y) S ^ (b * k) ≤ C := by
  obtain ⟨C₀, c0, e⟩ := exceptionRateNNReal.norm2
  obtain ⟨S, s1, s2⟩ := det_form_invariant_moves h a
  obtain ⟨C, k1_2⟩ := norm_bounded_along_moves L hf a
  obtain ⟨A, c, a0, k2⟩ := det_form_mem_growth h S
  obtain ⟨ρ, hLower8⟩ := a.hCompact2.1.isBounded.exists_norm_le
  have n := fun y m => R.automorphyFactor_ne_zero h c0 e (mem_trivialOn_one (y := y) m)
  have e1 : ∀ y ∈ D.X, ‖complexPeriodDet (τ y) S ^ b / 𝒥 y ^ 1‖ ^ 2 = C₀⁻¹ * periodDeterminant (τ y) S ^ b * blockMinGram D y ^ p := fun y m => by
    rw [norm_div, div_pow, pow_one, div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.2 (n y m))), mul_assoc, mul_comm (blockMinGram D y ^ p), e y (mem_trivialOn_one m),
      norm_pow, pow_right_comm, ← det_eq_norm_sq (periodPoint_mem_siegel h m) s1.1, mul_mul_mul_comm, inv_mul_cancel₀ c0.ne', one_mul, mul_pow]
  have m1 : (fun y => complexPeriodDet (τ y) S ^ b / 𝒥 y ^ 1) ∈ D.polynomialGrowthFunctions := mem_poly_growth_iff.2 ⟨EntrywiseAnalyticAt.P.holomorphic_div_pow ((HasLocalProductExpansion.holomorphic D).pow_mem (holomorphic_comp_period_map h exceptionRateNNReal (u := (complexPeriodDet · S))
    (R.differentiable_det fun i j => by
      simp only [mul_apply, periodGraphQuotient, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply, of_apply]
      fun_prop).differentiableOn) b) exceptionRateNNReal.holomorphic.1 n 1, mem_growth_of_sq_le (ψ := fun y => C₀⁻¹ * periodDeterminant (τ y) S ^ b) (by
        simp only [ofReal_mul, ofReal_pow]
        exact (ExistsWronskianGaloisScalar D).smul_mem ((ExistsWronskianGaloisScalar D).pow_mem (det_form_mem_growth h S) b) (C₀⁻¹ : ℝ)) fun y => (e1 y y.2).trans_le
          (mul_le_of_le_one_right (mul_nonneg (inv_pos.2 c0).le (pow_pos (lattice_det_pos (periodPoint_mem_siegel h y.2) s1) b).le)
            (pow_le_one₀ (blockMinGram_pos y.2).le (hTrivial y.2)))⟩
  have hMulMem : f * (fun y => complexPeriodDet (τ y) S ^ b / 𝒥 y ^ 1) ^ k ∈ D.polynomialGrowthFunctions := (EntrywiseAnalyticAt.P.relMatrix D).mul_mem (mem_coefficientSpace_iff2.1 hf).1 ((EntrywiseAnalyticAt.P.relMatrix D).pow_mem m1 k)
  refine ⟨S, C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k), s1, fun y ⟨t, t0, x, m, tr⟩ => ?_⟩
  have hx := a.hCompact2.2 m
  have u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, movesTo D (G a t ζ) x y := fun ζ z =>
    a.pos (ζ • permutationTags t) (fun j => by simpa [permutationTags] using mul_nonneg z (t0 j)) x hx
  have e2 : ∀ ζ y, movesTo D (G a t ζ) x y → ‖slashAction2 a t 0 (f * (fun y => complexPeriodDet (τ y) S ^ b / 𝒥 y ^ 1) ^ k) x ζ‖ ^ 2 =
      C₀⁻¹ ^ k * (norm2 D (p * k) f y ^ 2 * periodDeterminant (τ y) S ^ (b * k)) := fun ζ y v => by
    rw [slashAction2, pow_zero, div_one, chosenPoint_eq idealUnit hx (H.isAut_flow _ _ _) v, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, mul_pow, pow_right_comm,
      e1 y v.1, H.normFromZero_sq]
    ring
  obtain ⟨A', e', hA2⟩ := H.twisted_eval_polynomial_growth (k := 0) hx u hMulMem
  have hNonneg := (norm_nonneg _).trans (hLower8 x m)
  have := pow_le_pow_left₀ (norm_nonneg _) (H.norm_le_of_upper_halfplane_bound (M := √(C₀⁻¹ ^ k * (C ^ 2 * (A * (1 + ρ) ^ c) ^ (b * k))))
    (fun ζ z => (u ζ z).elim fun _ v => (H.analyticAt_slash hx v hMulMem.1).differentiableAt) hA2 fun s => Real.le_sqrt_of_sq_le (by
      have v := H.related_expFlow_point a t hx s
      have := (lattice_det_pos (periodPoint_mem_siegel h hx) s1).le
      rw [e2 _ _ v, s2 x m _ _ _ v]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ H.weightedNorm_nonneg2 (k1_2 x m _ _ _ v) 2) (pow_le_pow_left₀ this
        ((re_le_norm (periodDeterminant (τ x) S : ℝ)).trans ((k2 ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add le_rfl (hLower8 x m)) c) a0))) _) (by positivity) (sq_nonneg C)) (by positivity))) 2
  rw [Real.sq_sqrt (by positivity), e2 I y tr] at this
  exact le_of_mul_le_mul_left this (by positivity)

omit h exceptionRateNNReal
theorem pow_bound_le_counting_bound (hDistLe6 : Siegel2.ThetaBaseExistence) (gatherAt : Siegel2.AdaptedPolynomialBasis) (red : AdaptedPolynomialBasis) (sg : UniformGenusBound) (up : CongruenceLiftOfLevel) : BoundedPolynomialForIntegrality := fun g => (grading_rep hDistLe6 gatherAt g).imp fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h exceptionRateNNReal => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      mul_eval_mem_polynomialGrowthFunctions h exceptionRateNNReal L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := exists_congruence_subgroup_lift up s h one_pos
  obtain ⟨R, -, hR⟩ := exists_coset_representatives4 (gradingRep_inf_mul L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using chart2 h exceptionRateNNReal L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.level2 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transportCuspData idealUnit (isAut_unipotent_real z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, hEpsSpec⟩ := exists_lower_upper_bounds L₀
  obtain ⟨C₀, c1, e⟩ := exceptionRateNNReal.norm2
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, hComp10⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ hComp10
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, hEpsPrime⟩ := u _ d3.2
  have k1_2 := (s2 (transportCuspData idealUnit (isAut_unipotent_real d2) a) (act2 δ (act2 γ y)) ⟨t, t0, act2 δ x, Set.mem_image_of_mem _ a2, (EntrywiseAnalyticAt.Y.transport_shift_eq idealUnit (isAut_unipotent_real d2) a _).symm.subst
    (motive := fun Z => D.IsAdjointDomainShift Z _ _) (EntrywiseAnalyticAt.Y.shift_transport_automorph idealUnit (isAut_unipotent_real d2) a _ (a.hCompact2.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have k2 := (hEpsSpec _ (siegel_mem_action ε' (periodPoint_mem_siegel h m))).1 _ (s1 (transportCuspData idealUnit (isAut_unipotent_real d2) a))
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, ModularFunctionBounds.GradedRelations.normFromZero_action_eq H.dist_sq_le_of_segment (L.1 d3.1) m ((mem_coefficientSpace_iff2.1 hf).2 _ d3.1 _ m), hEpsPrime y m, H.normFromZero_sq] at k1_2
  rw [invariant_under_symplectic L₀ _ (periodPoint_mem_siegel h m)] at k2
  generalize periodDeterminant (Siegel2.act2 ε'.1 (τ y)) (S (transportCuspData idealUnit (isAut_unipotent_real d2) a)) = w at k1_2 k2
  haveI : Nonempty (Siegel2.LayeredIndex g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have hStepAux5 := blockMinGram_pos m
  have n0 := (periodPoint_mem_siegel h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (norm_mul_pow_le (thetaConstantAtLevel M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hStepAux5 (p * k))
  calc _ = ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * (nu2 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * blockMinGram D y ^ (p * k) * w ^ (b * k) * (nu2 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nu2 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right k1_2 (by rw [nu2]; positivity)
    _ = |C'| * ‖thetaConstantAtLevel M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nu2]; ring
    _ = _ := by rw [← e y (mem_trivialOn_one m)]; ring⟩

end PureShimura2.SubdataAndModularForms.U
