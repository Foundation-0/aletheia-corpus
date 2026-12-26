/- Reading edition
Uses primitive projections and partial derivatives of defining polynomials to rewrite
quotient functions with homogeneous numerators, bounding coefficient sizes and heights of
the resulting derivative polynomials explicitly.
-/

import P.PureShimura.G.GenericLinearProjectionsOfCones

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.FieldPredicate2
open MvPolynomial Matrix W W.Closure4 ModelValuationsAndHeights.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
variable (Y z) in
def CoordsRationallyDetermined (a : Option τ × κ → ℂ) : Prop := ∀ i, ∃ g h : MvPolynomial (Option τ) ℂ, ¬VanishesOnClosure Y z a g ∧
  ∀ x ∈ transport2 Y 1 z, eval (blockProjectionMatrix a x) g * x i = eval (blockProjectionMatrix a x) h
def ev (p : σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ := (aeval p).toLinearMap
def evalNoneDeriv (p : Option τ → ℂ) : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ := (ev p).comp (pderiv none).toLinearMap
theorem ev_eq_eval (p : σ → ℂ) (F : MvPolynomial σ ℂ) : ev p F = eval p F := by
  rfl
theorem evalNoneDeriv_apply (p : Option τ → ℂ) (F : MvPolynomial (Option τ) ℂ) : evalNoneDeriv p F = eval p (pderiv none F) := by
  rfl
attribute [irreducible] ev evalNoneDeriv

theorem exists_scalar_mul_integral_poly [Fintype τ] [DecidableEq τ] (v : (Option τ × κ → ℂ) → ExponentOfDegree (Option τ) d → ℂ) (hWitness : ∀ μ, Differentiable ℂ (v · μ))
    (h : ∀ a, VanishesOnClosure Y z a (G (v a))) (a) (ha : ¬VanishesOnClosure Y z a (pderiv none (G (v a)))) : CoordsRationallyDetermined Y z a := by
  classical
  intro i
  let b : ℂ → Option τ × κ → ℂ := fun t => replaceNoneCoord a ((fun i => a (none, i)) + t • Pi.single i 1)
  have exists_injective_family_of_distinct_fibers : b 0 = a := by simp only [b, zero_smul, add_zero, expandLinked_none_self]
  have b1 : Differentiable ℂ b := (differentiable_expandLinked a).comp (by fun_prop)
  refine ⟨_, -G fun μ => deriv (fun t => v (b t) μ) 0, ha, fun x hx => ?_⟩
  have d1 : ∀ F, HasDerivAt (fun t => eval (blockProjectionMatrix (b t) x) F) (evalNoneDeriv (blockProjectionMatrix a x) F * x i) 0 := fun F => by
    have e : ∀ t, blockProjectionMatrix (b t) x none = blockProjectionMatrix a x none + t * x i := fun t => by
      simp [blockProjectionMatrix, b, replaceNoneCoord, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    have := ((toFamily2 F (blockProjectionMatrix a x ∘ some)).hasDerivAt (blockProjectionMatrix a x none)).comp_of_eq 0
      ((hasDerivAt_mul_const (x := (0 : ℂ)) (x i)).const_add (blockProjectionMatrix a x none)) (by simp)
    rw [← toFamily_pderiv_none, exists_coordinate_polynomial, ← evalNoneDeriv_apply] at this
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => (exists_coordinate_polynomial F (blockProjectionMatrix (b t) x)).symm.trans ?_)
    rw [e]
    rfl
  have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ => (d1 (normExponent μ)).fun_mul (((hWitness μ).comp b1) 0).hasDerivAt
  have d3 := d2.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (eval_combination_eq_dot (blockProjectionMatrix (b t) x) (v (b t))).symm.trans (h (b t) x hx)))
  rw [map_neg, ← evalNoneDeriv_apply, linear_map_combination_eq_dot, eval_combination_eq_dot, eq_neg_iff_add_eq_zero, dotProduct, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) d3
  simp only [Function.comp_def, exists_injective_family_of_distinct_fibers]
  ring

theorem exists_bounded_projection_with_nonzero_deriv {e Δ N : ℕ} [IsDomain (CoordinateRing5 Y 1 z)] (hd : DegreeBound4 Y 1 z e Δ) {Φ : (Fin (e + 1) → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0)
    (h2 : Function.Injective (fderiv ℂ Φ 0)) (h3 : map Φ (𝓝 0) = 𝓝[transport2 Y 1 z] (Φ 0)) (h0 : Φ 0 ≠ 0) (hx : Φ 0 ∈ transport2 Y 1 z)
    (hδ : (e + 1) * (Δ * (e + 1) ^ e) = d) (hN : Fintype.card (ExponentOfDegree (Option (Fin (e + 1))) d) = N) :
    ∃ M : Option (Fin (e + 1)) × κ → ℕ, (∀ i, M i ≤ N * d + (d + N * d)) ∧ hNLeMul3 Y z (M ·) ∧ AlgebraicIndependent ℂ (someCoordinateClass Y z (M ·)) ∧
      CoordsRationallyDetermined Y z (M ·) ∧ ∃ v : ExponentOfDegree _ d → ℂ, VanishesOnClosure Y z (M ·) (G v) ∧ evalNoneDeriv (blockProjectionMatrix (M ·) (Φ 0)) (G v) ≠ 0 := by
  classical
  obtain ⟨p, v, p1, ⟨a₀, p0⟩, v1, v2, v3⟩ := exists_polynomial_kernel_vectors (α := Option (Fin (e + 1)) × κ) (ι := transport2 Y 1 z) (κ := ExponentOfDegree _ d)
    (fun a x μ => eval (blockProjectionMatrix a x.1) (normExponent μ)) d fun x μ => by exact eval_projection_isWindowWeight (isHomogeneous_weightedMonomial2 μ) x.1
  rw [hN] at p1 v1
  have r1 : ∀ k a, VanishesOnClosure Y z a (G (v k a)) := fun k a x hx => (eval_combination_eq_dot _ _).trans (v2 k a ⟨x, hx⟩)
  have key : ∀ a, p a ≠ 0 → ∀ F : MvPolynomial _ ℂ, F.IsHomogeneous d → VanishesOnClosure Y z a F → ∀ φ : _ →ₗ[ℂ] ℂ, φ F ≠ 0 →
      ∃ k, φ (G (v k a)) ≠ 0 := fun a ha F f1 f2 φ hPhiSpec => by
    obtain ⟨w, rfl⟩ := exists_combination_eq_homogeneous f1
    simp only [linear_map_combination_eq_dot] at hPhiSpec ⊢
    exact v3 a ha w (fun x => (eval_combination_eq_dot (blockProjectionMatrix a x.1) w).symm.trans (f2 x x.2)) _ hPhiSpec
  obtain ⟨F, hFSpec, f1, -, f2⟩ := count2 hd 1 (L a₀) fun o => by cases o <;> exact linearForm_isHomogeneous_one3 a₀ _
  rw [mul_one, hδ, show (fun o : Option (Fin (e + 1)) => o.elim 1 fun _ => 1) = 1 from weights_one_eq_one] at f1
  let sh : (Option (Fin (e + 1)) → ℂ) → Option (Fin (e + 1)) × κ → ℂ := fun c q =>
    q.1.elim (a₀ q) fun j => c none * a₀ q - c (some j) * a₀ (none, q.2)
  have s1 : Continuous sh := continuous_pi fun ⟨o, i⟩ => by cases o <;> simp only [sh, Option.elim] <;> fun_prop
  obtain ⟨c, c1, c2⟩ := (eval_poly_degree_and_nonvanishing F hFSpec).1.both (y := Pi.single none 1) (eval_poly_degree_and_nonvanishing F hFSpec).2.choose_spec (p1.continuous_level_four_map.comp s1) (by
    rwa [Function.comp, show sh _ = a₀ from funext fun ⟨o, i⟩ => by cases o <;> simp [sh]])
  obtain ⟨k₁, hKeyFirst⟩ := key _ c2 (aeval (fun o => C (c o) * X none + o.elim 0 fun j => X (some j)) F)
    (estimates6.weightedHomogeneous_aeval (w := 1) (w' := 1) (fun o => ((isHomogeneous_X _ _).C_mul _).add (by
      cases o; exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _])) f1) (fun x hx => by
      rw [eval_aeval13]
      refine Eq.trans (congrArg (eval · F) (funext fun o => ?_)) (image_aeval_eq_zero_iff_vanishes.1 (toCoordinateRing_eq_zero_iff.2 f2) _ (smul_mem_polynomialClosure x hx (c none)))
      cases o <;> simp [blockProjectionMatrix, sh, sub_mul, Finset.mul_sum, mul_assoc, mul_left_comm]) (ev (Pi.single none 1)) (by
      rw [ev_eq_eval, eval_aeval13]
      exact (congrArg (eval · F) (funext fun o => by cases o <;> simp)).trans_ne c1)
  have l1 : IsPolynomialFunctionDegLe (N * d) fun a => ev (Pi.single none 1) (G (v k₁ a)) := by
    simp only [linear_map_combination_eq_dot]
    exact IsPolynomialFunctionDegLe.sum2 _ fun μ => ((IsPolynomialFunctionDegLe.const (n := 0) _).mul (v1 k₁ μ)).mono (by simp)
  have nn := noether_of_nonzero_functional _ l1.continuous_level_four_map fun a ha => ⟨_, combination_isHomogeneous _, ev_eq_eval _ _ ▸ ha, r1 k₁ a⟩
  obtain ⟨a₁, a1, a2⟩ := exists_poly_ne_zero_and_loc h1 h2 h3 (p1.mul l1) (mul_ne_zero c2 hKeyFirst)
  have n1 := nn _ (right_ne_zero_of_mul a1)
  generalize Φ 0 = x₀ at *
  obtain ⟨hQLe19, b₀, complement_mul_add⟩ := eval_poly_degree_and_nonvanishing (∏ x ∈ (n1.eval2 (blockProjectionMatrix a₁ x₀ ∘ some)).toFinset.erase x₀, ∑ i, C (x i - x₀ i) * X i)
    (Finset.prod_ne_zero_iff.2 fun x hx e0 => Finset.ne_of_mem_erase hx (funext fun i => by
      simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single i 1)) e0))
  obtain ⟨b, b1, hBoth⟩ := hQLe19.both (y := fun i => a₁ (none, i)) complement_mul_add (p1.continuous_level_four_map.comp (differentiable_expandLinked a₁).continuous) (by
    rw [Function.comp, expandLinked_none_self]; exact left_ne_zero_of_mul a1)
  have hYz : hNLeMul3 Y z (replaceNoneCoord a₁ b) := n1
  obtain ⟨n, m1, H, hModelInput8, base_ad_cube_mul_vec, hDistinctBound⟩ := exists_homogeneous_relation_pderiv_ne_zero hd hYz (x₀ := x₀) a2 fun x hx e0 => by_contra fun hn => by
    rw [map_prod] at b1
    refine Finset.prod_ne_zero_iff.1 b1 x (Finset.mem_erase.2 ⟨hn, (Set.Finite.mem_toFinset _).2
      ⟨hx, funext fun j => congrFun e0 (some j)⟩⟩) ?_
    simpa [blockProjectionMatrix, replaceNoneCoord, mul_sub, mul_comm, sub_eq_zero] using congrFun e0 none
  obtain ⟨o, ho⟩ := Function.ne_iff.1 fun e0 => h0 (hYz.topPath _ hx e0)
  have d0 : n ≤ d := m1.trans (hδ ▸ Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨k₂, hKeySecond⟩ := key _ hBoth (H * X o ^ (d - n)) (by
      simpa only [one_mul, Nat.add_sub_cancel' d0] using hModelInput8.mul ((isHomogeneous_X ℂ o).pow (d - n)))
    (fun x hx => by rw [map_mul, base_ad_cube_mul_vec x hx, zero_mul]) (evalNoneDeriv (blockProjectionMatrix (replaceNoneCoord a₁ b) x₀)) (by
      rw [evalNoneDeriv_apply, pderiv_mul, map_add, map_mul, map_mul, base_ad_cube_mul_vec _ hx, zero_mul, add_zero, map_pow, eval_X]
      exact mul_ne_zero hDistinctBound (pow_ne_zero _ ho))
  have hDegBound : IsPolynomialFunctionDegLe (d + N * d) fun a => evalNoneDeriv (blockProjectionMatrix a x₀) (G (v k₂ a)) := by
    simp only [linear_map_combination_eq_dot]
    simp only [evalNoneDeriv_apply]
    exact IsPolynomialFunctionDegLe.sum2 _ fun μ => ((eval_projection_isWindowWeight (isHomogeneous_weightedMonomial2 μ).pderiv x₀).mono (Nat.sub_le _ _)).mul (v1 k₂ μ)
  obtain ⟨a, a3, hBLeW⟩ := l1.both hKeyFirst hDegBound.continuous_level_four_map hKeySecond
  obtain ⟨M, hMBound14, hProdNe10⟩ := (l1.mul hDegBound).exists_aux_bound_of_ack_estimates (mul_ne_zero a3 hBLeW)
  have hNonzero := nn _ (left_ne_zero_of_mul hProdNe10)
  exact ⟨M, hMBound14, hNonzero, (algebraicIndependent_and_minpoly _ _ a2.indicator2 hNonzero 0).1, exists_scalar_mul_integral_poly (v k₂) (fun μ x => ((v1 k₂ μ).hAnalytic2 x trivial).differentiableAt) (r1 k₂) _
    fun h => right_ne_zero_of_mul hProdNe10 ((evalNoneDeriv_apply _ _).trans (h _ hx)), _, r1 k₂ _, right_ne_zero_of_mul hProdNe10⟩

theorem scaleRoots_eval_relation {R : Type} [CommRing R] (c : ℕ → R) (f q : R) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), c m * (f * q) ^ m * q ^ (n - m) = q ^ n * ∑ m ∈ Finset.range (n + 1), c m * f ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  rw [Nat.add_sub_cancel_left]
  ring
theorem exists_homogeneous_derivative_relation [IsDomain (CoordinateRing5 Y 1 z)] [Fintype τ] {a : Option τ × κ → ℂ} (nn : hNLeMul3 Y z a) (ind : AlgebraicIndependent ℂ (someCoordinateClass Y z a))
    (pr : CoordsRationallyDetermined Y z a) {F : MvPolynomial (Option τ) ℂ} (f1 : F.IsHomogeneous d) (f2 : VanishesOnClosure Y z a F) (k : ℕ) (f : A → ℂ) (i : ℕ)
    (P Q : MvPolynomial κ ℂ) (hi : Int Y Set.univ k f z) (hP : P.IsHomogeneous (i + k)) (hQ : Q.IsHomogeneous i)
    (q0 : ∃ y ∈ Y, eval (z y) Q ≠ 0) (h : ∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) : ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) (aeval (L a) (pderiv none F)) = eval (z y) R := by
  let _ := (aeval (someCoordinateClass Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (CoordinateRing5 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) (CoordinateRing5 Y 1 z) := (faithfulSMul_iff_algebraMap_injective _ _).2 ind
  have : Algebra.IsIntegral (MvPolynomial τ ℂ) (CoordinateRing5 Y 1 z) := ⟨nn.int⟩
  have tr : ∀ H, (optionEquivLeft ℂ τ H).aeval (toCoordinateRing4 Y 1 z (L a none)) = toCoordinateRing4 Y 1 z (aeval (L a) H) := fun H => by
    refine (opt _ _ H).trans ?_
    rw [comp_aeval_apply]
    exact congrArg (aeval · H) (funext fun o => by cases o <;> rfl)
  have hQLe19 : toCoordinateRing4 Y 1 z Q ≠ 0 := fun e0 => by
    obtain ⟨y, hy, e⟩ := q0
    exact e ((cone_hom_eq_zero_iff_of_weightedHom hQ).1 e0 y hy)
  obtain ⟨r, hr⟩ := cond2 (P := MvPolynomial τ ℂ) (toCoordinateRing4 Y 1 z (L a none)) (fun i => toCoordinateRing4 Y 1 z (X i)) (fun T hT => gen (T.restrictScalars ℂ) hT) (fun i => by
    obtain ⟨g, h, hNe, e⟩ := pr i
    refine ⟨optionEquivLeft ℂ τ g, optionEquivLeft ℂ τ h, by rw [tr]; exact mt image_aeval_eq_zero_iff_vanishes.1 hNe, ?_⟩
    rw [tr, tr, ← map_mul, ← sub_eq_zero, ← map_sub, vanishes_iff_zero_on_closure]
    intro x hx
    rw [map_sub, map_mul, eval_aeval_linearForm, eval_aeval_linearForm, eval_X, e x hx, sub_self]) _ ((tr F).trans (image_aeval_eq_zero_iff_vanishes.2 f2)) (toCoordinateRing4 Y 1 z P) _ hQLe19 (by
    obtain ⟨H, h1, h2, h3⟩ := hi
    refine ⟨H.map (toCoordinateRing4 Y 1 z).toRingHom, h1.map _, ?_⟩
    have h4 : toCoordinateRing4 Y 1 z (∑ m ∈ Finset.range (H.natDegree + 1), H.coeff m * P ^ m * Q ^ (H.natDegree - m)) = 0 := by
      refine (cone_hom_eq_zero_iff_of_weightedHom (j := H.natDegree * (i + k)) (IsHomogeneous.sum _ _ _ fun m hm => ?_)).2 fun y hy => ?_
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
        convert ((h2 m).1.mul (hP.pow m)).mul (hQ.pow (H.natDegree - m)) using 1
        rw [hj, Nat.add_sub_cancel_left]
        ring
      · simp only [map_sum, map_mul, map_pow, ← h y hy]
        rw [scaleRoots_eval_relation, ← Polynomial.eval₂_eq_sum_range, h3 y hy, mul_zero]
    have h5 := congrArg (algebraMap _ (FractionRing (CoordinateRing5 Y 1 z))) h4
    have complement_mul_add := (map_ne_zero_iff _ (IsFractionRing.injective _ (FractionRing (CoordinateRing5 Y 1 z)))).2 hQLe19
    simp only [map_sum, map_mul, map_pow, map_zero] at h5
    rw [← div_mul_cancel₀ (algebraMap _ _ (toCoordinateRing4 Y 1 z P)) complement_mul_add, scaleRoots_eval_relation] at h5
    rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
    exact (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ complement_mul_add))
  obtain ⟨r, rfl⟩ := cone_hom_surjective r
  rw [← optionEquivLeft_pderiv_none5, tr, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, toCoordinateRing_eq_zero_iff, map_sub, sub_eq_zero] at hr
  refine ⟨_, homogeneousComponent_isHomogeneous _ r, fun y hy e => mul_right_cancel₀ e ?_⟩
  have h1 := congrArg (fun p => (p ⟨y, hy⟩).coeff (d - 1 + k + i)) hr
  rw [aeval_homogeneous Y 1 z ((aeval_linearForm_isHomogeneous a f1.pderiv).mul hP), map_mul (cone2 Y 1 z), Pi.mul_apply, aeval_homogeneous Y 1 z hQ, ← mul_assoc,
    Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow, cone_coeff2, Polynomial.coeff_X_pow,
    ite_eq_left (by omega), one_mul, map_mul, ← h y hy] at h1
  exact Eq.trans (by ring) h1

theorem coeff_aeval_pderiv_monomial_bound [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (μ : ExponentOfDegree (Option τ) d) (ν : κ →₀ ℕ) :
    ∃ c ≤ d * (Fintype.card κ * D + 1) ^ d, (aeval (L (M ·)) (pderiv none (normExponent μ))).coeff ν = (c : ℕ) := by
  let E : MvPolynomial κ ℕ := C (μ.1 none) * ∏ o, (∑ i, C (M (o, i)) * X i) ^ (μ.1 - Finsupp.single none 1 : _ →₀ ℕ) o
  refine ⟨E.coeff ν, le_trans (b := eval 1 E) ?_ ?_, ?_⟩
  · by_cases h : ν ∈ E.support
    · rw [eval_eq]
      simpa using Finset.single_le_sum (f := E.coeff) (fun _ _ => Nat.zero_le _) h
    · rw [notMem_support_iff.1 h]; exact Nat.zero_le _
  · simp only [E, map_mul, map_prod, map_pow, map_sum, eval_C, eval_X, Pi.one_apply, mul_one]
    refine Nat.mul_le_mul ((Finset.single_le_sum (f := μ.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans (sum_eq_degree μ).le) ?_
    conv_rhs => rw [← sum_eq_degree μ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun o _ => (Nat.pow_le_pow_left (Nat.le_succ_of_le ?_) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _))
    simpa using Finset.sum_le_card_nsmul Finset.univ _ D fun i _ => hM (o, i)
  · refine Eq.trans (congrArg (fun p : MvPolynomial κ ℂ => p.coeff ν) ?_) (coeff_map (Nat.castRingHom ℂ) E ν)
    rw [normExponent, pderiv_monomial, aeval_monomial, Finsupp.prod_pow]
    simp [E, L]

theorem hInput5 [Fintype τ] [DecidableEq τ] (M : Option τ × κ → ℕ) (D : ℕ) (hM : ∀ i, M i ≤ D) (w : ExponentOfDegree (Option τ) d → ℂ) {B : ℝ}
    (hw : ∀ μ, IsBoundedAlgebraic B (w μ)) (ν : κ →₀ ℕ) : IsBoundedAlgebraic (Fintype.card (ExponentOfDegree (Option τ) d) + (d + d * (Fintype.card κ * D)) + B)
      ((aeval (L (M ·)) (pderiv none (G w))).coeff ν) := by
  choose c c1 c2 using fun μ : ExponentOfDegree _ d => coeff_aeval_pderiv_monomial_bound M D hM μ ν
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Option τ) ℂ →ₗ[ℂ] ℂ, ∀ F, φ F = (aeval (L (M ·)) (pderiv none F)).coeff ν :=
    ⟨lcoeff ℂ ν ∘ₗ (aeval (L (M ·))).toLinearMap ∘ₗ (pderiv none).toLinearMap, fun _ => rfl⟩
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have := CramerKernelSpan.ratio_scalar_descends (B' := Fintype.card (ExponentOfDegree (Option τ) d) + (d + d * (Fintype.card κ * D))) Finset.univ (fun μ => c μ) w
    (fun μ _ => hw μ) ((Finset.sum_le_card_nsmul _ _ (d * (Fintype.card κ * D + 1) ^ d : ℝ) fun μ _ => by
      rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast c1 μ).trans (by
      rw [Finset.card_univ, nsmul_eq_mul, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      gcongr
      exacts [ex _, ex _, Real.add_one_le_exp _]))
  rw [← hφ, linear_map_combination_eq_dot]
  simpa only [hφ, c2, Int.cast_natCast, dotProduct] using this
theorem representativeOrZero {S : Set (κ → ℂ)} {x w : κ → ℂ} (h : x ∈ Submodule.span ℂ S) (h0 : w ⬝ᵥ x ≠ 0) : ∃ v ∈ S, w ⬝ᵥ v ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h0 (Submodule.span_induction (p := fun v _ => w ⬝ᵥ v = 0) hn ?_ ?_ ?_ h) <;> simp +contextual
theorem joint_consequence_of_inputs [Fintype τ] [DecidableEq τ] {e Δ Q N : ℕ} {B : ℝ} (h : Condition Y 1 z e Δ Q B) (hB : 0 ≤ B) (hQ : d ≤ Q) (M : Option τ × κ → ℕ)
    (D : ℕ) (hM : ∀ i, M i ≤ D) (hN : Fintype.card (ExponentOfDegree (Option τ) d) = N) (v : ExponentOfDegree _ d → ℂ) (hWitness : VanishesOnClosure Y z (M ·) (G v))
    (φ : _ →ₗ[ℂ] ℂ) (h0 : φ (G v) ≠ 0) : ∃ v : ExponentOfDegree _ d → ℂ, VanishesOnClosure Y z (M ·) (G v) ∧ φ (G v) ≠ 0 ∧ ∀ ν,
      IsBoundedAlgebraic (N + (d + d * (Fintype.card κ * D)) + N * (d * (Fintype.card κ * D + B) + N)) ((aeval (L (M ·)) (pderiv none (G v))).coeff ν) := by
  obtain ⟨S, sY, s1, s2⟩ := h.periodPoints2
  choose! l relativeMass l1 using s1
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have zc : ∀ y ∈ S, l y • z y ∈ transport2 Y 1 z := fun y hy P hP => hP _ ⟨y, sY hy, l y, by simp [_root_.funext_iff]⟩
  have sp := CramerKernelSpan.hSizeBound18 S _ (fun y (μ : ExponentOfDegree _ d) => eval (blockProjectionMatrix (M ·) (l y • z y)) (normExponent μ)) (d * (Fintype.card κ * D + B)) N
    (by positivity) (fun y μ => by
      rw [normExponent, eval_monomial, one_mul, Finsupp.prod_pow]
      refine CramerKernelSpan.mono (CramerKernelSpan.abelianProd _ _ (fun o => μ.1 o * (Fintype.card κ * D + B)) fun o _ => CramerKernelSpan.pow ?_ _) ?_
      · simpa [blockProjectionMatrix] using CramerKernelSpan.ratio_scalar_descends Finset.univ (fun i => M (o, i)) _ (fun i _ => l1 y y.2 i) (le_trans (by
          simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (M (o, i) : ℝ)) D fun i _ => Nat.cast_le.2 (hM _))
          (ex (Fintype.card κ * D)))
      · rw [← Finset.sum_mul, ← Nat.cast_sum, sum_eq_degree])
    ((Submodule.finrank_le _).trans (by simpa using hN.le)) v fun y => (eval_combination_eq_dot _ v).symm.trans (hWitness _ (zc y y.2))
  rw [linear_map_combination_eq_dot] at h0
  obtain ⟨w, ⟨hWidthBound, hPowLe56⟩, w0⟩ := representativeOrZero sp h0
  rw [← linear_map_combination_eq_dot] at w0
  refine ⟨w, image_aeval_eq_zero_iff_vanishes.1 ((cone_hom_eq_zero_iff_of_weightedHom (aeval_linearForm_isHomogeneous _ (combination_isHomogeneous w))).2 (s2 d hQ _ (aeval_linearForm_isHomogeneous _ (combination_isHomogeneous w)) fun y hy => ?_)), w0, fun ν => ?_⟩
  · have := (eval_combination_eq_dot _ w).trans (hWidthBound ⟨y, hy⟩)
    rw [blockProjection_smul, eval_smul_of_isHomogeneous11 (combination_isHomogeneous w)] at this
    rw [eval_aeval_linearForm]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (relativeMass y hy))
  · have := hInput5 M D hM w hPowLe56 ν
    rwa [hN] at this

theorem poly_le_pow_nine (N d k B W : ℝ) (n0 : 0 ≤ N) (d0 : 0 ≤ d) (hK6 : 0 ≤ k) (exists_injective_family_of_distinct_fibers : 0 ≤ B) (a1 : N ≤ W) (a2 : d ≤ W) (a3 : k ≤ W) (hBLeW : B ≤ W)
    (hTwoLeW : 2 ≤ W) : N + (d + d * (k * (N * d + (d + N * d)))) + N * (d * (k * (N * d + (d + N * d)) + B) + N) ≤ W ^ 9 := by
  have up : ∀ i ≤ 5, W ^ i ≤ W ^ 5 := fun i hi => pow_le_pow_right₀ (by linarith) hi
  have w0 : 0 ≤ W := by linarith
  calc _ ≤ W + (W + W * (W * (W * W + (W + W * W)))) + W * (W * (W * (W * W + (W + W * W)) + W) + W) := by gcongr
    _ = 2 * W ^ 1 + W ^ 2 + 2 * W ^ 3 + 3 * W ^ 4 + 2 * W ^ 5 := by ring
    _ ≤ 2 ^ 4 * W ^ 5 := by linarith [pow_nonneg w0 5, up 1 (by omega), up 2 (by omega), up 3 (by omega), up 4 (by omega)]
    _ ≤ W ^ 4 * W ^ 5 := by gcongr
    _ = _ := by ring

theorem degree_bound_statement_holds2 : denominatorBound := by
  classical
  refine fun e => ⟨((e + 1) ^ (e + 1) + 1) * (e + 2) * 9, fun A κ _ Y z Δ B hB h hs => ?_⟩
  generalize hE : (e + 1) ^ (e + 1) = E at h ⊢
  obtain ⟨d, hδ⟩ : ∃ d, (e + 1) * (Δ * (e + 1) ^ e) = d := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card (ExponentOfDegree (Option (Fin (e + 1))) d) = N := ⟨_, rfl⟩
  have d1 : d + 1 ≤ (Δ + 2) ^ (E + 1) := by
    have : E < (Δ + 2) ^ E := Nat.lt_pow_self (by omega)
    rw [← hδ, mul_left_comm, ← pow_succ', hE, pow_succ]
    nlinarith
  have d2 : ∀ j ≤ e + 2, (d + 1) ^ j ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := fun j hj =>
    (Nat.pow_le_pow_right (by omega) hj).trans (by rw [pow_mul]; exact Nat.pow_le_pow_left d1 _)
  have d3 := (hN ▸ card_baseFamily_le _ d).trans (d2 _ (by simp))
  have hDOne := d2 1 (by omega)
  have hPowLe := (Nat.pow_le_pow_left (by omega : d - 1 + 1 ≤ d + 1) e).trans (d2 e (by omega))
  have hLeSelfPow : Δ + 2 ≤ (Δ + 2) ^ ((E + 1) * (e + 2)) := Nat.le_self_pow (by positivity) _
  have c0 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have hWidthBound : (Δ + Fintype.card κ + B + 2 : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) :=
    le_self_pow₀ (by linarith) (by positivity)
  have hPowLe56 : (((Δ + 2) ^ ((E + 1) * (e + 2)) : ℕ) : ℝ) ≤ (Δ + Fintype.card κ + B + 2) ^ ((E + 1) * (e + 2)) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [pow_mul] at h
  rw [pow_mul, pow_mul (_ : ℝ)]
  generalize (Δ + 2) ^ ((E + 1) * (e + 2)) = U at *
  generalize (Δ + Fintype.card κ + B + 2 : ℝ) ^ ((E + 1) * (e + 2)) = W at *
  have hUNine : U + U * U ≤ U ^ 9 := le_trans (by nlinarith [Nat.mul_le_mul_right (U * U) (show 2 ≤ U by omega)])
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 9))
  rw [pow_one] at hDOne
  have hW := poly_le_pow_nine N d _ B W (Nat.cast_nonneg _) (Nat.cast_nonneg _) c0 hB (le_trans (Nat.cast_le.2 d3) hPowLe56)
    (le_trans (Nat.cast_le.2 (by omega : d ≤ U)) hPowLe56) (by linarith) (by linarith) (by linarith)
  choose 𝒟 e1 e2 using fun y : Y => show ∃ 𝒟 : MvPolynomial κ ℂ, eval (z y) 𝒟 ≠ 0 ∧ 𝒟.IsHomogeneous (d - 1) ∧
      (∀ μ, IsBoundedAlgebraic (W ^ 9) (𝒟.coeff μ)) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int Y Set.univ k f z → P.IsHomogeneous (i + k) →
      Q.IsHomogeneous i → (∃ y ∈ Y, eval (z y) Q ≠ 0) → (∀ y ∈ Y, f y * eval (z y) Q = eval (z y) P) → ∃ R : MvPolynomial κ ℂ,
      R.IsHomogeneous (d - 1 + k) ∧ ∀ y ∈ Y, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = eval (z y) R by
    obtain ⟨Φ, p1, p2, hTwoPowAck, hFourSmul, hQuintic⟩ := hs y y.2
    have : IsDomain (CoordinateRing5 Y 1 z) := cone_ring_isDomain h.exists_torsion_mul_eval_ne_zero ⟨y, y.2⟩
    rw [← closure_eq_homogeneous_vanishing, ← p2] at hQuintic
    obtain ⟨M, m1, hModelInput8, base_ad_cube_mul_vec, hDistinctBound, v, hMBound14, hProdNe10⟩ := exists_bounded_projection_with_nonzero_deriv h.deg p1 hFourSmul hQuintic (p2 ▸ hTwoPowAck) (fun P hP => hP _ ⟨y, y.2, 1, by simp [p2]⟩) hδ hN
    obtain ⟨w, t1, t2, hwSpec⟩ := joint_consequence_of_inputs h hB (by omega) M _ m1 hN v hMBound14 _ hProdNe10
    exact ⟨_, by rw [eval_aeval_linearForm, ← p2, ← evalNoneDeriv_apply]; exact t2, aeval_linearForm_isHomogeneous _ (combination_isHomogeneous w).pderiv, fun μ => CramerKernelSpan.mono (hwSpec μ) (by push_cast; exact hW),
      exists_homogeneous_derivative_relation hModelInput8 base_ad_cube_mul_vec hDistinctBound (combination_isHomogeneous w) t1⟩
  obtain ⟨m, m1, I, ⟨J, hFirstCond⟩, hSum⟩ := exists_max_rank_minor_basis (fun y q : Y => eval (z y) (𝒟 q)) (Δ * (d - 1 + 1) ^ e) fun r J hBound =>
    h.deg (d - 1) r (fun i => 𝒟 (J i)) (fun i => (e2 (J i)).1) hBound
  refine ⟨d - 1, m, 𝒟 ∘ J, le_trans (add_le_add (by omega) (m1.trans (Nat.mul_le_mul (by omega) hPowLe))) hUNine, fun y hy => ?_,
    fun j => e2 (J j)⟩
  obtain ⟨c, hc⟩ := hSum J hFirstCond ⟨y, hy⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hc ⟨y, hy⟩).symm.trans_ne (e1 ⟨y, hy⟩))
  exact ⟨j, right_ne_zero_of_mul hj⟩

end PureShimura2.SubdataAndModularForms.FieldPredicate2
