/- Reading edition
Studies linear combinations of coordinate functions, proving their homogeneity, Wronskian
weight, generation of subalgebras, and existence of integral combinations, including
generic ones and normalized combinations whose Wronskian is nonzero.
-/

import P.PureShimura.C.ChartLocalInverseAndCoveringMaps
import P.PureShimura.P.PolynomialGrowthAndOptionCoefficientLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.K
open Matrix MvPolynomial W W.Closure4 A Filter Topology

variable {D : Datum2} {M w r Δ Y : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {y : Vec2 D.n ℝ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ}
  {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : Vec2 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
  {A A' : Fin (domainComplexDimension D + 1) → Fin r → ℂ}
def linearForm12 (ι : Fin r → σ) (a : Fin r → ℂ) : MvPolynomial σ ℂ := ∑ i, C (a i) * X (ι i)
abbrev linearCoordinates (z : Vec2 D.n ℝ → Fin r → ℂ) (A : Fin (domainComplexDimension D + 1) → Fin r → ℂ) (x : Vec2 D.n ℝ) (j : Fin (domainComplexDimension D + 1)) : ℂ := ∑ i, A j i * z x i
def IntegralOverCoordinates (z : Vec2 D.n ℝ → Fin r → ℂ) (A : Fin (domainComplexDimension D + 1) → Fin r → ℂ) : Prop := ∀ i, Int D.X Set.univ 1 (z · i) (linearCoordinates z A)
theorem eval_linearCombo (a : Fin r → ℂ) (v : σ → ℂ) : eval v (linearForm12 ι a) = ∑ i, a i * v (ι i) := by
  simp [linearForm12]
theorem linear_combo_homogeneous (ι : Fin r → σ) (a : Fin r → ℂ) : (linearForm12 ι a).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ 1 fun i _ => (isHomogeneous_X ℂ _).C_mul _
theorem depth4.x (S : depth4 M w z wt u ι) (i : Fin r) : IsWeightedHomogeneous wt (X (ι i) : MvPolynomial σ ℂ) 1 := by
  exact S.one i ▸ isWeightedHomogeneous_X ℂ wt (ι i)
theorem depth4.linearForm12 (S : depth4 M w z wt u ι) (a : Fin r → ℂ) : IsWeightedHomogeneous wt (linearForm12 ι a) 1 := by
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => (S.x i).C_mul _
theorem basis_self_weighted_system (E : CoordinateRankEmbedding D M w z Δ) : depth4 M w z 1 z id := by
  exact ⟨fun i => (mul_one w).symm ▸ E.coordForm i, fun _ => rfl, fun _ _ => rfl⟩
theorem combination_homogeneous (E : CoordinateRankEmbedding D M w z Δ) (A : Fin (domainComplexDimension D + 1) → Fin r → ℂ) (j : Fin (domainComplexDimension D + 1)) : D.IsAutomorphicForm M w (linearCoordinates z A · j) := by
  exact homogeneous_sum2 _ fun i _ => homogeneous_const_mul _ (E.coordForm i)
theorem wronskian_combination_homogeneous (pr : SubdataAndModularForms.QuotientGrowthBound) (E : CoordinateRankEmbedding D M w z Δ) (hβ : ExpansionTermIndex D β) (A : Fin (domainComplexDimension D + 1) → Fin r → ℂ) :
    D.IsAutomorphicForm M (w * (domainComplexDimension D + 1) + 1) (directionalJetDet D β (linearCoordinates z A)) := by
  exact (pr D M w _ (linearCoordinates z A) β id E.pos.2.1 E.pos.2.2.1 (combination_homogeneous E A) hβ).1
theorem subalgebra_eq_top_of_generators2 {M' : ℕ} (E : CoordinateRankEmbedding D M w z Δ) (M0 : 0 < M') (S : depth4 M' w z wt u ι) (h : IntegralOverCoordinates z A) (T : Subalgebra ℂ (CoordinateRing5 D.X wt u))
    (hT : approxClosure T) (hs : ∀ j, toCoordinateRing4 D.X wt u (linearForm12 ι (A j)) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => mem_of_integral_homogeneous (a := 1) (k := wt o) S.x ((one_mul (wt o)).symm ▸ isWeightedHomogeneous_X ℂ wt o) ?_ hT fun i =>
    mem_of_integral_homogeneous (a := 1) (k := 1) (fun j => S.linearForm12 (A j)) (S.x i) ?_ hT hs
  · simpa only [eval_X, S.eq] using E.int M' _ _ M0 (S.coordForm o)
  · simpa only [eval_X, S.eq, eval_linearCombo] using h i
variable (c : complementDigitSum D β cd) (E : CoordinateRankEmbedding D M w z Δ)
include c E
theorem complementDigitSum.squareZeroMap {M' : ℕ} (S : depth4 M' w z wt u ι) (hd : DegreeBound4 D.X wt u (domainComplexDimension D) Y)
    (h : ∀ T, approxClosure T → (∀ j, toCoordinateRing4 D.X wt u (linearForm12 ι (A j)) ∈ T) → ∀ x, x ∈ T) {f : MvPolynomial σ ℂ} {k : ℕ}
    (hf : IsWeightedHomogeneous wt f k) : ∃ n ≤ Y * (domainComplexDimension D + 1) ^ domainComplexDimension D, ∃ H, polynomialGrowthLiftSubring k n H ∧
      (∀ F, toCoordinateRing4 D.X wt u (aeval (fun o : Option _ => o.elim f fun j => linearForm12 ι (A j)) F) = 0 ↔ H ∣ F) ∧
      (∀ j F, IsWeightedHomogeneous (optionWeights k) F j →
        ((∀ y ∈ D.X, eval (fun o : Option _ => o.elim (eval (u y) f) (linearCoordinates z A y)) F = 0) ↔ H ∣ F)) ∧
      ∀ p, eval p H = 0 → ∃ v ∈ transport2 D.X wt u, eval v f = p none ∧ ∀ j, ∑ i, A j i * v (ι i) = p (some j) := by
  have := c.hermitianDomain2 S.coordForm
  obtain ⟨J, hIndexJ⟩ := E.theta_tangent_eq_zero_of_proportional β c.bs _ EntrywiseAnalyticAt.P.base_point_mem_domain
  have hg : ∀ o : Option (Fin (domainComplexDimension D + 1)), IsWeightedHomogeneous wt (o.elim f fun j => linearForm12 ι (A j)) (optionWeights k o) := fun o => by
    cases o
    exacts [hf, S.linearForm12 _]
  obtain ⟨-, n, n1, H, h1, h2⟩ := ModelValuationsAndHeights.A.squareZeroMap hd _ ((algebraicIndependent_iff2 fun j => S.x (J j)).2 (by
    simpa only [eval_X, S.eq] using c.indicator2 (fun j => (E.coordForm (J j)).1.1) EntrywiseAnalyticAt.P.base_point_mem_domain hIndexJ)) k _ hg h
  refine ⟨n, n1, H, h1, h2, fun j F hF => ?_, fun p hp => ?_⟩
  · rw [← h2, cone_hom_eq_zero_iff_of_weightedHom (estimates6.weightedHomogeneous_aeval hg hF)]
    refine forall₂_congr fun y _ => Eq.congr_left ((congrArg (fun x => eval x F) (funext fun o => ?_)).trans (eval_aeval13 _ _ F).symm)
    cases o <;> simp only [Option.elim, eval_linearCombo, S.eq]
  · obtain ⟨v, v1, v2⟩ := up _ (fun T hT hs => h T hT fun j => hs (some j)) p fun F hF => by
      obtain ⟨G, rfl⟩ := (h2 F).1 hF
      rw [map_mul, hp, zero_mul]
    exact ⟨v, v1, v2 none, fun j => (eval_linearCombo _ _).symm.trans (v2 (some j))⟩
theorem complementDigitSum.bounds_pull (h : ∀ T, approxClosure T → (∀ j, toCoordinateRing4 D.X 1 z (linearForm12 id (A j)) ∈ T) → ∀ x, x ∈ T) : IntegralOverCoordinates z A := by
  intro i
  obtain ⟨n, -, H, h1, -, h2, -⟩ := c.squareZeroMap E (basis_self_weighted_system E) (indexWeight E E.pos.2.1 E.pos.2.2.2.1 (basis_self_weighted_system E).coordForm le_rfl) h ((basis_self_weighted_system E).x i)
  exact h1.int (by simpa using (h2 _ H h1.hom).2 dvd_rfl)
theorem complementDigitSum.exists_integral_combination : ∃ A, IntegralOverCoordinates z A := by
  have := c.hermitianDomain2 (basis_self_weighted_system E).coordForm
  have e : ∀ (N : Fin (domainComplexDimension D + 1) → Fin r → ℤ) j, toCoordinateRing4 D.X 1 z (linearForm12 id fun i => N j i) = ignoreExtra N (fun i => toCoordinateRing4 D.X 1 z (X i)) j :=
    fun N j => by simp [linearForm12, ignoreExtra]
  obtain ⟨N, -, h⟩ := proj (τ := Fin (domainComplexDimension D + 1)) (fun i => toCoordinateRing4 D.X 1 z (X i)) _ (fun N i => by
    obtain ⟨F, hFSpec, f1, -, f2⟩ := count2 (indexWeight E E.pos.2.1 E.pos.2.2.2.1 (basis_self_weighted_system E).coordForm le_rfl) 1
      (fun o => o.elim (X i) fun j => linearForm12 id fun i => N j i) fun o => by
        cases o
        exacts [(basis_self_weighted_system E).x i, (basis_self_weighted_system E).linearForm12 _]
    rw [show (fun o : Option (Fin (domainComplexDimension D + 1)) => o.elim 1 fun _ => 1) = 1 from funext fun o => by cases o <;> rfl] at f1
    exact ⟨F, hFSpec, f1, by simpa only [e] using aeval_option_map_eq_zero _ (toCoordinateRing_eq_zero_iff.2 f2)⟩) Finset.univ
  exact ⟨fun j i => N j i, c.bounds_pull E fun T hT hs => gen T fun i => h T hT (fun j => e N j ▸ hs j) i (Finset.mem_univ i)⟩
theorem complementDigitSum.exists_generic_polynomial_for_integral (hY : Δ * M ^ D.n ^ 2 * w ^ domainComplexDimension D ≤ Y) (h : IntegralOverCoordinates z A) : ∃ q : MvPolynomial (Fin (domainComplexDimension D + 1) × Fin r) ℂ,
    eval A.uncurry q ≠ 0 ∧ q.totalDegree ≤ Y * (r * (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D) + 1 + 1) ^ domainComplexDimension D * 1 ∧
      ∀ A' : Fin (domainComplexDimension D + 1) → Fin r → ℂ, eval A'.uncurry q ≠ 0 → IntegralOverCoordinates z A' := by
  have := c.hermitianDomain2 (basis_self_weighted_system E).coordForm
  have hd := indexWeight E E.pos.2.1 E.pos.2.2.2.1 (basis_self_weighted_system E).coordForm hY
  have h1 : ∀ i, toCoordinateRing4 D.X 1 z (X i) ^ (Y * (domainComplexDimension D + 1) ^ domainComplexDimension D) ∈ Ideal.span (Set.range fun j => toCoordinateRing4 D.X 1 z (linearForm12 id (A j))) := fun i => by
    obtain ⟨n, n1, H, h1, h2, -⟩ := c.squareZeroMap E (basis_self_weighted_system E) hd (subalgebra_eq_top_of_generators2 E E.pos.2.1 (basis_self_weighted_system E) h) ((basis_self_weighted_system E).x i)
    exact Ideal.pow_mem_of_pow_mem _ (h1.scale2 one_pos _ _ (aeval_option_map_eq_zero _ ((h2 H).2 dvd_rfl))) n1
  generalize Y * (domainComplexDimension D + 1) ^ domainComplexDimension D = n at h1
  obtain ⟨q, hQLe19, complement_mul_add, hqBound⟩ := exists_finite_valuation_conditions hd (fun a j => linearForm12 id (a.curry j)) (fun _ => 1) (fun _ _ => (basis_self_weighted_system E).linearForm12 _) 1 (fun y _ j =>
    ⟨linearForm12 (Prod.mk j) (z y), (linear_combo_homogeneous _ _).totalDegree_le, fun a => by simp [eval_linearCombo, mul_comm]⟩) (r * n + 1) (fun _ => by omega)
    A.uncurry (mem_ideal_of_weightedHomogeneous _ n _ h1 (by simp))
  exact ⟨q, hQLe19, complement_mul_add, fun A' h' => c.bounds_pull E (subalgebra_eq_top_of_generators (g := fun j => linearForm12 id (A' j)) (fun _ => (basis_self_weighted_system E).linearForm12 _) (r * n) (hqBound A'.uncurry h'))⟩
theorem complementDigitSum.exists_integral_completion_of_dot_one (hy : y ∈ D.X) (a : Fin r → ℂ) (ha : a ⬝ᵥ z y = 1) : ∃ l : Fin (domainComplexDimension D) → Fin r → ℂ,
    IntegralOverCoordinates z (Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a) := by
  have := c.hermitianDomain2 (basis_self_weighted_system E).coordForm
  obtain ⟨A, hA⟩ := c.exists_integral_combination E
  have h0 := subalgebra_eq_top_of_generators2 E E.pos.2.1 (basis_self_weighted_system E) hA
  obtain ⟨n, -, H, h1, h2, -⟩ := c.squareZeroMap E (basis_self_weighted_system E) (indexWeight E E.pos.2.1 E.pos.2.2.2.1 (basis_self_weighted_system E).coordForm le_rfl) h0 ((basis_self_weighted_system E).linearForm12 a)
  obtain ⟨p, -, hp⟩ := exists_bounded_coeffs_det_ne_zero _ (mul_ne_zero (X_ne_zero 0) (coeff_zero_ne_zero_of_kernel
    (fun e => h1.mon.ne_zero (by rw [e, map_zero])) h2 fun e => by
      have := (cone_hom_eq_zero_iff_of_weightedHom ((basis_self_weighted_system E).linearForm12 a)).1 e y hy
      rw [eval_linearCombo] at this
      exact one_ne_zero (ha.symm.trans this)))
  generalize (fun i => (p i : ℂ)) = x at hp
  rw [map_mul, eval_X, eval_coeff_zero_option_equiv] at hp
  let L : (Fin r → ℂ) →ₗ[ℂ] CoordinateRing5 D.X 1 z := Fintype.linearCombination ℂ fun i => toCoordinateRing4 D.X 1 z (X i)
  have hL : ∀ a, toCoordinateRing4 D.X 1 z (linearForm12 id a) = L a := fun a => by simp [linearForm12, L, Fintype.linearCombination_apply, ← smul_eq_C_mul]
  have h3 := h1.hom
  rw [show optionWeights 1 = 1 from funext fun o => by cases o <;> rfl] at h3
  refine ⟨fun j => x 0 • A j.succ - x j.succ • A 0, c.bounds_pull E fun T hT hs => h0 T hT ?_⟩
  simp only [hL] at hs ⊢
  have h4 : ∀ j, x 0 • L (A j) - x j • L (A 0) ∈ T := fun j => by
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa using T.add_mem (hs j.succ) (T.smul_mem (hs 0) ((x 0 • A j.succ - x j.succ • A 0) ⬝ᵥ z y))
  have h5 : L (A 0) ∈ T := by
    refine one2 h3 _ (right_ne_zero_of_mul hp) T hT (fun o => o.elim (x 0 • L a) fun j => x 0 • L (A j) - x j • L (A 0))
      (fun o => by cases o; exacts [T.smul_mem (hs 0) _, h4 _]) _ ?_
    have hAlgInd := estimates6.eval_scale_homogeneous (algebraMap ℂ _) h3 (algebraMap ℂ _ (x 0)) fun o : Option _ =>
      toCoordinateRing4 D.X 1 z (o.elim (linearForm12 id a) fun j => linearForm12 id (A j))
    rw [← aeval_def, ← aeval_def, ← comp_aeval_apply, (h2 H).2 dvd_rfl, mul_zero] at hAlgInd
    refine Eq.trans (congrArg (fun x => aeval x H) (funext fun o => ?_)) hAlgInd
    cases o <;> simp [hL, Algebra.smul_def]
  exact fun j => mem_of_smul_mem2 T (c := x 0) (left_ne_zero_of_mul hp) (by simpa using T.add_mem (h4 j) (T.smul_mem h5 (x j)))
set_option maxHeartbeats 800000 in
theorem complementDigitSum.exists_normalized_integral_combination (pr : SubdataAndModularForms.QuotientGrowthBound) (sd : DenseTransverseLinearMaps) (hy : y ∈ D.X) : ∃ A, IntegralOverCoordinates z A ∧ linearCoordinates z A y = Fin.cons 1 0 ∧ IsSmallAtCusp M z 1 (linearCoordinates z A · 0) ∧
    ∀ x ∈ D.X, (∀ j : Fin (domainComplexDimension D), linearCoordinates z A x j.succ = 0) → linearCoordinates z A x 0 ≠ 0 → directionalJetDet D β (linearCoordinates z A) x ≠ 0 := by
  obtain ⟨a, ha, hd⟩ : ∃ a : Fin r → ℂ, a ⬝ᵥ z y = 1 ∧ IsSmallAtCusp M z 1 fun x => a ⬝ᵥ z x := by
    obtain ⟨a, h1, h2⟩ := E.exists_uniform_bound8 y hy
    refine ⟨(a ⬝ᵥ z y)⁻¹ • a, by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h1], fun ε ε0 => ?_⟩
    obtain ⟨K, hKPos, hKSpec, hKBound⟩ := h2 _ (mul_pos (norm_pos_iff.2 h1) ε0)
    refine ⟨K, hKPos, hKSpec, fun x hx => ?_⟩
    beta_reduce
    rw [smul_dotProduct, norm_smul, norm_inv, pow_one, inv_mul_le_iff₀ (norm_pos_iff.2 h1), ← mul_assoc]
    exact hKBound x hx
  have hSpec := fun i => (E.coordForm i).1.1
  let B : (Fin (domainComplexDimension D) → Fin r → ℂ) → Fin (domainComplexDimension D + 1) → Fin r → ℂ := fun l => Fin.cons a fun j => l j - (l j ⬝ᵥ z y) • a
  let ζ : Vec2 D.n ℝ → Fin r → ℂ := fun x => z x - (a ⬝ᵥ z x) • z y
  have e1 : ∀ l x (j : Fin (domainComplexDimension D)), linearCoordinates z (B l) x j.succ = ∑ i, l j i * ζ x i := fun l x j => by
    show (l j - (l j ⬝ᵥ z y) • a) ⬝ᵥ z x = l j ⬝ᵥ (z x - (a ⬝ᵥ z x) • z y)
    rw [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  have hZetaMem : ∀ i, D.IsHolomorphicAtIdentity (ζ · i) := fun i => (holomorphicAtIdentitySubalgebra D).sub_mem (hSpec i) ((holomorphicAtIdentitySubalgebra D).mul_mem (combination_homogeneous E (B 0) 0).1.1 ((holomorphicAtIdentitySubalgebra D).algebraMap_mem _))
  have hZetaZero3 : ζ y = 0 := by simp [ζ, ha]
  have hNonvanish : ∀ l, ∀ x ∈ D.X, (∀ j : Fin (domainComplexDimension D), linearCoordinates z (B l) x j.succ = 0) → linearCoordinates z (B l) x 0 ≠ 0 →
      (∀ ξ, of l *ᵥ fderiv ℂ (fun v => ζ (point2 D β v)) (cd x) ξ = 0 → ξ = 0) → directionalJetDet D β (linearCoordinates z (B l)) x ≠ 0 := fun l x hx h1 h2 h3 => by
    refine (det_ne_zero_iff_trivial_kernel _ _).2 fun t ξ h => ?_
    have h4 := h3 ξ (funext fun j => by
      have := h j.succ
      simp only [h1, zero_mul, zero_add] at this
      simp only [e1, c.derivation_linear_combination hZetaMem _ hx, Finset.sum_mul, mul_assoc] at this
      simpa only [mulVec, dotProduct, of_apply, c.fderiv_chart_eq_sum_derivations hZetaMem hx, Finset.mul_sum, Pi.zero_apply] using Finset.sum_comm.trans this)
    exact ⟨by simpa [h4, h2] using h 0, h4⟩
  have hBDiff : ∀ j i, Differentiable ℂ fun l => B l j i := fun j i => by
    cases j using Fin.cases <;> simp only [B, Fin.cons_zero, Fin.cons_succ, dotProduct] <;> fun_prop
  obtain ⟨l₀, h0⟩ := c.exists_integral_completion_of_dot_one E hy a ha
  obtain ⟨q, hQLe19, -, complement_mul_add⟩ := c.exists_generic_polynomial_for_integral E le_rfl h0
  obtain ⟨l₁, h1⟩ : ∃ l, directionalJetDet D β (linearCoordinates z (B l)) y ≠ 0 := by
    obtain ⟨J, hIndexJ⟩ := E.theta_tangent_eq_zero_of_proportional β c.bs y hy
    obtain ⟨g, hg⟩ := (fderiv ℂ (fun v => ζ (point2 D β v)) (cd y)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun ξ h => ((det_ne_zero_iff_trivial_kernel _ _).1 hIndexJ (-∑ i, directionalDeriv D (β i) (linearCoordinates z (B 0) · 0) y * ξ i) ξ fun j => by
        have h2 := (c.fderiv_chart_eq_sum_derivations hZetaMem hy ξ (J j)).symm.trans (congrFun h (J j))
        have h3 : ∀ i, directionalDeriv D (β i) (ζ · (J j)) y = directionalDeriv D (β i) (z · (J j)) y - directionalDeriv D (β i) (linearCoordinates z (B 0) · 0) y * z y (J j) := fun i =>
          (c.hasDerivAt_coordinate_shift (hZetaMem _) hy i).unique ((c.hasDerivAt_coordinate_shift (hSpec _) hy i).sub ((c.hasDerivAt_coordinate_shift (combination_homogeneous E (B 0) 0).1.1 hy i).mul_const _))
        simp only [h3, sub_mul, Finset.sum_sub_distrib, mul_right_comm _ (z y (J j)), ← Finset.sum_mul] at h2
        exact Eq.trans (by simp only [Function.comp]; ring) h2).2)
    exact ⟨LinearMap.toMatrix' g, hNonvanish _ y hy (fun j => (e1 _ y j).trans (by simp [hZetaZero3])) (ha.trans_ne one_ne_zero) fun ξ h =>
      (LinearMap.congr_fun hg ξ).symm.trans ((LinearMap.toMatrix'_mulVec g _).symm.trans h)⟩
  have d1 : Differentiable ℂ fun l => eval (B l).uncurry q := by
    simp only [eval_eq', Function.uncurry]
    fun_prop
  have d2 : Differentiable ℂ fun l => directionalJetDet D β (linearCoordinates z (B l)) y := by
    simp only [c.wronskian_linear_combination hSpec _ hy]
    fun_prop
  obtain ⟨l, l1, hlMem, hlOpen⟩ := (sd _ _ _ (fun v => ζ (point2 D β v)) c.op (differentiableOn_pi.2 fun i => c.holomorphic.1 (hZetaMem i))).exists_mem_open
    ((isOpen_ne_fun d1.continuous continuous_const).inter (isOpen_ne_fun d2.continuous continuous_const)) (both d1 d2 hQLe19 h1)
  refine ⟨B l, complement_mul_add _ hlMem, funext fun j => ?_, hd, fun x hx h2 h3 => ?_⟩
  · cases j using Fin.cases
    exacts [ha, (e1 _ y _).trans (by simp [hZetaZero3])]
  by_cases h4 : ζ x = 0
  · obtain ⟨γ, hγ, rfl⟩ := E.sep y hy x hx ⟨_, h3, sub_eq_zero.1 h4⟩
    rw [(wronskian_combination_homogeneous pr E c.bs _).2 γ hγ y hy]
    exact mul_ne_zero (pow_ne_zero _ (ne_zero_pow E.pos.2.2.2.1.ne' ((c.idx5 E hγ).1 y hy))) hlOpen
  · refine hNonvanish l x hx h2 h3 (l1 _ (c.inv x hx).1 ?_ ?_) <;> simp only [(c.inv x hx).2]
    exacts [h4, funext fun j => (e1 l x j).symm.trans (h2 j)]

end PureShimura2.ModelValuationsAndHeights.K
