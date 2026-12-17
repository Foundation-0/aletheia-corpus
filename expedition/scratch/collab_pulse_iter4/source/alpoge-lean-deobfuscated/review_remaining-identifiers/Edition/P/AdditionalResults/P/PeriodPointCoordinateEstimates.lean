/- Reading edition
Relates the complex period point built from chart coordinates to its real and imaginary
parts, bounds width quantities near the point, and combines these estimates to produce an
analytic inverse chart with controlled derivative.
-/

import P.AdditionalResults.T.TowerBoundReductionHypotheses
import P.AdditionalResults.C.ContractionPerturbationInverse
import P.AdditionalResults.A.AnalyticCalculusAndBlockMatrices

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.GraphParametrization
open Siegel2 Finset Matrix Complex Metric PfaffianCounting.A
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords)
open Siegel2.N (isSiegelReduced)
open scoped ContDiff
variable {g : ℕ}

theorem towerConstant_bounds (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ levelBoundConstant g ∧ (7 * g + 1 : ℝ) ^ g ≤ levelBoundConstant g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ levelBoundConstant g ∧ (16 : ℝ) ≤ levelBoundConstant g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ levelBoundConstant g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (composed_coordinate_bound_le_ack g).1
  have h2 : 2 ^ 4 ≤ levelBoundConstant g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ levelBoundConstant g := (composed_coordinate_bound_le_ack g).1
  have h4 : _ ≤ levelBoundConstant g := (composed_coordinate_bound_le_ack g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem sym_norm_le (v : Point3 g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem sym_symm (v : Point3 g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sym_norm_le v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [sym_norm_le v h.le]; exact dif_neg h.not_ge

theorem exists_coord_of_sym (i j : Fin g) : ∃ p, ∀ v : Point3 g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => sym_norm_le v h⟩) fun h => ⟨_, fun v => (sym_symm v i j).trans (sym_norm_le v h)⟩

theorem periodPoint_re (t : KernelTestBounds g → ℝ) (p : archimedeanSum g) : (signMatrix t p).re = leftParameter p t := by simp [signMatrix]
theorem periodPoint_im (t : KernelTestBounds g → ℝ) (p : archimedeanSum g) : (signMatrix t p).im = gramEntry p.1.1 p.1.2 t := by simp [signMatrix]

theorem periodPoint_eq_of_coords {t : KernelTestBounds g → ℝ} {u : Point3 g} (h1 : ∀ p, leftParameter p t = (u p).re) (h2 : ∀ i j, i ≤ j → gramEntry i j t = coordFunction u i j) : signMatrix t = u :=
  funext fun p => Complex.ext ((periodPoint_re t p).trans (h1 p)) ((periodPoint_im t p).trans ((h2 _ _ p.2).trans (congrArg im (sym_norm_le u p.2))))

theorem abs_imag_sub_le_of_mem_ball {t : KernelTestBounds g → ℝ} {v : Point3 g} {ρ : ℝ} (h : v ∈ closedBall (signMatrix t) ρ) (i j : Fin g) : |coordFunction v i j - gramEntry i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [coordFunction, sym_symm, gramEntry, gramForm_symm] at this
  rw [coordFunction, sym_norm_le v l, ← periodPoint_im t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - signMatrix t) _).trans (mem_closedBall_iff_norm.1 h))

theorem mem_domain_of_mem_small_ball {t : KernelTestBounds g → ℝ} {v : Point3 g} (h : v ∈ closedBall (signMatrix t) (1 / (levelBoundConstant g : ℝ) ^ 3)) :
    v ∈ LevelFunction g ∧ ∀ i, inverseDiagonal i t ≤ 2 * coordFunction v i i := by
  obtain ⟨a, b, c, d⟩ := controlled_approx_of_same_point (Y := coordFunction v) (wittVariables t) (one_le_pow₀ (by norm_num)) (inverse_diagonal_bounds t) (towerConstant_bounds g).1 (abs_imag_sub_le_of_mem_ball h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - signMatrix t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (levelBoundConstant g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(towerConstant_bounds g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, periodPoint_re] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (leftParameter p t), show |leftParameter p t| < 1 from abs_scaledArctan_lt_one _]

theorem width_le_of_entry_bound {v Δ : Point3 g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : archimedeanSum g, ‖Δ p‖ ≤ a * min (coordFunction v p.1.1 p.1.1) (coordFunction v p.1.2 p.1.2) ^ 2) :
    normalizedDeviationSum v Δ ≤ (levelBoundConstant g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_upperPairs_le g)).trans ?_) a0
  have h1 := (towerConstant_bounds g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ levelBoundConstant g := by nlinarith
  push_cast
  nlinarith

theorem scaled_width_le_half {v Δ : Point3 g} (hWitness : v ∈ LevelFunction g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (levelBoundConstant g : ℝ) ^ 4 * normalizedDeviationSum v Δ ≤ 1 / 2 * a := by
  have hPos13 : (0 : ℝ) < levelBoundConstant g := by linarith [(towerConstant_bounds g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (width_le_of_entry_bound (a := a * (levelBoundConstant g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ hPos13.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (hWitness.1 _).le (hWitness.1 _).le))

theorem periodPoint_analytic (p : archimedeanSum g) : ContDiff ℝ ω fun t => signMatrix t p :=
  contDiff_of_re_im (by simp only [periodPoint_re]; exact contDiff_of_mem_pow_span (chartFunctions_chain_and_analytic g).2 (pow_span_arctan_le_chart (scaled_arctan_mem_W_pow_one (.inl p))))
    (by simp only [periodPoint_im]; exact contDiff_of_mem_pow_span (chartFunctions_chain_and_analytic g).2 (sub2 (List.subset_append_right _ (hCoordBounds g)) (mem_pow_three p.1.1 p.1.2)))

theorem exists_analytic_solution_and_fderiv_bound {ψ : Point3 g → Point3 g} {δ : archimedeanSum g → Point3 g → Point3 g} (hs : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ LevelFunction g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (KernelTestBounds g → ℝ) → Point3 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ LevelFunction g ∧ T t + ψ (T t) = signMatrix t) ∧
      (∀ p, isSiegelReduced p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => signMatrix t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (leftParameter p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nu2 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (hIdem4 (k + 1)) t ξ| ≤ Λ) → normalizedDeviationSum (T t) (fderiv ℝ T t ξ) ≤ (levelBoundConstant g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, hParameterBound, hDegreeBound, hPeriod⟩ := towerConstant_bounds g
  have hPos13 : (0 : ℝ) < levelBoundConstant g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have hGCastNonneg : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ levelBoundConstant g := by nlinarith
  have hThreeGAddOneLe : 3 * (g : ℝ) + 1 ≤ levelBoundConstant g := by nlinarith
  have e0 : 0 < 1 / (levelBoundConstant g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (levelBoundConstant g : ℝ) ^ 3 = levelBoundConstant g * (1 / (levelBoundConstant g : ℝ) ^ 4) := by field_simp
  have e2 : (levelBoundConstant g : ℝ) ^ 2 * ((levelBoundConstant g : ℝ) ^ 2 * (1 / (levelBoundConstant g : ℝ) ^ 4)) = 1 := by field_simp
  have hPsiAnalytic : ∀ v ∈ LevelFunction g, AnalyticAt ℂ ψ v := fun v hWitness => AnalyticAt.pi fun p => (hs p v hWitness).1
  have dp : ∀ v ∈ LevelFunction g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (levelBoundConstant g : ℝ) ^ 4 * normalizedDeviationSum v Δ := fun v hWitness Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v hWitness).1.differentiableAt]
    exact (hs p v hWitness).2.2 Δ
  have hf : ∀ v ∈ LevelFunction g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v hWitness Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v hWitness Δ p).trans (scaled_width_le_half hWitness (norm_nonneg _) (norm_le_pi_norm Δ))
  have hPsiNormLe : ∀ v ∈ LevelFunction g, ‖ψ v‖ ≤ 1 / (levelBoundConstant g : ℝ) ^ 4 := fun v hWitness => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v hWitness).2.1
  obtain ⟨τ, hτ⟩ := inv2 (R := LevelFunction g) (ψ := ψ) (ρ := 1 / (levelBoundConstant g : ℝ) ^ 3) (by positivity) fun v hWitness =>
    ⟨hPsiAnalytic v hWitness, (hPsiNormLe v hWitness).trans (by rw [e1]; nlinarith), hf v hWitness⟩
  replace hτ := fun t => hτ (signMatrix t) fun v hWitness => (mem_domain_of_mem_small_ball hWitness).1
  have hSignMatrixContDiff : ContDiff ℝ ω (signMatrix (g := g)) := contDiff_pi.2 periodPoint_analytic
  have hTauCompRegular := contDiff_analytic_comp (fun t => (hτ t).1) hSignMatrixContDiff
  have hTauPoint := fun t => mem_domain_of_mem_small_ball (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (signMatrix t)) t ξ + fderiv ℂ ψ (τ (signMatrix t)) (fderiv ℝ (fun t => τ (signMatrix t)) t ξ) =
      fun k => fderiv ℝ (fun t => signMatrix t k) t ξ := fun t ξ => by
    have d := hTauCompRegular.differentiable (by simp) t
    have c := fderiv_complex_comp_real (T := fun t => τ (signMatrix t)) (hPsiAnalytic _ (hTauPoint t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => signMatrix t) t = _ from fderiv_pi fun p => (periodPoint_analytic p).differentiable (by simp) t]
    rfl
  refine ⟨_, hTauCompRegular, fun t => ⟨(hTauPoint t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => eq_of_add_contraction_eq (hf _ (hTauPoint t).1) ?_, fun t ξ Λ hLambda h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, hCoordInput, hPointCondition, hPointBound, a7⟩
    have sp : sym (upperTriangularCoords p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => sym_norm_le _ h) fun h =>
      (sym_symm _ i j).trans ((sym_norm_le _ h).trans (s1.apply i j))
    have u : UnitTriangular ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have hCoordEq : ∀ i j, coordFunction (upperTriangularCoords p) i j = weightedGramEntry ν d i j := fun i j => by
      rw [coordFunction, sp, ← transpose_diag_mul_apply_eq_gramForm, ← a7]; rfl
    have hCoordConsequence := pivot_eq_of_exact u hCoordInput fun i j _ => hCoordEq i j
    obtain ⟨t0, hInitialParameter, hInitialConstraint, hInitialRepresentation⟩ := exists_param_of_gram_approx (Y := coordFunction (upperTriangularCoords p)) (η := 0) (fun q => (upperTriangularCoords p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 hCoordInput hPointCondition hPointBound (fun i => by linarith [hCoordInput i]) fun i j h => by simp [hCoordConsequence i j h]
    have e := periodPoint_eq_of_coords hInitialParameter hInitialRepresentation
    have hChartMem : upperTriangularCoords p ∈ LevelFunction g := (mem_domain_of_mem_small_ball (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : upperTriangularCoords p + ψ (upperTriangularCoords p) ∈ closedBall (signMatrix t0) (1 / (levelBoundConstant g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact hPsiNormLe _ hChartMem
    have dl : ∀ i, 8 * (levelBoundConstant g * (1 / (levelBoundConstant g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (inverse_diagonal_bounds t0).one i
      simp only [hInitialConstraint, hCoordConsequence i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ hPos13
      have k : 0 < (levelBoundConstant g : ℝ) ^ 2 * (1 / (levelBoundConstant g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (hCoordInput i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (levelBoundConstant g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right hParameterBound e0.le
    obtain ⟨t, c1, -, hPerturbedRepresentation⟩ := exists_param_of_gram_approx (Y := coordFunction (upperTriangularCoords p + ψ (upperTriangularCoords p))) (fun q => ((upperTriangularCoords p + ψ (upperTriangularCoords p)) q).re) (fun q => by
        have k1_2 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (hPsiNormLe _ hChartMem))
        have k2 : 1 / (levelBoundConstant g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(upperTriangularCoords p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 hCoordInput hPointCondition hPointBound dl
      fun i j h => (abs_pivot_sub_le_of_approx u dl (by positivity) e0.le (fun i j h => by rw [← hCoordEq, ← hInitialRepresentation i j h]; exact abs_imag_sub_le_of_mem_ball nb i j)
        (η.trans (by linarith [mul_pos hPos13 e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ hChartMem (periodPoint_eq_of_coords c1 hPerturbedRepresentation).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (hTauPoint t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have hFormNonneg : ∀ Δ, 0 ≤ normalizedDeviationSum (τ (signMatrix t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (signMatrix t)) t ξ = Δ at k ⊢
    have k1_2 := scaled_width_le_half (hTauPoint t).1 (mul_nonneg e0.le (hFormNonneg Δ)) (dp _ (hTauPoint t).1 Δ)
    have k2 : normalizedDeviationSum (τ (signMatrix t)) Δ ≤ normalizedDeviationSum (τ (signMatrix t)) (Δ + fderiv ℂ ψ (τ (signMatrix t)) Δ) + normalizedDeviationSum (τ (signMatrix t)) (fderiv ℂ ψ (τ (signMatrix t)) Δ) := by
      simp only [normalizedDeviationSum, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have hDerivativeEstimate := width_le_of_entry_bound (v := τ (signMatrix t)) (Δ := fun k => fderiv ℝ (fun t => signMatrix t k) t ξ) (a := (levelBoundConstant g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have hPowDifferentiableAt : ∀ {f : PfaffianCounting.hasGraphSizeBound (KernelTestBounds g)} {D}, f ∈ PfaffianCounting.W (LocalUniformization g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((contDiff_of_mem_pow_span (chartFunctions_chain_and_analytic g).2 h).differentiable (by simp)) t
        refine (norm_fderiv_complex_combine_le (x := leftParameter p) (hPowDifferentiableAt (pow_span_arctan_le_chart (scaled_arctan_mem_W_pow_one (.inl p)))) (hPowDifferentiableAt (sub2 (List.subset_append_right _ (hCoordBounds g))
          (mem_pow_three p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (abs_fderiv_imag_entry_le h2 h3 _ _)).trans ?_)
        have g1 := (inverse_diagonal_bounds t).one p.1.1
        have m : 4 ^ g * inverseDiagonal p.1.1 t ≤ (levelBoundConstant g : ℝ) ^ 2 * min (coordFunction (τ (signMatrix t)) p.1.1 p.1.1) (coordFunction (τ (signMatrix t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * inverseDiagonal p.1.1 t ≤ (levelBoundConstant g : ℝ) ^ 2 * coordFunction (τ (signMatrix t)) j j := fun j hj => by
            have hMulLe58 := mul_le_mul_of_nonneg_left ((inverse_diagonal_bounds t).le _ j hj) (zero_le_one.trans c1)
            have hMulLeSq2 := mul_le_mul_of_nonneg_left ((hTauPoint t).2 j) (sq_nonneg (levelBoundConstant g : ℝ))
            have hProdLe22 := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (levelBoundConstant g : ℝ) ^ 2 by nlinarith) ((inverse_diagonal_bounds t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * inverseDiagonal p.1.1 t = A at g1 m ⊢
        generalize min (coordFunction (τ (signMatrix t)) p.1.1 p.1.1) (coordFunction (τ (signMatrix t)) p.1.2 p.1.2) = y at m ⊢
        have hMulLe58 := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) hLambda
        have hMulLeSq2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) hLambda
        have hProdLe22 := mul_le_mul hThreeGAddOneLe hMulLeSq2 (by positivity) hPos13.le
        linarith
    rw [k] at k2
    rw [mul_left_comm] at k1_2
    linarith [le_of_mul_le_mul_left k1_2 e0]

end GrowthBounds.GraphParametrization
