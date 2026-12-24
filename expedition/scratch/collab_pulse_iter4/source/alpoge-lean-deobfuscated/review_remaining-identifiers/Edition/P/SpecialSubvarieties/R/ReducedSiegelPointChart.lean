/- Reading edition
Defines reduced symmetric period matrices with controlled Gram decomposition and assembles
a real-analytic immersive chart covering all of them, combining contraction estimates,
uniqueness of perturbed solutions and derivative bounds.
-/

import P.AdditionalResults.P.PeriodPointCoordinateEstimates
import P.SpecialSubvarieties.C.ChartSurjectivityAndImmersion

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.GraphParametrization
open Siegel2 Finset Matrix Complex Metric
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords)
open scoped ContDiff
variable {g : ℕ}

def IsSiegelReduced2 (τ : CoordinateFamily g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

variable {ψ : Point3 g → Point3 g} {T : (KernelTestBounds g → ℝ) → Point3 g}

theorem analytic_small_contraction_on_domain (hs : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v => ψ v p) {v : Point3 g} (hWitness : v ∈ LevelFunction g) :
    AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ 1 / (levelBoundConstant g : ℝ) ^ 4 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ :=
  ⟨AnalyticAt.pi fun p => (hs p v hWitness).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (hs p v hWitness).2.1,
    fun Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
      rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v hWitness).1.differentiableAt]
      exact ((hs p v hWitness).2.2 Δ).trans (scaled_width_le_half hWitness (norm_nonneg _) (norm_le_pi_norm Δ))⟩

theorem eq_of_same_perturbed_image (hs : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v => ψ v p) {t : KernelTestBounds g → ℝ} {u v : Point3 g} (hu : u ∈ LevelFunction g)
    (hWitness : v ∈ LevelFunction g) (h1 : u + ψ u = signMatrix t) (h2 : v + ψ v = signMatrix t) : u = v := by
  have hPeriod2 := (towerConstant_bounds g).2.2.2
  have hPos13 : (0 : ℝ) < levelBoundConstant g := by linarith
  have e0 : 0 < 1 / (levelBoundConstant g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (levelBoundConstant g : ℝ) ^ 3 = levelBoundConstant g * (1 / (levelBoundConstant g : ℝ) ^ 4) := by field_simp
  obtain ⟨τ, hτ⟩ := inv2 (R := LevelFunction g) (ψ := ψ) (ρ := 1 / (levelBoundConstant g : ℝ) ^ 3) (by positivity) fun v hWitness =>
    ⟨(analytic_small_contraction_on_domain hs hWitness).1, (analytic_small_contraction_on_domain hs hWitness).2.1.trans (by rw [e1]; nlinarith), (analytic_small_contraction_on_domain hs hWitness).2.2⟩
  have k := (hτ (signMatrix t) fun v hWitness => (mem_domain_of_mem_small_ball hWitness).1).2.2.2
  exact (k u hu h1).symm.trans (k v hWitness h2)

theorem exists_param_of_reduced (hs : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v => ψ v p)
    (HasPairedFlagTransfer : ∀ t, T t ∈ LevelFunction g ∧ T t + ψ (T t) = signMatrix t) {p : CoordinateFamily g} (hp : IsSiegelReduced2 p) : ∃ t, sym (T t) = p := by
  obtain ⟨-, hParameterBound, hDegreeBound, hPeriod2⟩ := towerConstant_bounds g
  have hPos13 : (0 : ℝ) < levelBoundConstant g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have hGCastNonneg : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ levelBoundConstant g := by nlinarith
  have e0 : 0 < 1 / (levelBoundConstant g : ℝ) ^ 4 := by positivity
  have e2 : (levelBoundConstant g : ℝ) ^ 2 * ((levelBoundConstant g : ℝ) ^ 2 * (1 / (levelBoundConstant g : ℝ) ^ 4)) = 1 := by field_simp
  obtain ⟨s1, s2, ν, d, a1, a2, a3, hIterAckFour, hAckFiveSucc, hIterBound, a7⟩ := hp
  have sp : sym (upperTriangularCoords p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => sym_norm_le _ h) fun h =>
    (sym_symm _ i j).trans ((sym_norm_le _ h).trans (s1.apply i j))
  have u : UnitTriangular ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have hCoordEq : ∀ i j, coordFunction (upperTriangularCoords p) i j = weightedGramEntry ν d i j := fun i j => by
    rw [coordFunction, sp, ← transpose_diag_mul_apply_eq_gramForm, ← a7]; rfl
  have hIterApplied := pivot_eq_of_exact u hIterAckFour fun i j _ => hCoordEq i j
  obtain ⟨t0, hScaledNOneLe, hTagCapacity, hFirstIndexCard⟩ := exists_param_of_gram_approx_loose (Y := coordFunction (upperTriangularCoords p)) (η := 0) (fun q => (upperTriangularCoords p q).re)
    (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 hIterAckFour hAckFiveSucc hIterBound (fun i => by linarith [hIterAckFour i]) fun i j h => by simp [hIterApplied i j h]
  have e := periodPoint_eq_of_coords hScaledNOneLe hFirstIndexCard
  have hChartMem : upperTriangularCoords p ∈ LevelFunction g := (mem_domain_of_mem_small_ball (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
  have hPMem := (analytic_small_contraction_on_domain hs hChartMem).2.1
  have nb : upperTriangularCoords p + ψ (upperTriangularCoords p) ∈ closedBall (signMatrix t0) (1 / (levelBoundConstant g : ℝ) ^ 4) := by
    rw [e, mem_closedBall, dist_self_add_left]; exact hPMem
  have dl : ∀ i, 16 * (levelBoundConstant g * (1 / (levelBoundConstant g : ℝ) ^ 4)) ≤ d i := fun i => by
    have := (inverse_diagonal_bounds t0).one i
    simp only [hTagCapacity, hIterApplied i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ hPos13
    have k : 0 < (levelBoundConstant g : ℝ) ^ 2 * (1 / (levelBoundConstant g : ℝ) ^ 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cN (hIterAckFour i).le, mul_le_mul_of_nonneg_right (show 4 ≤ (levelBoundConstant g : ℝ) ^ 2 by nlinarith) k.le]
  have η := mul_le_mul_of_nonneg_right hParameterBound e0.le
  obtain ⟨t, c1, -, hTSpec⟩ := exists_param_of_gram_approx_loose (Y := coordFunction (upperTriangularCoords p + ψ (upperTriangularCoords p))) (fun q => ((upperTriangularCoords p + ψ (upperTriangularCoords p)) q).re) (fun q => by
      have hReBound := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans hPMem)
      have hInvLtQuarter : 1 / (levelBoundConstant g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
        (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
      rw [Pi.add_apply, add_re]
      exact (abs_add_le _ _).trans_lt (by linarith [show |(upperTriangularCoords p q).re| ≤ 3 / 4 from s2 _ _])) a1 a3 hIterAckFour hAckFiveSucc hIterBound dl
    fun i j h => (abs_pivot_sub_le_of_approx u dl (by positivity) e0.le (fun i j h => by rw [← hCoordEq, ← hFirstIndexCard i j h]; exact abs_imag_sub_le_of_mem_ball nb i j)
      (η.trans (by linarith [mul_pos hPos13 e0])) i j h).trans η
  exact ⟨t, (congrArg sym (eq_of_same_perturbed_image hs (HasPairedFlagTransfer t).1 hChartMem (HasPairedFlagTransfer t).2 (periodPoint_eq_of_coords c1 hTSpec).symm)).trans sp⟩

theorem fderiv_injective_of_chart (hs : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v => ψ v p) (hSmooth17 : ContDiff ℝ ω T)
    (HasPairedFlagTransfer : ∀ t, T t ∈ LevelFunction g ∧ T t + ψ (T t) = signMatrix t) (t : KernelTestBounds g → ℝ) : Function.Injective (fderiv ℝ T t) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => eq_zero_of_periodPoint_line_deriv_zero (t := t) fun p => ?_
  have d := hSmooth17.differentiable (by simp) t
  have c := fderiv_complex_comp_real (analytic_small_contraction_on_domain hs (HasPairedFlagTransfer t).1).1.differentiableAt d ξ
  have k := (d.hasFDerivAt.fun_add c.1.hasFDerivAt).hasLineDerivAt ξ
  rw [ContinuousLinearMap.add_apply, c.2, h, map_zero, add_zero, funext fun t => (HasPairedFlagTransfer t).2] at k
  exact hasDerivAt_pi.1 k p

theorem exists_analytic_map_with_width_bound {δ : archimedeanSum g → Point3 g → Point3 g} (hs : ∀ p, AdmissibleSubspaceSequence (fun _ => 1 / (levelBoundConstant g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ LevelFunction g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (KernelTestBounds g → ℝ) → Point3 g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ LevelFunction g ∧ T t + ψ (T t) = signMatrix t) ∧
      (∀ p, IsSiegelReduced2 p → ∃ t, sym (T t) = p) ∧ (∀ t, Function.Injective (fderiv ℝ T t)) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => signMatrix t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (leftParameter p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nu2 i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (hIdem4 (k + 1)) t ξ| ≤ Λ) → normalizedDeviationSum (T t) (fderiv ℝ T t ξ) ≤ (levelBoundConstant g : ℝ) ^ 7 * Λ :=
  let ⟨T, hSmooth17, HasPairedFlagTransfer, _, hBoundOne5, hBoundTwo2⟩ := exists_analytic_solution_and_fderiv_bound hs hd
  ⟨T, hSmooth17, HasPairedFlagTransfer, fun _ => exists_param_of_reduced hs HasPairedFlagTransfer, fderiv_injective_of_chart hs hSmooth17 HasPairedFlagTransfer, hBoundOne5, hBoundTwo2⟩

end GrowthBounds.GraphParametrization
