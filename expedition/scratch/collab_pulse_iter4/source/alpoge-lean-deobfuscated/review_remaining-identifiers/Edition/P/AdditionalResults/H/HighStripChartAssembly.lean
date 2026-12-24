/- Reading edition
Assembles chart existence covering each narrow vertical box of height above twenty from
the modular identities and chart closure rules.
-/

import Mathlib
import P.AdditionalResults.R.RotatedRhoLowerBoundNearCusp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

namespace CuspCharts

open ModularStripCharts

theorem exists_domain_containing (h0 : ModularDifferentialIdentities) (hd : ChartClosureRules) (a : ℝ) :
    ∃ D, unitMonomialSupport D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U := by
  set c0 := Complex.exp (twoPiI * a / 3) with hc0
  let O : Set ℂ := {z | |z.re - a| < 1 ∧ 12 < z.im}
  let K : Set ℂ := {z | |z.re - a| ≤ 1 ∧ 12 ≤ z.im}
  let h : ℂ → ℝ := fun z => (complex_rho_grade_two_blocks z * c0).re - 2 * Real.exp (8 * Real.pi)
  let nn : ℂ → ℝ := fun z => (complex_rho_grade_two_blocks z).re * (complex_rho_grade_two_blocks z).re + (complex_rho_grade_two_blocks z).im * (complex_rho_grade_two_blocks z).im
  have hContAbsRe : Continuous fun z : ℂ => |z.re - a| :=
    continuous_abs.comp (Complex.continuous_re.sub continuous_const)
  have hO : IsOpen O := (isOpen_lt hContAbsRe continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hK : IsClosed K :=
    (isClosed_le hContAbsRe continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have hOSubsetK : O ⊆ K := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have HasZeroCountBound : ∀ z ∈ K, z ∈ ModularUnlikelyIntersections.upperHalf := fun z hz => show 0 < z.im by linarith [hz.2]
  have cg : ContinuousOn complex_rho_grade_two_blocks K :=
    fun z hz => ((h0.1 z (HasZeroCountBound z hz)).2.2.2.2.2.1).continuousAt.continuousWithinAt
  have ch : ContinuousOn h K :=
    (Complex.continuous_re.comp_continuousOn (cg.mul continuousOn_const)).sub continuousOn_const
  have cn : ContinuousOn nn K := by
    have a1 := Complex.continuous_re.comp_continuousOn cg
    have hImContinuousOn := Complex.continuous_im.comp_continuousOn cg
    exact (a1.mul a1).add (hImContinuousOn.mul hImContinuousOn)
  let U : Set ℂ := {z | z ∈ O ∧ 0 < h z}
  have hU : IsOpen U := isOpen_pos_subset hO (ch.mono hOSubsetK)
  have hUSubset2 : U ⊆ ModularUnlikelyIntersections.upperHalf := fun z hz => HasZeroCountBound z (hOSubsetK hz.1)
  have hinj : InjOn complex_rho_grade_two_blocks U := fun z hz w hw e => CuspCharts.inj h0 hz.1.2 hw.1.2 (by
    have k1_2 := abs_lt.1 hz.1.1
    have k2 := abs_lt.1 hw.1.1
    rw [abs_lt]
    constructor <;> linarith) e
  have hBaseNonzero : ∀ z ∈ U, complex_rho_grade_two_blocks z ≠ 0 := fun z hz => (budget h0 hz.1.2.le).2.2.1
  have hCompNonzero : ∀ z ∈ U, hComp10 z ≠ 0 := by
    intro z hz
    obtain ⟨-, -, a3, -⟩ := exists_scheme_bound_of_orthogonality h0 hz.1.2.le
    have s0 := (budget h0 hz.1.2.le).1
    have q := norm_q_sixth_pow_six_le hz.1.2.le
    have k := one_sub_le_norm_of_near_one a3
    have hValueNonzero : eisensteinSix z ≠ 0 := norm_pos_iff.1 (by linarith)
    exact div_ne_zero hValueNonzero (pow_ne_zero 3 s0)
  have pre := frame_reduction_with_inverse h0 hd hU hUSubset2 hinj hBaseNonzero hCompNonzero
  have hGeneratorsSubset : (modularChart U).G ⊆ ((modularChart U).adjoinComplex seq2).G :=
    fun g hg => mem_insert_of_mem _ (mem_insert_of_mem _ hg)
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, ArithmeticCompatibleForms (modularChart U) d f → ArithmeticCompatibleForms ((modularChart U).adjoinComplex seq2) d f :=
    fun hf => ModularStripCharts.up (C := modularChart U) (D := (modularChart U).adjoinComplex seq2) subset_rfl hGeneratorsSubset hf
  have p2' : IsPolyMap ((modularChart U).adjoinComplex seq2) 1 complex_rho_grade_two_blocks := fun l => u (two_pow_mono U l)
  have hExtendedCondition : IsPolyMap ((modularChart U).adjoinComplex seq2) 1 hComp10 := fun l => u (hStep16 U l)
  have hThetaDegreeOne : IsPolyMap ((modularChart U).adjoinComplex seq2) 1 seq2 :=
    complex_right_base_supplement.2 ⟨ArithmeticCompatibleForms.gen (mem_insert _ _), ArithmeticCompatibleForms.gen (mem_insert_of_mem _ (mem_insert _ _))⟩
  obtain ⟨hRealPart, gi⟩ := complex_right_base_supplement.1 p2'
  obtain ⟨hRealComponent, hImagComponent⟩ := complex_right_base_supplement.1 hThetaDegreeOne
  obtain ⟨hr, -⟩ := complex_right_base_supplement.1 (mul8 p2' (isPolyMap_const 0 c0))
  have hCompatForms : ArithmeticCompatibleForms ((modularChart U).adjoinComplex seq2) 2 h := sub2 (hr.mono (by norm_num)) (constantLift 2 _)
  have hNormSqForm : ArithmeticCompatibleForms ((modularChart U).adjoinComplex seq2) 2 nn := (hRealPart.mul hRealPart).add (gi.mul gi)
  have c := isCompact_sublevel_add_inv (O := O) (K := K) (h := h) (nn := nn) hK hOSubsetK ch cn
    (fun z hz k => strict_bounds_of_pos h0 a hz.1 hz.2 k)
    (fun R => (isBounded_closedBall (x := (a : ℂ)) (r := 1 + R)).subset fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      have k1_2 : (complex_rho_grade_two_blocks z).re * (complex_rho_grade_two_blocks z).re + (complex_rho_grade_two_blocks z).im * (complex_rho_grade_two_blocks z).im ≤ R := hz.2
      have k2 := im_le_normSq h0 hz.1.2
      have hABound := hEvalEq8 a hz.1.2 hz.1.1
      linarith)
  have hDerivOnU : ∀ z ∈ U, HasDerivAt seq2 (twoPiI * widthBound z * (hComp10 z * seq2 z * seq2 z / 3)) z :=
    fun z hz => hasDerivAt_rhoInv h0 (hUSubset2 hz) (hBaseNonzero z hz)
  have ex : AuxiliaryFunctionData ((modularChart U).adjoinComplex seq2) := by
    refine ⟨fun z => hComp10 z * seq2 z, fun z => seq2 z * seq2 z, fun z => complex_rho_grade_two_blocks z * complex_rho_grade_two_blocks z, (a : ℂ),
      ![fun z => (complex_rho_grade_two_blocks z * (starRingEnd ℂ) (seq2 z)).re, fun z => (complex_rho_grade_two_blocks z * (starRingEnd ℂ) (seq2 z)).im,
        fun z => (seq2 z * (starRingEnd ℂ) (seq2 z)).re],
      mul8 hExtendedCondition hThetaDegreeOne, mul8 hThetaDegreeOne hThetaDegreeOne, mul8 p2' p2', ?_, ?_, ?_, fun z hz => ?_⟩
    · intro z hz
      exact ((h0.1 z (hUSubset2 hz)).2.2.2.2.2.2.1.differentiableAt.mul
        (hDerivOnU z hz).differentiableAt).differentiableWithinAt
    · intro z hz
      exact ((hDerivOnU z hz).differentiableAt.mul (hDerivOnU z hz).differentiableAt).differentiableWithinAt
    · intro i
      fin_cases i
      · show ArithmeticCompatibleForms _ 2 (fun z => (complex_rho_grade_two_blocks z * (starRingEnd ℂ) (seq2 z)).re)
        exact of_pointwise_eq2 (fun z => by simp [Complex.mul_re]) ((hRealPart.mul hRealComponent).add (gi.mul hImagComponent))
      · show ArithmeticCompatibleForms _ 2 (fun z => (complex_rho_grade_two_blocks z * (starRingEnd ℂ) (seq2 z)).im)
        exact of_pointwise_eq2 (fun z => by simp [Complex.mul_im]; try ring) (sub2 (gi.mul hRealComponent) (hRealPart.mul hImagComponent))
      · show ArithmeticCompatibleForms _ 2 (fun z => (seq2 z * (starRingEnd ℂ) (seq2 z)).re)
        exact of_pointwise_eq2 (fun z => by simp [Complex.mul_re]) ((hRealComponent.mul hRealComponent).add (hImagComponent.mul hImagComponent))
    have h1 : 12 ≤ z.im := hz.1.2.le
    have h2 : |z.re - a| ≤ 1 := hz.1.1.le
    obtain ⟨c1, c2, hCoeffRelation⟩ := cusp_derivative_estimates h0 a h1 h2
    obtain ⟨-, -, hBaseNeZero, hc, -⟩ := budget h0 h1
    obtain ⟨-, -, -, -, -, n1, -⟩ := q_norm_bounds h0 h1
    have hNormMulConjEqOne : ‖complex_rho_grade_two_blocks z * (starRingEnd ℂ) (seq2 z)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, ← norm_mul, hc, norm_one]
    refine ⟨by linear_combination (complex_rho_grade_two_blocks z * seq2 z + 1) * hc, c1, ?_, c2, fun e => ?_⟩
    · intro i
      fin_cases i
      · exact (Complex.abs_re_le_norm _).trans hNormMulConjEqOne.le
      · exact (Complex.abs_im_le_norm _).trans hNormMulConjEqOne.le
      · show |(seq2 z * (starRingEnd ℂ) (seq2 z)).re| ≤ 1
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact n1
    beta_reduce
    refine (hCoeffRelation e).trans ?_
    have hg := (h0.1 z (hUSubset2 hz)).2.2.2.2.2.1
    have hzt : HasDerivAt seq2 (-((twoPiI * widthBound z * (-hComp10 z / 3)) * seq2 z ^ 2)) z :=
      (hDerivOnU z hz).congr_deriv (by ring)
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [fderiv_re_mul_conj hg hzt, fderiv_im_mul_conj hg hzt, fderiv_re_mul_conj hzt hzt, re_conj_product_identity]
    have hScaledEstimate := im_bound_by_conj_expr (d := twoPiI * widthBound z * (-hComp10 z / 3)) (e := e) hc
    have k : |-2 * ‖seq2 z‖ ^ 2 * (twoPiI * widthBound z * (-hComp10 z / 3) * e * seq2 z).re| =
        2 * ‖seq2 z‖ ^ 2 * |(twoPiI * widthBound z * (-hComp10 z / 3) * e * seq2 z).re| := by
      rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖seq2 z‖ ^ 2)]
    rw [k]
    linarith
  obtain ⟨D', hD', hDBound⟩ := exists_good_domain_of_frame h0 hd pre (by norm_num) hCompatForms hNormSqForm (fun z hz => hz.2)
    (fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) c ex
  refine ⟨D', hD', fun z hz => ?_⟩
  rw [hDBound]
  exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, rotated_rho_re_pos_in_box h0 a hz.1 hz.2⟩

end CuspCharts

open CuspCharts in
theorem hJCube_of_hJ : ModularDifferentialIdentities → AdjointPairs → ChartClosureRules → CuspStripChartCover := fun h0 _ hd a => exists_domain_containing h0 hd a

end

end EffectiveZilberPink.K
