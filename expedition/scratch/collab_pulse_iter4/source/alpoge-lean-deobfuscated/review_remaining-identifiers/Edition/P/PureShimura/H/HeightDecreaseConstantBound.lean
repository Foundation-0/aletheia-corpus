/- Reading edition
Bounds the composite polynomial controlling the height decrease constant by an
Ackermann-level primitive-recursive function. It then combines bounded ingredient
constants into an explicit bound for the height decrease statement.
-/

import P.SpecialPoints.G.GrowthBoundExistentials
import P.PureShimura.H.HeightDecreaseViaWronskians

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.X
open MvPolynomial W V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)
theorem primrec_bound_height_decrease {maxBound4 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 maxBound4) {e c₁ c₂ c₃ extraCoeff : ℕ} {c₄ : ℝ} (_ : e ≤ maxBound4) (_ : c₁ ≤ maxBound4) (_ : c₂ ≤ maxBound4) (_ : c₃ ≤ maxBound4) (s : |c₄| ≤ maxBound4) (_ : extraCoeff ≤ maxBound4) :
    PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 30 maxBound4) fun x => boundPolynomial (b1 e ((x + 2) ^ c₁ + x)) (b2 c₂ c₃ extraCoeff ((x + 2) ^ c₁ + x)) |c₄| ((x + 2) ^ c₁ + x) := by
  obtain ⟨Y, hy, e⟩ : ∃ Y, PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 3 maxBound4) Y ∧ ∀ x, (x + 2) ^ c₁ + x = Y x := ⟨_, by
    show PureShimuraBounds2.Schedule.PolynomialGrowth2 _ fun x => (x + 2) ^ c₁ + x
    repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide), fun _ => rfl⟩
  simp only [e, b1, b2, boundPolynomial]
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact hy.mono (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)) | exact PureShimuraBounds2.Schedule.prob hContainsSL s | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
end PureShimura2.ModelValuationsAndHeights.H.X
namespace PureShimura2.ModelValuationsAndHeights.H.X
open MvPolynomial W V K
open BoundedIntegralClosure (AlgebraicIntegers)
open Siegel2.F (AlgNumbers)
theorem spanProductsTransfer_bound {maxBound4 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 maxBound4) (model_chart_reduction_bridge_holds : ModelChartReductionBridge) (hxBound3 : derivationExtends) {n : ℕ} (h0 : n ≤ maxBound4) (cl : ∀ e ≤ n, ∃ c : ℝ, |c| ≤ maxBound4 ∧ SchemeClass e c) (rk : ∃ c ≤ maxBound4, TaggedMatrixRank c)
    (exists_root2 : ∃ c ≤ maxBound4, PureShimuraBounds2.Schedule.rowSchedule (fun h : ChartIntegralityStatement => h n) c) (pt : ∀ e ≤ n, ∃ c ≤ maxBound4, PeriodTranscendenceBound e c) (ignoreExtra : ∃ c ≤ maxBound4, PureShimuraBounds2.Schedule.rowSchedule (fun h : H.EstimateStatement => h n) c) :
    ∃ c ≤ PureShimuraBounds2.A 30 maxBound4, PureShimuraBounds2.Schedule.rowSchedule (fun h : SpanProductsTransfer => h n) c := by
  choose! c₃ s₃ pt using pt
  choose! c₄ s₄ cl using cl
  obtain ⟨extraCoeff, s₅, rk⟩ := rk
  obtain ⟨c₁, s₁, ignoreExtra⟩ := ignoreExtra
  obtain ⟨c₂, s₂, exists_root2⟩ := exists_root2
  replace rk := fun D => rk D
  replace ignoreExtra := fun D => ignoreExtra D
  replace exists_root2 := fun D => exists_root2 D
  obtain ⟨c, s₀, hc⟩ : ∃ c ≤ PureShimuraBounds2.A 30 maxBound4, ∀ e ≤ n, c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |boundPolynomial (b1 e ((x + 2) ^ c₁ + x)) (b2 c₂ (c₃ e) extraCoeff ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => ⟨PureShimuraBounds2.Setup6.standardProductBasis s₁, primrec_bound_height_decrease hContainsSL (l.trans h0) s₁ s₂ (s₃ e l) (s₄ e l) s₅⟩⟩
  refine ⟨c, s₀, fun D D' r r' M M' w w' z z' Δ β β' lam alpha B L ν hn hn' hM hM' hZero hNonneg hNeTwo E E' la la' => ?_⟩
  have en : domainComplexDimension D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₀ s₁ s₂ s₃ s₄ s₅ h0 hContainsSL
  obtain ⟨h1, h2⟩ := hc (domainComplexDimension D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := ignoreExtra D r M w z Δ hn hM E β lam B hZero (logBalancedWordCount_anti la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := ignoreExtra D' r' M' w' z' Δ hn' hM' E' β' alpha B hZero (logBalancedWordCount_anti la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex model_chart_reduction_bridge_holds la.1
  obtain ⟨kWitness, k'⟩ := ex model_chart_reduction_bridge_holds la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hStep16 : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨hBOneLeY, y2, hLogLeY⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have hCastLeY : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have hLogBound : LogBound2 Y (L * ν) := ⟨p0.trans hLogLeY, p1.trans_le (Real.exp_le_exp.2 hLogLeY)⟩
  have hSumQLeDoubleY : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans hBOneLeY) (l'.d0.2.2.trans hBOneLeY))
  have hWLeY := hCastLeY (le_self_add.trans E.pos.2.2.2.2)
  have hWPrimeLeY := hCastLeY (le_self_add.trans E'.pos.2.2.2.2)
  have hMulWLeMulY : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left hWLeY a.cast_nonneg)
  have x1 : LogBound2 (b1 (domainComplexDimension D) Y) _ := ((hLogBound.le (Nat.le_mul_of_pos_left ν hNonneg)).mul ((LogBound2.branchSelector hSumQLeDoubleY).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (hCastLeY (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (hMulWLeMulY _)
  have hCombinedBound : LogBound2 (b2 c₂ (c₃ (domainComplexDimension D)) extraCoeff Y) _ := ((LogBound2.of_dist_le2 hSumQLeDoubleY).add (((((LogBound2.of_dist_le2 y2).add ((LogBound2.of_dist_le2 (hCastLeY hM')).mul ((LogBound2.of_dist_le2 (hCastLeY hM)).mul
    (hLogBound.le (Nat.le_mul_of_pos_right L hNeTwo))))).add (.of_dist_le2 hWLeY)).eq_zero_of_zsmul_eq_zero.pow le_rfl).eq_zero_of_zsmul_eq_zero.pow le_rfl)).eq_zero_of_zsmul_eq_zero.pow (hMulWLeMulY _)
  have hXNonneg := x1.1
  have hLeftNonneg := hCombinedBound.1
  have hRightNonneg := hLogBound.1
  have hAbsConstNonneg := abs_nonneg (c₄ (domainComplexDimension D))
  refine ⟨_, ?_, CramerKernelSpan.mono (CramerKernelSpan.mul (CramerKernelSpan.pow (CramerKernelSpan.mul x1.gradingPoly l.d0.2.1) w') (CramerKernelSpan.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    spanProductsNonzero_mono (spanProductsNonzero_transfer hxBound3 k k' E E' (pt _ en) (cl _ en) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (exists_root2 D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 hNonneg)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 hCombinedBound T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos hNeTwo (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul hWPrimeLeY (by linarith) (by linarith) hRightNonneg) (mul_le_mul hWLeY hBOneLeY hStep16 hRightNonneg)).trans
      ((le_add_of_nonneg_right (mul_nonneg hAbsConstNonneg hRightNonneg)).trans (le_add_of_nonneg_right (mul_nonneg hRightNonneg hRightNonneg)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul hWPrimeLeY (by linarith) (by linarith) hRightNonneg) (mul_le_mul hWLeY hBOneLeY hStep16 hRightNonneg))
      (mul_le_mul (le_abs_self _) hWLeY w.cast_nonneg hAbsConstNonneg)) (mul_le_mul hWLeY hBOneLeY hStep16 hRightNonneg)
end PureShimura2.ModelValuationsAndHeights.H.X
