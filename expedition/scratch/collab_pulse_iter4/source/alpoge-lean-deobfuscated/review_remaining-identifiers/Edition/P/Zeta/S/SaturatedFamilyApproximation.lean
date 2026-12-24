/- Reading edition
Derives approximation inputs for a family from one nondegenerate input, and constructs
basic points so that saturated families satisfy approximation bounds with errors of order
1/t.
-/

module

public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.P.PathApproximationStability
import P.ZeroEstimates.R.RationalBoxSumAndReductionBounds
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.Auxiliary.S.SectionDegreeAndReductionEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

variable {Γ : Type} [Fintype Γ]

theorem approx_inputs_of_single (y : StructuralData w Γ) (X₀ : SampleDomain → Γ) (hXZero2 : Uniform2 X₀) {R D o : ℝ}
    (h : w.PathApproximation (y.Y X₀) R D o) : HasUniformPathApproximation y R D o := by
  intro X hX
  obtain ⟨g, rfl⟩ := Uniform2.conj hXZero2 hX
  obtain ⟨u, hu, hd⟩ := h
  rw [← y.eqv g X₀ hXZero2]
  refine ⟨g • u, IsRat.g w.additionLawsExistIff hu g, ?_⟩
  rw [_root_.dist_smul]
  exact hd

theorem exists_saturated_approx_inputs {k : ℕ} (hk : 0 < k) {ν : Fin k → ℤ} (hν : Function.Injective ν) {t : ℝ≥0}
    (ht : 1 ≤ t) {R₀ : ℕ} {z : Fin k → StructuralData w Γ} {R D o : ℝ} (h : ∀ v, HasUniformPathApproximation (z v) R D o)
    (hR : t * (R + o) + 4 ≤ R₀) (X₀ : SampleDomain → Γ) (hXZero2 : Uniform2 X₀) :
    ∃ (vectors : Fin k → w.A.M.F) (hz : ∀ v, LocalModels.IsIntegerStep (vectors v) R₀),
      (∀ v, w.A.isFiniteBasic (vectors v)) ∧ (∀ v, w.d.D (vectors v) ≤ t * D) ∧
      (∀ v, dist (vectors v) (t • (z v).Y X₀) ≤ t * o + 4) ∧
      ∀ pt : ℤ × ℤ, admissiblePoint ν pt →
        HasUniformPathApproximation (averagedStructuralData hν pt t R₀ z) (R₀ / t + o + 5 / t)
          (w.d.D ((chartData hν vectors R₀ hz).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) / (k * t)) (o + 10 / t) := by
  classical
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hOneLeTCast : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htCastPos : (0 : ℝ) < t := lt_of_lt_of_le one_pos hOneLeTCast
  have hkCastPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hKtPos : (0 : ℝ) < k * t := mul_pos hkCastPos htCastPos
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsRat w.d u R D ∧ dist u ((z v).Y X₀) ≤ o := fun v => h v X₀ hXZero2
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg t.2 ho
  have hTRAddTwoLeRadius : (t : ℝ) * R + 2 * 1 ≤ R₀ := by nlinarith
  have hr : ∀ v, ∃ y' : w.A.M.F, w.A.isFiniteBasic y' ∧ GridBounded y' 1 (t * R + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u v) ≤ 2 * 1 ∧ |y'.mean2| ≤ 2 * 1 := by
    intro v
    obtain ⟨y', h1, h2, h3, h4, h5, -, -⟩ := AdditionLaw.exists_grid_rat_below w.additionLawsExistIff ((hu v).smul w.additionLawsExistIff t) one_pos
    exact ⟨y', h1, h2, h3, h4, h5⟩
  choose vectors hfin hRhoSpec10 hD hdu hValueBound3 using hr
  have hSeqRadiusBound : ∀ v, LocalModels.IsIntegerStep (vectors v) R₀ := by
    intro v
    obtain ⟨m1, hMeasureEq2, hFiltrationEq3⟩ := hRhoSpec10 v
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · apply top_unique
      rw [← hMeasureEq2]
      exact (vectors v).anti (by linarith)
    · apply hFiltrationEq3
      push_cast
      linarith
  have hSeqRestrictEq : ∀ v, (vectors v).truncate2 (R₀ : ℝ≥0) = vectors v := by
    intro v
    obtain ⟨m1, hMeasureEq2, hFiltrationEq3⟩ := hRhoSpec10 v
    apply Filtration2.ext
    funext a
    rw [Filtration2.step_truncate]
    split_ifs with h1 h2
    · symm
      apply top_unique
      rw [← hMeasureEq2]
      exact (vectors v).anti (by push_cast at h1; linarith)
    · rfl
    · symm
      apply hFiltrationEq3
      push_cast at h2
      linarith
  have hSeqDistScaled : ∀ v, dist (vectors v) (t • (z v).Y X₀) ≤ t * o + 2 := by
    intro v
    calc dist (vectors v) (t • (z v).Y X₀) ≤ dist (vectors v) (t • u v) + dist (t • u v) (t • (z v).Y X₀) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
          exact add_le_add (hdu v) (mul_le_mul_of_nonneg_left (hud v) t.2)
      _ = t * o + 2 := by ring
  have hSeqDistRestricted : ∀ v, dist (vectors v) (LocalModels.normalizeTrunc R₀ (t • (z v).Y X₀)) ≤ t * o + 3 := by
    intro v
    set x := t • (z v).Y X₀ with hx
    have e1 : dist (x.truncate2 (R₀ : ℝ≥0)) (LocalModels.normalizeTrunc R₀ x) ≤ 1 := by
      have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (x.truncate2 (R₀ : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have e2 : dist (vectors v) (x.truncate2 (R₀ : ℝ≥0)) ≤ dist (vectors v) x := by
      calc dist (vectors v) (x.truncate2 (R₀ : ℝ≥0)) = dist ((vectors v).truncate2 (R₀ : ℝ≥0)) (x.truncate2 (R₀ : ℝ≥0)) := by
            rw [hSeqRestrictEq v]
        _ ≤ dist (vectors v) x := by simpa using (Filtration2.lipschitz_truncate (R₀ : ℝ≥0)).dist_le_mul (vectors v) x
    calc dist (vectors v) (LocalModels.normalizeTrunc R₀ x) ≤ dist (vectors v) (x.truncate2 (R₀ : ℝ≥0)) + dist (x.truncate2 (R₀ : ℝ≥0)) (LocalModels.normalizeTrunc R₀ x) :=
          dist_triangle _ _ _
      _ ≤ (t * o + 2) + 1 := add_le_add (e2.trans (hSeqDistScaled v)) e1
      _ = t * o + 3 := by ring
  refine ⟨vectors, hSeqRadiusBound, hfin, hD, fun v => (hSeqDistScaled v).trans (by linarith), fun pt hPt => ?_⟩
  obtain ⟨hg, hoff⟩ := hPt
  have hcop : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hChartFirstCoordNeZero : ∀ v, chartMatrix (ν v) 0 0 * pt.1 + chartMatrix (ν v) 0 1 * pt.2 ≠ 0 := by
    intro v h'
    apply hoff v
    simp [chartMatrix] at h'
    linarith
  set E := chartData hν vectors R₀ hSeqRadiusBound with hE
  have hPointSpec : E.IsAdapted (intPairToRat pt) :=
    isAdapted_of_coprime_off_rows (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) hcop hChartFirstCoordNeZero vectors R₀ hSeqRadiusBound
  have hRatPairNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := hPointSpec.1
  have hF : E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) = E.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) := LocalModels.Data2.supportFiltration_eval_of_adapted E hPointSpec
  have hGenericFiberFiniteBasic : w.A.isFiniteBasic (E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [hF]
    exact ArithmeticModel.finite_basic_data_fiber E hfin _
  have hRadiusEqKMul : (E.degree2 : ℝ) = k * R₀ := integer_expansion_size_eq _ _ _ vectors R₀ hSeqRadiusBound
  have hGenericFiberBound : IsBoundedBy (E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) (k * R₀) := by
    rw [← hRadiusEqKMul]
    exact bounded_of_integerStep2 (LocalModels.Data2.supportFiltration_eval_boundedBy E hRatPairNeZero)
  have hAbsFirstMomentLeTwoK : |(E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).mean2| ≤ 2 * k := by
    rw [LocalModels.Data2.supportFiltration_degree_eq_sum E hRatPairNeZero]
    calc |∑ v, (E.z v).mean2| ≤ ∑ v, |(E.z v).mean2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by
          have := hValueBound3 v
          exact le_trans this (by norm_num)
      _ = 2 * k := by simp [mul_comm]
  set ξ : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hξ
  have hXiEqInvKt : (ξ : ℝ) = ((k : ℝ) * t)⁻¹ := by
    rw [hξ]
    push_cast
    ring
  have hScaledIsRat := (IsRat.center2 w.additionLawsExistIff hGenericFiberFiniteBasic hGenericFiberBound).smul w.additionLawsExistIff ξ
  apply approx_inputs_of_single _ X₀ hXZero2
  refine ⟨ξ • (E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2, hScaledIsRat.mono ?_ ?_, ?_⟩
  · rw [hXiEqInvKt]
    have h1 : ((k : ℝ) * t)⁻¹ * (k * R₀ + |(E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).mean2|) ≤
        ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hKtPos.le)
    have h2 : ((k : ℝ) * t)⁻¹ * (k * R₀ + 2 * k) = R₀ / t + 2 / t := by
      field_simp
    have h3 : (0 : ℝ) ≤ 3 / t := by positivity
    have h4 : (R₀ : ℝ) / t + o + 5 / t = R₀ / t + 2 / t + (o + 3 / t) := by ring
    rw [h4]
    linarith
  · apply le_of_eq
    rw [hXiEqInvKt, div_eq_inv_mul]
  · show dist (ξ • (E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2)
      (ξ • ((truncatedChartData hν t R₀ z X₀).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2) ≤ o + 10 / t
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
    have hGenericFiberComparison := LocalModels.dist_supportFiltration_eval_le E (truncatedChartData hν t R₀ z X₀) rfl ((pt.1 : ℚ), (pt.2 : ℚ)) hRatPairNeZero
    have hSumDistLeKBound : ∑ v, dist (E.z v) ((truncatedChartData hν t R₀ z X₀).z v) ≤ k * (t * o + 3) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => hSeqDistRestricted v
        _ = k * (t * o + 3) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hFiberFiltrationEstimate := Filtration2.dist_truncation_le hm (E.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((truncatedChartData hν t R₀ z X₀).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
    have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) = o + 3 / t := by
      field_simp
    have hThreeDivTLeTenDivT : (3 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) htCastPos.le
    calc (ξ : ℝ) * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * o + 3)) := by
          rw [hXiEqInvKt]
          exact mul_le_mul_of_nonneg_left (hFiberFiltrationEstimate.trans (hGenericFiberComparison.trans hSumDistLeKBound)) (inv_nonneg.mpr hKtPos.le)
      _ ≤ o + 10 / t := by rw [h5]; linarith

end TransferCertificate

end ZetaTheory
