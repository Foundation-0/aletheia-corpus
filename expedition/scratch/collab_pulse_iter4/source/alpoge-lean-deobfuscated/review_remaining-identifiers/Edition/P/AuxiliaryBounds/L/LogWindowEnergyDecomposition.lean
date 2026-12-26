/- Reading edition
Studies multiplicative windows around a scale with logarithmic width, computes their
moments under the logarithmic measure, bounds energy profiles, and decomposes pencil sums
over three base points into two pieces.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

import P.PrimeCoordinates.I.InterpolationFormulaForAdmissibleWeights

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (TransportedFamily isAdmissibleWeight PrimeFieldClosure zeroTwoThreePoints CoordSpace uniformLimitDensity)
export _root_.AuxiliaryTheory.PrimeCoordinates (limitDensity_mul_prime constant_weight_formula_le_one e fibreInterp pencilLine logMeasure)
export _root_.AuxiliaryTheory.PrimeCoordinates (squareInterp)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
export _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily (B a isFibreClosedCone_cancelled m)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TransportedFamily
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.isAdmissibleWeight
export _root_.AuxiliaryTheory.PrimeCoordinates.isAdmissibleWeight (const id2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.isAdmissibleWeight
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedGap
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedGap (F_congr_ae AdmissibleScale ZeroPreservingLipschitz base_proof card_zeroTwoThree ratIndicator)
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedGap (interpField_add_of_disjoint coe_baseCoeff coe_hom_of_nonneg fieldEnergy exists_renaming_transport admissibleScale_weightTarget)
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedGap (interpolationFormula_of_admissible fiberDensity pointCoeff_eq_of_target triple_six_coeffs_supported_six_two fibreInterp_eq_interpField hom)
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedGap (projectiveVectors_independent ratio_scalar_descends zeroPreservingLipschitz_baseProof zeroPreservingLipschitz_importedGapProof triple_density_bound_outside_middle projective_six_ne_two)
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedGap (parameter_bounds)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedGap
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedGap.AdmissibleScale
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedGap.AdmissibleScale (field_eq_of_two_point_support integrable_fieldEnergy gram_field_eq_zero_of_cancelled norm_field_sq_eq_integral)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedGap.AdmissibleScale
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedGap.ZeroPreservingLipschitz
export _root_.AuxiliaryTheory.PrimeCoordinates.ImportedGap.ZeroPreservingLipschitz (hom_indicator hom_eq_zero admissible_hom)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ImportedGap.ZeroPreservingLipschitz
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.unusedSectionVars false

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

def lo (η l : ℝ) : ℝ := l * (1 - η / 4)

def hi2 (η l : ℝ) : ℝ := l * (1 + η / 2)

def logWindowWidth (η : ℝ) : ℝ := Real.log ((1 + η / 2) / (1 - η / 4))

def joinShiftedUnit (η l : ℝ) : Set ℝ := Set.Ioo (lo η l) (hi2 η l)

def doubleLowerThreshold (η l : ℝ) : ℝ≥0 := (l * (2 - η / 2)).toNNReal

def upperThreshold (η l : ℝ) : ℝ≥0 := (hi2 η l).toNNReal

def energy (η l : ℝ) (μ : ℝ) : ℝ≥0 := (min (hi2 η l - μ) (2 * μ - 2 * lo η l)).toNNReal

def windowWeight (η l : ℝ) : ℝ → ℝ≥0 := (joinShiftedUnit η l).indicator 1

structure WindowBounds (p : ℕ) (η l : ℝ) : Prop where
  hSevenLeP4 : 7 ≤ p
  hEtaPos : 0 < η
  hComponent9 : η < 1 / 4
  loBound : 1 ≤ lo η l
  hip : hi2 η l ≤ p

theorem WindowBounds.one_le_l {p : ℕ} {η l : ℝ} (h : WindowBounds p η l) : 1 ≤ l := by
  have h1 := h.loBound
  have := h.hEtaPos
  have := h.hComponent9
  unfold lo at h1
  by_contra hl
  push_neg at hl
  nlinarith [mul_pos (show (0 : ℝ) < 1 - η / 4 by linarith) (show (0 : ℝ) < 1 - l by linarith)]

theorem WindowBounds.of_bounds {p : ℕ} {η l : ℝ} (hSevenLeP4 : 7 ≤ p) (hEtaPos : 0 < η) (hComponent9 : η < 1 / 4) (hTwoLeL2 : 2 ≤ l)
    (lp : 2 * l ≤ p) : WindowBounds p η l where
  hSevenLeP4 := hSevenLeP4
  hEtaPos := hEtaPos
  hComponent9 := hComponent9
  loBound := by unfold lo; nlinarith
  hip := by unfold hi2; nlinarith

variable {p : ℕ} [Fact p.Prime]

theorem WindowBounds.window_subset_ico_one_p {η l : ℝ} (h : WindowBounds p η l) : joinShiftedUnit η l ⊆ Set.Ico 1 (p : ℝ) := by
  intro μ hμ
  exact ⟨h.loBound.trans hμ.1.le, hμ.2.trans_le h.hip⟩

private theorem WindowBounds.lo_pos_and_le_hi2 {η l : ℝ} (h : WindowBounds p η l) : 0 < lo η l ∧ lo η l ≤ hi2 η l := by
  have := h.hEtaPos; have := h.hComponent9; have := h.one_le_l; simp only [lo, hi2]; constructor <;> nlinarith

theorem is_admissible_weight_window_weight (η l : ℝ) : isAdmissibleWeight p (windowWeight η l) := by
  refine ⟨measurable_const.indicator measurableSet_Ioo, ⟨1, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, hμ]

theorem is_admissible_weight_energy (η l : ℝ) : isAdmissibleWeight p (energy η l) := by
  have hc : Continuous (energy η l) := by unfold energy; fun_prop
  refine ⟨hc.measurable, ?_⟩
  exact (isCompact_Icc.bddAbove_image hc.continuousOn).mono
    (Set.image_mono Set.Ico_subset_Icc_self)

private theorem coe_window_weight {η l : ℝ} (μ : ℝ) :
    ((windowWeight η l μ : NNReal) : ℝ) = (joinShiftedUnit η l).indicator (fun _ => (1 : ℝ)) μ := by
  by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [windowWeight, hμ]

private theorem integral_indicator_window_log_measure {η l : ℝ} (h : WindowBounds p η l) (f : ℝ → ℝ) :
    ∫ μ, (joinShiftedUnit η l).indicator f μ ∂logMeasure p = ∫ μ in lo η l..hi2 η l, μ⁻¹ * f μ := by
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le_hi2
  rw [joinShiftedUnit, integral_indicator measurableSet_Ioo, logMeasure,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr
      (show Set.Ioo (lo η l) (hi2 η l) ⊆ Set.Ico 1 (p : ℝ) from h.window_subset_ico_one_p),
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
  have : 0 ≤ μ⁻¹ := inv_nonneg.mpr (hlo.trans hμ.1).le
  simp [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem WindowBounds.integral_window_indicator {η l : ℝ} (h : WindowBounds p η l) : ∫ μ, (windowWeight η l μ : ℝ) ∂logMeasure p = logWindowWidth η ∧
    ∫ μ, μ * (windowWeight η l μ : ℝ) ∂logMeasure p = hi2 η l - lo η l ∧
    ∫ μ, μ ^ 2 * (windowWeight η l μ : ℝ) ∂logMeasure p = (hi2 η l ^ 2 - lo η l ^ 2) / 2 := by
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le_hi2
  have hPowMulEqIndicator : ∀ n : ℕ, (fun μ => μ ^ n * (windowWeight η l μ : ℝ)) = (joinShiftedUnit η l).indicator (· ^ n) := by
    intro n; funext μ; rw [coe_window_weight]; by_cases hμ : μ ∈ joinShiftedUnit η l <;> simp [hμ]
  have hpos : ∀ μ ∈ Set.uIcc (lo η l) (hi2 η l), μ ≠ 0 := fun μ hμ => by
    rw [Set.uIcc_of_le hle] at hμ
    exact (hlo.trans_le hμ.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hPowMulEqIndicator 0; simp only [pow_zero, one_mul] at h0
    rw [h0, integral_indicator_window_log_measure h]
    simp only [mul_one]
    rw [integral_inv_of_pos hlo (hlo.trans_le hle), logWindowWidth, lo, hi2,
      mul_div_mul_left _ _ (by linarith [h.one_le_l] : l ≠ 0)]
  · have h1 := hPowMulEqIndicator 1; simp only [pow_one] at h1
    rw [h1, integral_indicator_window_log_measure h,
      intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun μ hμ =>
          inv_mul_cancel₀ (hpos μ hμ)]
    simp
  · rw [hPowMulEqIndicator 2, integral_indicator_window_log_measure h,
      intervalIntegral.integral_congr (g := fun μ => μ) fun μ hμ => by
        simp only; field_simp [hpos μ hμ]]
    simp [integral_id]

theorem WindowBounds.energy_le_and_pos_iff {η l : ℝ} (h : WindowBounds p η l) (μ : ℝ) :
    (energy η l μ : ℝ) ≤ η * l / 2 ∧ (0 < energy η l μ ↔ μ ∈ joinShiftedUnit η l) := by
  have := h.hEtaPos; have := h.one_le_l
  refine ⟨?_, ?_⟩
  · rw [energy, Real.coe_toNNReal']
    refine max_le ?_ (by positivity)
    have h1 := min_le_left (hi2 η l - μ) (2 * μ - 2 * lo η l)
    have h2 := min_le_right (hi2 η l - μ) (2 * μ - 2 * lo η l)
    simp only [lo, hi2] at h1 h2 ⊢
    linarith
  · simp only [energy, Real.toNNReal_pos, lt_min_iff, joinShiftedUnit, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem WindowBounds.dyadic_scale_le_eta {η l : ℝ} (h : WindowBounds p η l) : η / 2 ≤ logWindowWidth η ∧ logWindowWidth η ≤ η ∧ Real.exp
    (logWindowWidth η) ≤ 1 + η := by
  have := h.hEtaPos; have := h.hComponent9
  have hd : 0 < 1 - η / 4 := by linarith
  set x := (1 + η / 2) / (1 - η / 4) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x - 1 ≤ η := by
    rw [hx, div_sub_one hd.ne', div_le_iff₀ hd]; nlinarith
  have hx2 : η / 2 ≤ 1 - x⁻¹ := by
    rw [hx, inv_div, one_sub_div (by positivity), le_div_iff₀ (by positivity)]; nlinarith
  refine ⟨hx2.trans (Real.one_sub_inv_le_log_of_pos hx0),
    (Real.log_le_sub_one_of_pos hx0).trans hx1, ?_⟩
  rw [logWindowWidth, Real.exp_log hx0]; linarith

private theorem integral_exp_decay_le_inv {a b c : ℝ} (hc : 0 < c) :
    ∫ x in a..b, Real.exp (-(c * (x - a))) ≤ 1 / c ∧
      ∫ x in a..b, Real.exp (-(c * (b - x))) ≤ 1 / c := by
  have h1 := intervalIntegral.integral_comp_mul_sub (fun x => Real.exp (-x)) (a := a) (b := b)
    hc.ne' (c * a)
  have h2 := intervalIntegral.integral_comp_mul_sub Real.exp (a := a) (b := b) hc.ne' (c * b)
  have := mul_pos (inv_pos.2 hc) (Real.exp_pos (c * a - c * b))
  simp only [mul_sub, neg_sub] at h1 h2 ⊢
  rw [h1, h2, intervalIntegral.integral_comp_neg, integral_exp, integral_exp]
  simp only [neg_sub, sub_self, neg_zero, Real.exp_zero, smul_eq_mul, one_div]
  constructor <;> nlinarith

theorem WindowBounds.integral_sq_energy_deficit_le {η l : ℝ} (h : WindowBounds p η l) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∫ μ in joinShiftedUnit η l, (max (l - ρ * energy η l μ) 0) ^ 2 ∂logMeasure p ≤ l ^ 2 / ρ := by
  have := h.hEtaPos; have := h.hComponent9; have := h.one_le_l
  obtain ⟨hlo, hle⟩ := h.lo_pos_and_le_hi2
  have hRhoPos : 0 < ρ := by linarith
  have hLPos : 0 < l := by linarith
  have hTruncatedSqLeExp : ∀ a : ℝ, 0 ≤ a → (max (l - ρ * a) 0) ^ 2 ≤ l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
    intro a ha
    have h1 : max (l - ρ * a) 0 ≤ l * Real.exp (-(ρ / l * a)) := by
      refine max_le ?_ (by positivity)
      have := Real.add_one_le_exp (-(ρ / l * a))
      have e : l * (-(ρ / l * a) + 1) = l - ρ * a := by field_simp; ring
      nlinarith
    calc (max (l - ρ * a) 0) ^ 2 ≤ (l * Real.exp (-(ρ / l * a))) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) h1 2
      _ = l ^ 2 * Real.exp (-(2 * ρ / l * a)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set c := 2 * ρ / l with hc
  have hc0 : 0 < c := by positivity
  have hInvMuMulSqBound : ∀ μ ∈ Set.Icc (lo η l) (hi2 η l), μ⁻¹ * (max (l - ρ * energy η l μ) 0) ^ 2 ≤
      (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) + l ^ 2 * Real.exp
          (-(c * (hi2 η l - μ)))) := by
    rintro μ ⟨h1, h2⟩
    have hψ : (energy η l μ : ℝ) = min (hi2 η l - μ) (2 * μ - 2 * lo η l) := by
      rw [energy, Real.coe_toNNReal _ (le_min (by linarith) (by linarith))]
    have hq : (max (l - ρ * energy η l μ) 0) ^ 2 ≤
        (max (l - ρ * (2 * (μ - lo η l))) 0) ^ 2 + (max (l - ρ * (hi2 η l - μ)) 0) ^ 2 := by
      rw [hψ]
      rcases min_choice (hi2 η l - μ) (2 * μ - 2 * lo η l) with e | e <;> rw [e]
      · nlinarith [sq_nonneg (max (l - ρ * (2 * (μ - lo η l))) 0)]
      · rw [show 2 * μ - 2 * lo η l = 2 * (μ - lo η l) by ring]
        nlinarith [sq_nonneg (max (l - ρ * (hi2 η l - μ)) 0)]
    have e1 := hTruncatedSqLeExp (2 * (μ - lo η l)) (by linarith)
    have e2 := hTruncatedSqLeExp (hi2 η l - μ) (by linarith)
    rw [show 2 * c * (μ - lo η l) = c * (2 * (μ - lo η l)) by ring]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ hlo h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hlo.le))
  have hcont : Continuous fun μ => (max (l - ρ * (energy η l μ : ℝ)) 0) ^ 2 := by
    have : Continuous (energy η l) := by unfold energy; fun_prop
    fun_prop
  rw [← integral_indicator (show MeasurableSet (joinShiftedUnit η l) from measurableSet_Ioo),
    integral_indicator_window_log_measure h]
  calc ∫ μ in lo η l..hi2 η l, μ⁻¹ * (max (l - ρ * energy η l μ) 0) ^ 2
      ≤ ∫ μ in lo η l..hi2 η l, (lo η l)⁻¹ * (l ^ 2 * Real.exp (-(2 * c * (μ - lo η l))) +
          l ^ 2 * Real.exp (-(c * (hi2 η l - μ)))) := by
        apply intervalIntegral.integral_mono_on hle
        · apply ContinuousOn.intervalIntegrable
          exact ((continuousOn_inv₀.mono fun x hx => by
            rw [Set.uIcc_of_le hle] at hx; exact (hlo.trans_le hx.1).ne').mul hcont.continuousOn)
        · apply Continuous.intervalIntegrable; fun_prop
        · exact hInvMuMulSqBound
    _ = (lo η l)⁻¹ * l ^ 2 * ((∫ μ in lo η l..hi2 η l, Real.exp (-(2 * c * (μ - lo η l)))) +
          ∫ μ in lo η l..hi2 η l, Real.exp (-(c * (hi2 η l - μ)))) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    _ ≤ (lo η l)⁻¹ * l ^ 2 * (1 / (2 * c) + 1 / c) := by
        gcongr
        · exact (integral_exp_decay_le_inv (by positivity)).1
        · exact (integral_exp_decay_le_inv hc0).2
    _ ≤ l ^ 2 / ρ := by
        rw [hc]; simp only [lo]
        rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
        have hd : 0 < 1 - η / 4 := by linarith
        have e : l ^ 2 / (l * (1 - η / 4)) * (1 / (2 * (2 * ρ / l)) + 1 / (2 * ρ / l)) =
            l ^ 2 / ρ * (3 / (4 * (1 - η / 4))) := by field_simp; ring
        rw [e]
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one (by linarith)]; linarith

open ImportedGap

private theorem sum_comp_gap_eq_comp_density (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
    (ω : NNReal) (g : NNReal → ℝ) (hg : g 0 = 0) : ∑ t, g (fiberDensity N s t ω) = g (uniformLimitDensity N ω) := by
  obtain ⟨h1, h2⟩ := ImportedGap.pointCoeff_eq_of_target N s (squareInterp N ω s) (ω := ω) fun _ => rfl
  rw [Finset.sum_eq_single (squareInterp N ω s) (fun u _ hu => by rw [h2 u hu, hg]) (by simp), h1]

private theorem field_energy_hom_independent_of_point (N : Finset (OnePoint (ZMod p))) (s s' : OnePoint (ZMod p))
    (γ : ℝ → NNReal) (μ : ℝ) :
    fieldEnergy (hom (base_proof N) γ μ) (fun t => hom (fiberDensity N s t) γ μ) =
      fieldEnergy (hom (base_proof N) γ μ) (fun t => hom (fiberDensity N s' t) γ μ) := by
  simp only [fieldEnergy]
  congr 1
  have key := fun s₀ => sum_comp_gap_eq_comp_density N s₀ (γ μ / μ.toNNReal)
    (fun x => 2 * (((μ.toNNReal * x : NNReal) : ℝ) * hom (base_proof N) γ μ) +
      ((μ.toNNReal * x : NNReal) : ℝ) * (μ.toNNReal * x : NNReal)) (by simp)
  exact (key s).trans (key s').symm

private theorem WindowBounds.mul_density_le_of_outside_interval {η l : ℝ} (h : WindowBounds p η l) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) {ω : ℝ≥0}
    (hω : μ * ω = l) (joinShiftedUnit : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) :
    μ * uniformLimitDensity (zeroTwoThreePoints p) ω ≤ 4 * lo η l - 3 * l := by
  have hSevenLeP4 := h.hSevenLeP4
  have hEtaPos := h.hEtaPos
  have hComponent9 := h.hComponent9
  have loBound := h.loBound
  have hip := h.hip
  have hLoEq : lo η l = l * (1 - η / 4) := rfl
  have hHiEq : hi2 η l = l * (1 + η / 2) := rfl
  have hSevenLePCast : (7 : ℝ) ≤ p := by exact_mod_cast hSevenLeP4
  have μ1 := hμ.1
  have hMuLeHi := hμ.2
  have l1 : 1 ≤ l := by
    rw [hLoEq] at loBound
    by_contra c
    push_neg at c
    nlinarith
  have hOmegaPos : (0 : ℝ) < ω := by
    by_contra c
    push_neg at c
    nlinarith [ω.coe_nonneg]
  have lp : l ≤ p := by rw [hHiEq] at hip; nlinarith
  have d0 := (uniformLimitDensity (zeroTwoThreePoints p) ω).coe_nonneg
  have hMuDensityOfSmall : 5 * (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) ≤ 3 * ω → μ * uniformLimitDensity (zeroTwoThreePoints p) ω ≤ 4 * lo η l - 3 * l := by
    intro h5
    have : 5 * (μ * uniformLimitDensity (zeroTwoThreePoints p) ω) ≤ 3 * l := by nlinarith
    rw [hLoEq]
    nlinarith
  have mul : ∀ ν : ℝ≥0, (uniformLimitDensity (zeroTwoThreePoints p) ((p : ℝ≥0) * ν) : ℝ) = p * uniformLimitDensity (zeroTwoThreePoints p) ν := by
    intro ν
    have e : uniformLimitDensity (zeroTwoThreePoints p) ((p : ℝ≥0) * ν) = (p : ℝ≥0) * uniformLimitDensity (zeroTwoThreePoints p) ν := (limitDensity_mul_prime (zeroTwoThreePoints p) fun _ => ν).1
    rw [e, NNReal.coe_mul, NNReal.coe_natCast]
  by_cases a : 2 < p * (ω : ℝ) ∧ 2 * (ω : ℝ) ≤ p
  · exact hMuDensityOfSmall (ImportedGap.triple_density_bound_outside_middle hSevenLeP4 a.1 a.2 joinShiftedUnit)
  rcases not_and_or.1 a with b | c
  ·
    push_neg at b
    have e := mul ω
    have hν : (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) = p * ω := by rw [NNReal.coe_mul, NNReal.coe_natCast]
    by_cases hRange16 : 2 < 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) ∧ 3 * (((p : ℝ≥0) * ω : ℝ≥0) : ℝ) < 4
    · have w := (ImportedGap.parameter_bounds hSevenLeP4 hRange16.1 hRange16.2 (6 : ZMod p)).1
      have hPMulDensityLe : (p : ℝ) * uniformLimitDensity (zeroTwoThreePoints p) ω ≤ 4 - 3 * (p * ω) := by
        rw [← e, w, hν]
        exact min_le_right _ _
      have h1 : (p : ℝ) * (μ * uniformLimitDensity (zeroTwoThreePoints p) ω) ≤ 4 * μ - 3 * p * l := by
        have := mul_le_mul_of_nonneg_left hPMulDensityLe (by linarith : (0 : ℝ) ≤ μ)
        have e2 : μ * (4 - 3 * (p * ω)) = 4 * μ - 3 * p * (μ * ω) := by ring
        rw [e2, hω] at this
        linarith
      have h2 : (p : ℝ) * (μ * uniformLimitDensity (zeroTwoThreePoints p) ω) < p * (4 - 3 * l) := by nlinarith
      have h3 : μ * uniformLimitDensity (zeroTwoThreePoints p) ω < 4 - 3 * l := lt_of_mul_lt_mul_left h2 (by linarith)
      linarith
    · have h5 := ImportedGap.triple_density_bound_outside_middle hSevenLeP4 (ω := (p : ℝ≥0) * ω) (by rw [hν]; nlinarith)
        (by rw [hν]; nlinarith) hRange16
      rw [e, hν] at h5
      apply hMuDensityOfSmall
      nlinarith
  ·
    push_neg at c
    have hp0 : (0 : ℝ≥0) < (p : ℝ≥0) := by exact_mod_cast (by omega : 0 < p)
    set ν : ℝ≥0 := ω / (p : ℝ≥0) with hNuDef
    have hPMulNuEqOmega : (p : ℝ≥0) * ν = ω := by rw [hNuDef]; exact mul_div_cancel₀ ω hp0.ne'
    have hPMulNuCastEqOmega : (p : ℝ) * ν = ω := by rw [← hPMulNuEqOmega, NNReal.coe_mul, NNReal.coe_natCast]
    have e := mul ν
    rw [hPMulNuEqOmega] at e
    by_cases hRange16 : 2 < 3 * (ν : ℝ) ∧ 3 * (ν : ℝ) < 4
    · have w := (ImportedGap.parameter_bounds hSevenLeP4 hRange16.1 hRange16.2 (6 : ZMod p)).1
      have hDensityNuUpper : (uniformLimitDensity (zeroTwoThreePoints p) ν : ℝ) ≤ 3 * ν - 2 := by rw [w]; exact min_le_left _ _
      have : μ * uniformLimitDensity (zeroTwoThreePoints p) ω ≤ 3 * l - 2 * μ * p := by
        rw [e]
        calc μ * (p * (uniformLimitDensity (zeroTwoThreePoints p) ν : ℝ)) = (μ * p) * uniformLimitDensity (zeroTwoThreePoints p) ν := by ring
          _ ≤ (μ * p) * (3 * ν - 2) := mul_le_mul_of_nonneg_left hDensityNuUpper (by nlinarith)
          _ = 3 * (μ * (p * ν)) - 2 * μ * p := by ring
          _ = 3 * l - 2 * μ * p := by rw [hPMulNuCastEqOmega, hω]
      rw [hLoEq]
      rw [hHiEq] at hip
      nlinarith
    · have h5 := ImportedGap.triple_density_bound_outside_middle hSevenLeP4 (ω := ν) (by nlinarith) (by nlinarith) hRange16
      apply hMuDensityOfSmall
      rw [e]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ p)
      nlinarith

private theorem hom_weight_bounds_and_sum {η l : ℝ} (hP : WindowBounds p η l) {μ : ℝ}
    (hμ : μ ∈ Set.Ico 1 (p : ℝ)) :
    hom (base_proof (zeroTwoThreePoints p)) (fun _ => l.toNNReal) μ +
        hom (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ ≤ doubleLowerThreshold η l ∧
      hom (base_proof (zeroTwoThreePoints p)) (fun _ => l.toNNReal) μ +
          hom (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal)
              μ - doubleLowerThreshold η l =
        energy η l μ ∧
      ((hom (base_proof (zeroTwoThreePoints p)) (fun _ => l.toNNReal) μ +
          hom (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 6)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) +
        ((hom (base_proof (zeroTwoThreePoints p)) (fun _ => l.toNNReal) μ +
          hom (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 2)) (fun _ => l.toNNReal) μ :
              NNReal) : ℝ) =
        3 * l := by
  have hLargeP := hP.hSevenLeP4
  have hParamLower := hP.hEtaPos
  have hEtaLt2 := hP.hComponent9
  have hParamBound := hP.one_le_l
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  set ω : NNReal := l.toNNReal / μ.toNNReal with hExpDef
  have hw : μ * (ω : ℝ) = l := by
    rw [hExpDef, NNReal.coe_div, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hμ0.le]
    field_simp
  have hx : (hom (base_proof (zeroTwoThreePoints p)) (fun _ => l.toNNReal) μ : ℝ) =
      μ * ((3 * ω - uniformLimitDensity (zeroTwoThreePoints p) ω) / 2) := by
    rw [ImportedGap.coe_hom_of_nonneg hμ0.le, ImportedGap.coe_baseCoeff, ImportedGap.card_zeroTwoThree hLargeP]
    push_cast
    rfl
  have hg : ∀ u, (hom (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) u) (fun _ => l.toNNReal) μ : ℝ) =
      μ * fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) u ω := fun _ => ImportedGap.coe_hom_of_nonneg hμ0.le
  have hab : (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) +
      fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 2) ω = uniformLimitDensity (zeroTwoThreePoints p) ω := by
    exact_mod_cast (ImportedGap.triple_six_coeffs_supported_six_two hLargeP ω).1
  have hθ : ((doubleLowerThreshold η l : NNReal) : ℝ) = l * (2 - η / 2) :=
    Real.coe_toNNReal _ (by nlinarith)
  have hLEtaLeQuarter : l * η ≤ l / 4 := by nlinarith
  have hD0 := (uniformLimitDensity (zeroTwoThreePoints p) ω).2
  have ha0 := (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 6) ω).2
  have hSixTwoCoeffNonneg := (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 2) ω).2
  have hMuDensityNonneg : 0 ≤ μ * (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) := mul_nonneg hμ0.le hD0
  have hMuSixTwoLeDensity : μ * (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 2) ω : ℝ) ≤ μ * uniformLimitDensity (zeroTwoThreePoints p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have hMuSixSixLeDensity : μ * (fiberDensity (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 6) ω : ℝ) ≤ μ * uniformLimitDensity (zeroTwoThreePoints p) ω :=
    mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  rw [← NNReal.coe_le_coe, ← NNReal.coe_inj, NNReal.coe_sub_def, energy, Real.coe_toNNReal']
  simp only [NNReal.coe_add, hx, hg, hθ, hi2, lo]
  refine (and_assoc.mp ⟨?_, by linear_combination 3 * hw + μ * hab⟩)
  by_cases hSubset36 : 2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4
  · obtain ⟨hD, hEq51⟩ := ImportedGap.parameter_bounds hLargeP hSubset36.1 hSubset36.2 (OnePoint.some 6)
    obtain ⟨hTargetCoeffEq, hTargetCoeffSpec⟩ := ImportedGap.pointCoeff_eq_of_target (zeroTwoThreePoints p) (OnePoint.some 6) (OnePoint.some 6)
      (ω := ω) fun _ => hEq51
    have hE : μ * (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) = min (3 * l - 2 * μ) (4 * μ - 3 * l) := by
      rw [hD, mul_min_of_nonneg _ _ hμ0.le, show μ * (3 * (ω : ℝ) - 2) = 3 * l - 2 * μ by
        linear_combination 3 * hw, show μ * (4 - 3 * (ω : ℝ)) = 4 * μ - 3 * l by
        linear_combination -3 * hw]
    rw [hTargetCoeffEq, hTargetCoeffSpec _ (ImportedGap.projective_six_ne_two hLargeP).symm, NNReal.coe_zero, mul_zero, add_zero]
    refine ⟨by linarith, congrArg (max · 0) ?_⟩
    rcases le_total l μ with h | h
    · rw [min_eq_left (by linarith)] at hE
      rw [min_eq_left (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
    · rw [min_eq_right (by linarith)] at hE
      rw [min_eq_right (by linarith)]
      linear_combination (3 / 2) * hw + (1 / 2) * hE
  · have h5 : μ * (uniformLimitDensity (zeroTwoThreePoints p) ω : ℝ) ≤ 4 * (l * (1 - η / 4)) - 3 * l := by
      simpa only [lo] using WindowBounds.mul_density_le_of_outside_interval hP hμ hw hSubset36
    refine ⟨by linarith, ?_⟩
    rw [max_eq_right (by linarith), max_eq_right]
    rcases not_and_or.mp hSubset36 with h | h
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_left _ _).trans (by linarith)
    · have := mul_le_mul_of_nonneg_left (not_lt.mp h) hμ0.le
      exact (min_le_right _ _).trans (by linarith)

private theorem hom_eq_of_weight_bounds2 {γ : ℝ → NNReal}
    {μ : ℝ} (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) (hμ : 1 ≤ μ)
    (hPowLe49 : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (base_proof N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (fiberDensity N s u) γ μ = 0) ∧
      hom (base_proof N) γ μ + hom (fiberDensity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  by_cases h0 : γ μ = 0
  · have hb := ImportedGap.ZeroPreservingLipschitz.hom_eq_zero (ImportedGap.zeroPreservingLipschitz_baseProof N) h0
    refine ⟨by simp [hb, h0], fun u _ =>
      ImportedGap.ZeroPreservingLipschitz.hom_eq_zero (ImportedGap.zeroPreservingLipschitz_importedGapProof N s u) h0, ?_⟩
    simp [hb, h0, ImportedGap.ZeroPreservingLipschitz.hom_eq_zero (ImportedGap.zeroPreservingLipschitz_importedGapProof N s s) h0]
  obtain ⟨hUpperLeft, hUpperRight⟩ := hPowLe49.resolve_left h0
  have hm : (μ.toNNReal : ℝ) = μ := Real.coe_toNNReal _ (by linarith)
  have hω : ((γ μ / μ.toNNReal : NNReal) : ℝ) * μ = γ μ := by
    rw [NNReal.coe_div, hm, div_mul_cancel₀ _ (by linarith)]
  have h1 : 2 ≤ (N.card : ℝ) * ((γ μ / μ.toNNReal : NNReal) : ℝ) := by
    rw [NNReal.coe_div, hm, mul_div_assoc', le_div_iff₀ (by linarith)]
    exact hUpperLeft
  have h2 : γ μ / μ.toNNReal ≤ 1 :=
    div_le_one_of_le₀ (by rw [← NNReal.coe_le_coe, hm]; exact hUpperRight) (by positivity)
  obtain ⟨hd, hEq51⟩ := constant_weight_formula_le_one N _ h1 h2
  obtain ⟨hgs, hgu⟩ := ImportedGap.pointCoeff_eq_of_target N s s fun h => by rw [hEq51 h]; rfl
  have hle : uniformLimitDensity N (γ μ / μ.toNNReal) ≤ N.card * (γ μ / μ.toNNReal) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]; linarith
  have hbase : base_proof N (γ μ / μ.toNNReal) = 1 := by
    apply NNReal.eq
    rw [base_proof, NNReal.coe_div, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_natCast, hd,
      NNReal.coe_one, NNReal.coe_two]
    ring
  refine ⟨by simp [hom, hbase, h0], fun u hu => by simp [hom, hgu u hu], ?_⟩
  have hMuLeCardMulGamma : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [hm]; linarith
  apply NNReal.eq
  rw [hom, hom, hbase, hgs, NNReal.coe_sub hMuLeCardMulGamma, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
    NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one, hd, hm]
  linear_combination (N.card : ℝ) * hω



namespace TransportedFamily
open _root_.AuxiliaryTheory.PrimeCoordinates.TransportedFamily

variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M) {d d' : CoordSpace p}
    (hd : LinearIndependent (ZMod p) ![d, d'])
  {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ)

include hd hγ

theorem fibre_interp_add_of_fixed (N : Finset (OnePoint (ZMod p))) (y : OnePoint (ZMod p) → M.F)
    (hy : ∀ v ∈ N, B.isCancelledAll (y v)) (s) :
    fibreInterp p N (fun v => B.F γ (pencilLine p d d' v) ⊞₂ y v) s = fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s
        ⊞₂ fibreInterp p N y s ∧
    pairing2 (fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s) (fibreInterp p N y s) = 0 := by
  obtain ⟨B', -, hPreservesCancellation, hRatioEq8⟩ := ImportedGap.exists_renaming_transport B hd
  have hy' : ∀ v ∈ N, B'.isCancelledAll (y v) := fun v hVMem => hPreservesCancellation _ (hy v hVMem)
  simp only [hRatioEq8 γ hγ]
  refine ⟨ImportedGap.interpolationFormula_of_admissible B' N s hy' hγ |>.trans ?_, ?_⟩
  · rw [ImportedGap.fibreInterp_eq_interpField B' N s hγ]
  · rw [ImportedGap.fibreInterp_eq_interpField B' N s hγ, MetricCone.inner_comm]
    exact ImportedGap.AdmissibleScale.gram_field_eq_zero_of_cancelled B' (ImportedGap.admissibleScale_weightTarget N s hγ)
      ((TransportedFamily.isFibreClosedCone_cancelled B').fib N y s hy')

theorem fibre_interp_add_weights_of_disjoint {γ' : ℝ → ℝ≥0} (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0)
    (N : Finset (OnePoint (ZMod p))) (s) :
    fibreInterp p N (fun v => B.F (γ + γ') (pencilLine p d d' v)) s =
      fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s ⊞₂ fibreInterp p N
          (fun v => B.F γ' (pencilLine p d d' v)) s := by
  obtain ⟨B', -, -, hRatioEq8⟩ := ImportedGap.exists_renaming_transport B hd
  simp only [hRatioEq8 _ hγ, hRatioEq8 _ hγ', hRatioEq8 _ (hγ.add hγ')]
  rw [ImportedGap.fibreInterp_eq_interpField B' N s hγ, ImportedGap.fibreInterp_eq_interpField B' N s hγ',
    ImportedGap.fibreInterp_eq_interpField B' N s (hγ.add hγ')]
  exact ImportedGap.interpField_add_of_disjoint B' N s hγ hγ' h0

theorem fibre_interp_pencil_line_eq_add (N : Finset (OnePoint (ZMod p)))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) {s t}
        (hst : s ≠ t) :
    fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s =
      B.F (fun μ => N.card * γ μ - μ.toNNReal) (pencilLine p d d' s) ⊞₂
        B.F ({μ | γ μ ≠ 0}.indicator Real.toNNReal) (pencilLine p d d' t) := by
  obtain ⟨B', -, -, hB'⟩ := ImportedGap.exists_renaming_transport B hd
  have hw := fun μ (hμ : μ ∈ Set.Ico 1 (p : ℝ)) =>
    hom_eq_of_weight_bounds2 N s hμ.1 (h μ hμ)
  have hPairSpec := ImportedGap.projectiveVectors_independent (p := p) hst
  have hbase := ImportedGap.ZeroPreservingLipschitz.admissible_hom (ImportedGap.zeroPreservingLipschitz_baseProof N) hγ
  have hAdmissibleAt := fun u =>
    ImportedGap.ZeroPreservingLipschitz.admissible_hom (ImportedGap.zeroPreservingLipschitz_importedGapProof N s u) hγ
  have hk : isAdmissibleWeight p fun μ => (N.card : ℝ≥0) * γ μ - μ.toNNReal :=
    (hγ.smul _).sub2 measurable_real_toNNReal
  have hi1 : isAdmissibleWeight p ({μ | γ μ ≠ 0}.indicator Real.toNNReal) :=
    isAdmissibleWeight.id2.indicator3 ((measurableSet_singleton 0).preimage hγ.1).compl
  rw [show (fun v => B.F γ (pencilLine p d d' v)) = ImportedGap.ratio_scalar_descends B' γ from funext (hB' γ hγ),
    ImportedGap.fibreInterp_eq_interpField B' N s hγ, ImportedGap.ratIndicator,
    ImportedGap.AdmissibleScale.field_eq_of_two_point_support B' (ImportedGap.admissibleScale_weightTarget N s hγ) hst
      fun u hus _ μ hμ => (hw μ hμ).2.1 u hus,
    hB' _ (hk) s, hB' _ (hi1) t]
  congr 1
  · refine ImportedGap.F_congr_ae B' (hbase.add (hAdmissibleAt s)) (hk)
      (hPairSpec.ne_zero 0) ?_
    exact fun μ hμ => (hw μ hμ).2.2
  · refine ImportedGap.F_congr_ae B' (hbase.add (hAdmissibleAt t)) (hi1)
      (hPairSpec.ne_zero 1) ?_
    intro μ hμ
    simp [(hw μ hμ).1, (hw μ hμ).2.1 t hst.symm]

end TransportedFamily

theorem exists_integrand_fibre_interp_norm_sq (N : Finset (OnePoint (ZMod p))) : ∃ Q : ℝ → ℝ≥0 → ℝ, (∀ μ, Q μ 0 = 0) ∧
    (∀ γ, isAdmissibleWeight p γ → ∀ m : Measure ℝ, IsFiniteMeasure m → m (Set.Ico 1 (p : ℝ))ᶜ = 0 →
      Integrable (fun μ => Q μ (γ μ)) m) ∧
    ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (B : TransportedFamily p M) (d d' : CoordSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ γ, isAdmissibleWeight p γ → ∀ s, norm2 (fibreInterp p N (fun v => B.F γ (pencilLine p d d' v)) s) ^ 2 = ∫ μ, Q μ
          (γ μ) ∂B.m := by
  refine ⟨fun μ τ => ImportedGap.fieldEnergy (ImportedGap.hom (ImportedGap.base_proof N) (fun _ => τ) μ)
    (fun t => ImportedGap.hom (ImportedGap.fiberDensity N OnePoint.infty t) (fun _ => τ) μ), fun
        μ => ?_, ?_, ?_⟩
  · simp [fieldEnergy, (zeroPreservingLipschitz_baseProof N).hom_eq_zero (γ := fun _ => 0) (μ := μ) rfl,
      fun t => (zeroPreservingLipschitz_importedGapProof N OnePoint.infty t).hom_eq_zero (γ := fun _ => 0) (μ := μ) rfl]
  · intro γ hγ m hm hm0
    exact ImportedGap.AdmissibleScale.integrable_fieldEnergy (ImportedGap.admissibleScale_weightTarget N OnePoint.infty hγ) hm0
  · intro M B d d' hd γ hγ s
    obtain ⟨B', hm, -, hRatioEq8⟩ := ImportedGap.exists_renaming_transport B hd
    simp only [hRatioEq8 γ hγ]
    rw [ImportedGap.fibreInterp_eq_interpField B' N s hγ, ImportedGap.ratIndicator,
      ImportedGap.AdmissibleScale.norm_field_sq_eq_integral B' (ImportedGap.admissibleScale_weightTarget N s hγ), hm]
    exact integral_congr_ae (ae_of_all _ fun μ => field_energy_hom_independent_of_point N s OnePoint.infty γ μ)

theorem exists_admissible_fibre_interp_weights {η l : ℝ} (h : WindowBounds p η l) : ∃ lowerWeight2 upperWeight : ℝ → ℝ≥0, isAdmissibleWeight p lowerWeight2
    ∧ isAdmissibleWeight p upperWeight ∧
    (∀ μ ∈ Set.Ico (1 : ℝ) p, upperWeight μ ≤ doubleLowerThreshold η l ∧ lowerWeight2 μ - doubleLowerThreshold η l = energy η l μ ∧
        (lowerWeight2 μ + upperWeight μ : ℝ) = 3 * l) ∧
    ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure p)) (B : TransportedFamily p M) (d d' : CoordSpace p), LinearIndependent (ZMod p) ![d, d'] →
      ∀ S : Set ℝ, MeasurableSet S →
        fibreInterp p (zeroTwoThreePoints p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (pencilLine p d d' v))
            (6 : ZMod p) =
          B.F (S.indicator lowerWeight2) (pencilLine p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator upperWeight)
              (pencilLine p d d' (2 : ZMod p)) := by
  have hLargeP := h.hSevenLeP4
  have hb := ImportedGap.zeroPreservingLipschitz_baseProof (zeroTwoThreePoints p)
  have hg := ImportedGap.zeroPreservingLipschitz_importedGapProof (zeroTwoThreePoints p) (OnePoint.some 6)
  have hc := isAdmissibleWeight.const (p := p) l.toNNReal
  have hSumAdmissible := (ImportedGap.ZeroPreservingLipschitz.admissible_hom hb hc).add
    (ImportedGap.ZeroPreservingLipschitz.admissible_hom (hg (OnePoint.some 6)) hc)
  have hp2 := (ImportedGap.ZeroPreservingLipschitz.admissible_hom hb hc).add
    (ImportedGap.ZeroPreservingLipschitz.admissible_hom (hg (OnePoint.some 2)) hc)
  refine ⟨_, _, hSumAdmissible, hp2, fun μ hμ => hom_weight_bounds_and_sum h hμ, ?_⟩
  intro M B d d' hd S hS
  obtain ⟨B', -, -, hRatioEq8⟩ := ImportedGap.exists_renaming_transport B hd
  have hIndicatorC := hc.indicator3 hS
  simp only [hRatioEq8 _ hIndicatorC, hRatioEq8 _ (hSumAdmissible.indicator3 hS), hRatioEq8 _ (hp2.indicator3 hS)]
  rw [ImportedGap.fibreInterp_eq_interpField B' _ _ hIndicatorC, ImportedGap.ratIndicator, ImportedGap.AdmissibleScale.field_eq_of_two_point_support B'
    (ImportedGap.admissibleScale_weightTarget _ _ hIndicatorC) (ImportedGap.projective_six_ne_two hLargeP) fun u hUFirst h2 μ _ => by
      simp only [ImportedGap.hom, ((ImportedGap.triple_six_coeffs_supported_six_two hLargeP _).2 u hUFirst h2), mul_zero]]
  simp only [ImportedGap.ZeroPreservingLipschitz.hom_indicator hb, ImportedGap.ZeroPreservingLipschitz.hom_indicator (hg _),
    Set.indicator_add']

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
