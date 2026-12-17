/- Reading edition
Over a Galois number field, assuming an approximation hypothesis, finds an exponent c
bounding log-window-weighted tent approximations, using bounds on single-layer profiles,
mollifier integrals, window weight ranges, and elementary error inequalities.
-/

module
public import P.AuxiliaryBounds.S.ShortIntervalWeightStatement
public import P.AuxiliaryBounds.I.IteratedShaveBumpExponent
public import P.AuxiliaryBounds.F.FieldApproximantCombination
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.P.PrimePowerReductionCompatibility
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
public import P.ZeroEstimates.L.LogarithmicMollifierWindowEstimates
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransferPart2
public import P.AuxiliaryBounds.S.SmoothedBumpProfileTransfer
public import P.AuxiliaryBounds.T.TentBumpAndIteratedShaving
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
public import P.AuxiliaryBounds.L.LogMeasureAndCutDistanceBounds
public import P.ZeroEstimates.L.LogWindowSamplingError
public import P.AuxiliaryBounds.S.ShavedTentBoundFromPlateau
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

private theorem single_layer_profile_decreasing {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    IsDecreasingProfile 1 (singleLayerProfile γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold singleLayerProfile
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold singleLayerProfile
    split_ifs
    · exact hB μ
    · simp
  · unfold singleLayerProfile
    split_ifs <;> simp_all
  · unfold singleLayerProfile
    simp [show m ≠ 0 by omega]

private theorem admissible_of_measurable_const_weights (ω : PrimeWeights2) {S : ℝ} (hS : 1 ≤ S) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) (hBS : (B : ℝ) ≤ S) (hLogBound28 : ∀ P ∈ ω.S, Real.log P ≤ S) :
    HasUniformProfileBounds ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile γ) := by
  refine ⟨fun P _ => ⟨fun _ => single_layer_profile_decreasing hγ hB, fun _ m μ => ?_⟩, by simpa using hS,
    fun P hP => by simpa using hLogBound28 P hP⟩
  dsimp only [singleLayerProfile]
  split_ifs
  · exact (NNReal.coe_le_coe.2 (hB μ)).trans hBS
  · simp only [Pi.zero_apply, NNReal.coe_zero]
    linarith

private theorem sum_smul_single_layer_profile (s : Finset ℤ) (c : ℝ≥0) (γ : ℤ → ℝ → ℝ≥0) :
    (∑ j ∈ s, c • fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile (γ j)) =
      fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => ∑ j ∈ s, c * γ j μ := by
  funext P α m μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, singleLayerProfile]
  split_ifs <;> simp

private theorem integral_radial_mollifier_le_one {e : ℝ → ℝ} {η : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η)
    (hEtaLeFifth : η ≤ 1 / 5) : ∫ x, e x ≤ 1 := by
  have hle : ∀ x, e x ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : e x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · have hm := he.supp x hx
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact he.leHalf x
  calc ∫ x, e x ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he.nonneg)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (Filter.Eventually.of_forall hle)
    _ = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp

private theorem log_window_weight_nonneg {e : ℝ → ℝ} {η h β : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η) (hEtaLeFifth : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : 0 ≤ logWindowWeight e η h β j₁ j₂ μ := by
  unfold logWindowWeight
  split_ifs
  · exact (normalized_window_mem_unit_interval he hη hEtaLeFifth hh hh' _ _ _).1
  · exact le_rfl

private theorem log_window_weight_le_one {e : ℝ → ℝ} {η h β : ℝ} (he : IsLocalizedCutoff η e) (hη : 0 < η) (hEtaLeFifth : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : logWindowWeight e η h β j₁ j₂ μ ≤ 1 := by
  unfold logWindowWeight
  split_ifs
  · exact (normalized_window_mem_unit_interval he hη hEtaLeFifth hh hh' _ _ _).2
  · norm_num

private theorem measurable_log_window_weight (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (logWindowWeight e η h β j₁ j₂) := by
  unfold logWindowWeight
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_from_top (f := fun t : ℤ => normalizedWindowSum e η h j₁ j₂ t)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

private theorem combined_error_terms_bound (c₁ : ℕ) {lq z Φ logCoeff2 powerCoeff2 A h η L S : ℝ} (hL : 100 ≤ L) (hAPos3 : 0 < A)
    (hqz : lq ≤ z) (hZNonneg3 : 0 ≤ z) (hX1 : 0 ≤ logCoeff2) (h1 : logCoeff2 ≤ Φ + 500 * A * h / η ^ 2) (h2 : powerCoeff2 ≤ 100 * A / η)
    (hInvEtaLeL : 1 / η ≤ L) (hSPowLeA : S ^ 30 ≤ A) :
    lq * logCoeff2 + L ^ c₁ * powerCoeff2 + S ^ 30 ≤ z * Φ + A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) := by
  have hLPos11 : 0 < L := by linarith
  have hProductBound := mul_le_mul hqz h1 hX1 hZNonneg3
  have hLPowMulBound := mul_le_mul_of_nonneg_left h2 (pow_nonneg hLPos11.le c₁)
  have step3 : 100 * A / η ≤ 100 * A * L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hInvEtaLeL (by linarith)
  have step4 := mul_le_mul_of_nonneg_left step3 (pow_nonneg hLPos11.le c₁)
  have e1 : 100 * L ^ (c₁ + 1) ≤ L ^ (c₁ + 2) := by
    rw [pow_succ L (c₁ + 1)]
    exact mul_le_mul_of_nonneg_left hL (pow_nonneg hLPos11.le _) |>.trans_eq' (by ring)
  have e2 : 1 ≤ L ^ (c₁ + 2) := one_le_pow₀ (by linarith)
  have hExpEqPow2 : 2 * L ^ (c₁ + 2) ≤ L ^ (c₁ + 3) := by
    rw [pow_succ L (c₁ + 2)]
    have hDoubleBound3 : (2 : ℝ) ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left hDoubleBound3 (pow_nonneg hLPos11.le _) |>.trans_eq' (by ring)
  have hLPowThreeLeSeventy : L ^ (c₁ + 3) ≤ L ^ (c₁ + 70) := pow_le_pow_right₀ (by linarith) (by omega)
  have hHundredLPowAddOneLe : 100 * L ^ (c₁ + 1) + 1 ≤ L ^ (c₁ + 70) := by linarith
  have step5 := mul_le_mul_of_nonneg_left hHundredLPowAddOneLe hAPos3.le
  have hLPowMulFactor : L ^ c₁ * (100 * A * L) = A * (100 * L ^ (c₁ + 1)) := by ring
  have hZMulExpand : z * (Φ + 500 * A * h / η ^ 2) = z * Φ + A * (500 * z * h / η ^ 2) := by ring
  have hfin : A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) = A * (500 * z * h / η ^ 2) + A * L ^ (c₁ + 70) := by
    ring
  have hAMulAddOne : A * (100 * L ^ (c₁ + 1) + 1) = A * (100 * L ^ (c₁ + 1)) + A := by ring
  rw [hfin]
  linarith only [hProductBound, hLPowMulBound, step4, hLPowMulFactor, hZMulExpand, step5, hSPowLeA, hAMulAddOne]

private theorem error_sum_le_power_bound (c₁ : ℕ) {K c S L h η s : ℝ} (hL : 100 ≤ L) (hS0 : 0 < S) (hK1 : 1 ≤ K)
    (hc1 : c ≤ 1) (hh : 0 ≤ h) (hη : 0 < η) (hs : 0 ≤ s) :
    K * (c * (L ^ c₁ / S)) + 1 / S + 550 * h / η * s ≤ L ^ (c₁ + 70) * (K / S + h / η * s) := by
  have hLPos11 : 0 < L := by linarith
  have hOneLeL4 : 1 ≤ L := by linarith
  have hLPowDivSNonneg : 0 ≤ L ^ c₁ / S := div_nonneg (pow_nonneg hLPos11.le _) hS0.le
  have f1 : K * (c * (L ^ c₁ / S)) ≤ K * (L ^ c₁ / S) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have f2 : 1 / S ≤ K * (L ^ c₁ / S) := by
    have : 1 / S ≤ L ^ c₁ / S := div_le_div_of_nonneg_right (one_le_pow₀ hOneLeL4) hS0.le
    have := mul_le_mul_of_nonneg_right hK1 hLPowDivSNonneg
    linarith
  have hDoubleBound3 : 2 * L ^ c₁ ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ hOneLeL4 (by omega : c₁ + 1 ≤ c₁ + 70)
    rw [pow_succ] at h1
    have hTwoLeL : (2 : ℝ) ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left hTwoLeL (pow_nonneg hLPos11.le c₁)
    linarith
  have hFiveFiftyLeLPow : 550 ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ hOneLeL4 (by omega : 2 ≤ c₁ + 70)
    nlinarith
  have hTwiceKTermLe : 2 * (K * (L ^ c₁ / S)) ≤ L ^ (c₁ + 70) * (K / S) := by
    calc 2 * (K * (L ^ c₁ / S)) = K / S * (2 * L ^ c₁) := by ring
      _ ≤ K / S * L ^ (c₁ + 70) := mul_le_mul_of_nonneg_left hDoubleBound3 (div_nonneg (by linarith) hS0.le)
      _ = L ^ (c₁ + 70) * (K / S) := by ring
  have hScaledEtaTermLe : 550 * h / η * s ≤ L ^ (c₁ + 70) * (h / η * s) := by
    calc 550 * h / η * s = 550 * (h / η * s) := by ring
      _ ≤ L ^ (c₁ + 70) * (h / η * s) := mul_le_mul_of_nonneg_right hFiveFiftyLeLPow (mul_nonneg (div_nonneg hh hη.le) hs)
  have : L ^ (c₁ + 70) * (K / S + h / η * s) = L ^ (c₁ + 70) * (K / S) + L ^ (c₁ + 70) * (h / η * s) := by ring
  rw [this]
  linarith

theorem log_window_approximation_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : DepthOnePlateauApproximation L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 100 ≤ xVal2 → Real.log S ≤ xVal2 → Real.log G ≤ xVal2 → xVal2 ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ xVal2 → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) ^ 4 ≤ G →
    ω.SupportedIn ((l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) ^ c) (Real.exp xVal2) → w.HasVanishingLift ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * xVal2 →
    w.SizeParams ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (logWindowWeight (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ => q)
      (z * (∫ μ, logWindowWeight (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * (500 * z * h / η ^ 2 + xVal2 ^ c))
      (xVal2 ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c₁, hc₁⟩ := ShavedTentBounds.exists_exponent_integral_weight_bound L hP
  refine ⟨c₁ + 70, ?_⟩
  intro w ω β S G xVal2 η h l z Y b q hBaseCoordNeZero hqPos j₁ j₂ hreg hcLarge hL hLogS hGScale hLc hη hEtaLeFifth hEtaAux hh hh' hj hK hlPos hSl hY hG hW hT hb
    hlb hConstantCase2 hbq hqz hz
  have he : IsLocalizedCutoff η (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) := iteratedBump_isRadialMollifier hη hEtaLeFifth (by linarith)
  have hS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hOneLeL4 : 1 ≤ xVal2 := by linarith
  have hLPos11 : 0 < xVal2 := by linarith
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hZNonneg3 : 0 ≤ z := hLogQNonneg.trans hqz
  have hAPos3 : 0 < (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := mul_pos hlPos (Real.exp_pos _)
  have hK1 : (1 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₂ - j₁)
  have hcard : ((Finset.Ico j₁ j₂).card : ℝ) = (((j₂ - j₁ : ℤ) : ℝ)) := by
    have : ((Finset.Ico j₁ j₂).card : ℤ) = j₂ - j₁ := by
      rw [Int.card_Ico]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hSqrtSLeS : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have hIndexDiffLeS : (((j₂ - j₁ : ℤ) : ℝ)) ≤ S := hK.trans hSqrtSLeS
  have hFourthRootSLeS : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have hLLeS : xVal2 ≤ S := ((le_self_pow₀ hOneLeL4 (by omega : c₁ + 70 ≠ 0)).trans hLc).trans hFourthRootSLeS
  have hLPowLeS : xVal2 ^ c₁ ≤ S := ((pow_le_pow_right₀ hOneLeL4 (by omega : c₁ ≤ c₁ + 70)).trans hLc).trans hFourthRootSLeS
  have hLogQLeS : Real.log q ≤ S := (Setup2.SizeParams.toBase5 w hConstantCase2 ()).1
  have hLogPLeS : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP =>
    ((Real.log_le_log (by exact_mod_cast P.2.pos) (hW P hP).2).trans (Real.log_exp xVal2).le).trans hLLeS
  have hSPowLeUpperScale : S ^ (c₁ + 70) ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := hSl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (windowRadius η h) : (0 : ℝ) ≤ windowRadius η h)]) hh.le)) hlPos.le)
  have hOneLeUpperScale : 1 ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := (one_le_pow₀ hS1).trans hSPowLeUpperScale
  have hSPowLeA : S ^ 30 ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := (pow_le_pow_right₀ hS1 (by omega)).trans hSPowLeUpperScale
  have hTwiceSSqLeUpperScale : 2 * S ^ 2 ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := by
    have h3 : 2 * S ^ 2 ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg S]
    exact h3.trans ((pow_le_pow_right₀ hS1 (by omega)).trans hSPowLeUpperScale)
  have haG : (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) ^ 2 ≤ G := (pow_le_pow_right₀ hOneLeUpperScale (by norm_num)).trans hG
  have hl : ∀ j ∈ Finset.Ico j₁ j₂, S ^ (c₁ + 70) ≤ l * Real.exp ((j : ℝ) * h) ∧
      l * Real.exp ((j : ℝ) * h) ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := by
    intro j hjm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hjm
    have hLowerIndexLeJ : (j₁ : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ j₂ := by exact_mod_cast h2.le
    exact ⟨hSl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right hLowerIndexLeJ hh.le)) hlPos.le),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg (windowRadius η h) : (0 : ℝ) ≤ windowRadius η h)]) hh.le)) hlPos.le⟩
  have hEtaStepEstimate := sample_sum_lower_bound he hη hEtaLeFifth hh hh'
  have hFiftyHLeEta : 50 * h ≤ η := by nlinarith
  have hOneLeAux : 1 ≤ (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) hEtaStepEstimate
  have hAuxPos : 0 < (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) := by linarith
  obtain ⟨c0, hCZeroEq⟩ : ∃ c0 : ℝ≥0, c0 = (1 / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h)).toNNReal := ⟨_, rfl⟩
  have hc0 : (c0 : ℝ) = 1 / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) := by rw [hCZeroEq]; exact Real.coe_toNNReal _ (by positivity)
  have hCZeroLeOne : c0 ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc0, NNReal.coe_one]; exact (div_le_one hAuxPos).2 hOneLeAux
  have hCZeroRealLeOne : (c0 : ℝ) ≤ 1 := by exact_mod_cast hCZeroLeOne
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ → ℝ≥0,
      γ = fun (j : ℤ) (μ : ℝ) => iteratedShave xVal2 (tentBumpNN η) (μ / (l * Real.exp ((j : ℝ) * h))) := ⟨_, rfl⟩
  have hGammaMeasurable : ∀ j, Measurable (γ j) := fun j => by
    rw [hγ]; exact (measurable_iteratedBump η xVal2).comp (measurable_id.div_const _)
  have hGammaLeOne : ∀ j μ, γ j μ ≤ 1 := fun j μ => by
    rw [hγ, ← NNReal.coe_le_coe]
    have := he.leHalf (μ / (l * Real.exp ((j : ℝ) * h)))
    show (iteratedShave xVal2 (tentBumpNN η) (μ / (l * Real.exp ((j : ℝ) * h))) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    linarith
  have hI0 : 0 ≤ (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) := integral_nonneg fun x => he.nonneg x
  have hI1 : (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) ≤ 1 := integral_radial_mollifier_le_one he hη hEtaLeFifth
  have hGammaCondition : ∀ j ∈ Finset.Ico j₁ j₂, w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile (γ j)) β
      (fun _ => q) (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁) (xVal2 ^ c₁ / S) := by
    intro j hjm
    rw [hγ]
    exact hc₁ (c₁ + 70) (by omega) w ω β S G xVal2 η _ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) Y b q hreg hcLarge hL hLogS hGScale hLc hη hEtaLeFifth hEtaAux (hl j hjm).1
      (hl j hjm).2 hY hG hW hT hb hlb hConstantCase2 hbq (hqz.trans hz)
  have hIndexTermBounds : ∀ j ∈ Finset.Ico j₁ j₂, 0 ≤ (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁) ∧ (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁) ≤ 2 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * S := by
    intro j hjm
    have hExpScaleNonneg : 0 ≤ l * Real.exp ((j : ℝ) * h) := mul_nonneg hlPos.le (Real.exp_pos _).le
    have hla := (hl j hjm).2
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg hExpScaleNonneg hI0) hLogQNonneg) (mul_nonneg hExpScaleNonneg (pow_nonneg hLPos11.le _)), ?_⟩
    have e1 : l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * 1 := mul_le_mul hla hI1 hI0 (by linarith)
    have e2 := mul_le_mul e1 hLogQLeS hLogQNonneg (by linarith)
    have hExpEqPow2 := mul_le_mul hla hLPowLeS (pow_nonneg hLPos11.le _) (by linarith)
    linarith
  intro X hX
  have hA : ∀ j ∈ Finset.Ico j₁ j₂, w.HasWeightedApprox ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile (γ j))
      (fun α o => lift2 (w.galoisConjugateBasis β) (X α o)) ((c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁)) ((c0 : ℝ) * (xVal2 ^ c₁ / S)) := fun j hjm =>
    (hGammaCondition j hjm X hX).smul_of_le_one hS0.le hreg.2.1 (fun P _ _ => single_layer_profile_decreasing (hGammaMeasurable j) (hGammaLeOne j)) hCZeroLeOne
  have hScaledGammaShiftChain : ∀ j ∈ Finset.Ico j₁ j₂, w.ShiftChainCondition ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile (γ j))
      (fun α o => lift2 (w.galoisConjugateBasis β) (X α o)) := by
    intro j _
    have : (c0 • fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile (γ j)) =
        fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => c0 * γ j μ := by
      simpa using sum_smul_single_layer_profile {j} c0 γ
    rw [this]
    exact shift_chain_of_integer_lifts w hS1 hreg.2.1 (admissible_of_measurable_const_weights ω hS1 ((hGammaMeasurable j).const_mul c0)
      (fun μ => mul_le_one' hCZeroLeOne (hGammaLeOne j μ)) (by simpa using hS1) hLogPLeS) hConstantCase2 hX
  have hgm : Measurable fun μ => ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ :=
    Finset.measurable_sum _ fun j _ => (hGammaMeasurable j).const_mul c0
  have hGammaSumLeCard : ∀ μ, ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ ≤ ((Finset.Ico j₁ j₂).card : ℝ≥0) := fun μ => by
    simpa using Finset.sum_le_card_nsmul (Finset.Ico j₁ j₂) (fun j => c0 * γ j μ) 1
      (fun j _ => mul_le_one' hCZeroLeOne (hGammaLeOne j μ))
  have hIntervalCardLeS : (((Finset.Ico j₁ j₂).card : ℝ≥0) : ℝ) ≤ S := by
    rw [NNReal.coe_natCast, hcard]; exact hIndexDiffLeS
  have hGammaSumAux := admissible_of_measurable_const_weights ω hS1 hgm hGammaSumLeCard hIntervalCardLeS hLogPLeS
  have hSumShiftChain : w.ShiftChainCondition ω S 1 (∑ j ∈ Finset.Ico j₁ j₂, c0 • fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile (γ j))
      (fun α o => lift2 (w.galoisConjugateBasis β) (X α o)) := by
    rw [sum_smul_single_layer_profile]
    exact shift_chain_of_integer_lifts w hS1 hreg.2.1 hGammaSumAux hConstantCase2 hX
  have hTwiceSLeTwiceSSq : 2 * S ≤ 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 hS0.le
    rw [mul_one] at this
    rw [sq]
    linarith
  have hTwiceSLeUpperScale : 2 * S ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := hTwiceSLeTwiceSSq.trans hTwiceSSqLeUpperScale
  have hTwiceScaleSLeScaleSq : 2 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * S ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) ^ 2 := by
    calc 2 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * S = (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * (2 * S) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := mul_le_mul_of_nonneg_left hTwiceSLeUpperScale hAPos3.le
      _ = (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) ^ 2 := by ring
  have hScaledIndexTermBound : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁) ≤ G := fun j hjm =>
    ((mul_le_of_le_one_left (hIndexTermBounds j hjm).1 hCZeroRealLeOne).trans (hIndexTermBounds j hjm).2).trans (hTwiceScaleSLeScaleSq.trans haG)
  have hScaledSumBound : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁) ≤ G := by
    calc ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁) ≤ ∑ j ∈ Finset.Ico j₁ j₂, 2 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * S :=
          Finset.sum_le_sum fun j hjm => (mul_le_of_le_one_left (hIndexTermBounds j hjm).1 hCZeroRealLeOne).trans (hIndexTermBounds j hjm).2
      _ = ((Finset.Ico j₁ j₂).card : ℝ) * (2 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (2 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * S) := mul_le_mul_of_nonneg_right (hcard ▸ hIndexDiffLeS)
          (mul_nonneg (mul_nonneg (by norm_num) hAPos3.le) hS0.le)
      _ = (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * (2 * S ^ 2) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := mul_le_mul_of_nonneg_left hTwiceSSqLeUpperScale hAPos3.le
      _ ≤ G := by rw [← sq]; exact haG
  have hScaledLPowDivSLeOne : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (xVal2 ^ c₁ / S) ≤ 1 := fun j _ =>
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg hLPos11.le _) hS0.le) hCZeroRealLeOne).trans ((div_le_one hS0).2 hLPowLeS)
  have hsum := ZeroEstimates.Field.Quantitative2.Setup2.HasWeightedApprox.sum2 hreg (Finset.Ico j₁ j₂) (hcard ▸ hIndexDiffLeS) hScaledGammaShiftChain hSumShiftChain hScaledIndexTermBound hScaledSumBound hScaledLPowDivSLeOne hA
  rw [sum_smul_single_layer_profile] at hsum
  have hGammaSumCoeEq : ∀ μ, ((∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.Ico j₁ j₂, (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) (μ / (l * Real.exp ((j : ℝ) * h))) / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) := by
    intro μ
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NNReal.coe_mul, hc0, hγ]
    ring
  have hWindowToNNRealCoeEq : ∀ μ, ((logWindowWeight (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h l j₁ j₂ μ).toNNReal : ℝ) = logWindowWeight (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h l j₁ j₂ μ :=
    fun μ => Real.coe_toNNReal _ (log_window_weight_nonneg he hη hEtaLeFifth hh hh' j₁ j₂ μ)
  have hIndexSpanAddOneNonneg : 0 ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := add_nonneg (mul_nonneg (by linarith) hh.le) zero_le_one
  have hEtaSqLeOneDivTwentyFive : η ^ 2 ≤ 1 / 25 := by
    have := mul_le_mul hEtaLeFifth hEtaLeFifth hη.le (by norm_num)
    rw [sq]; linarith
  have hCeilMulHLeEtaAddH : (windowRadius η h : ℝ) * h ≤ η + h := by
    have h1 : (windowRadius η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (div_nonneg hη.le hh.le)
    have h2 : (η / h + 1) * h = η + h := by field_simp
    have h3 := mul_lt_mul_of_pos_right h1 hh
    rw [h2] at h3
    exact h3.le
  have hLogScaleRatioLe : Real.log ((l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) / (l * Real.exp (((j₁ : ℝ) - windowRadius η h) * h))) ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := by
    rw [mul_div_mul_left _ _ hlPos.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    linarith
  have hAB : (l * Real.exp (((j₁ : ℝ) - windowRadius η h) * h)) ≤ (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (windowRadius η h) : (0 : ℝ) ≤ windowRadius η h)]) hh.le)) hlPos.le
  have hδ : 0 ≤ 550 * h / η := div_nonneg (by linarith) hη.le
  have hr : 0 ≤ (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have hWindowAux := admissible_of_measurable_const_weights ω hS1 (measurable_log_window_weight (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h l j₁ j₂).real_toNNReal (B := 1)
    (fun μ => Real.toNNReal_le_one.2 (log_window_weight_le_one he hη hEtaLeFifth hh hh' j₁ j₂ μ)) (by simpa using hS1) hLogPLeS
  have hSumEstimate := hsum.weights_perturb hGammaSumAux hWindowAux hr (by
    intro P _
    simp only [Finset.univ_unique, Finset.sum_singleton, Cone.logDistanceSq2, Finset.range_one, singleLayerProfile, ↓reduceIte]
    calc _ ≤ (550 * h / η) ^ 2 * Real.log ((l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) / (l * Real.exp (((j₁ : ℝ) - windowRadius η h) * h))) :=
          ShavedTentBounds.logDistance_le_sq_mul_log (mul_pos hlPos (Real.exp_pos _)) hAB hδ (fun μ => by
            rw [hGammaSumCoeEq, hWindowToNNRealCoeEq]
            exact ShavedTentBounds.log_window_weight_error_le he hη hEtaLeFifth hh hh' hlPos j₁ j₂ μ) (fun μ hMuCondition => by
            refine ShavedTentBounds.mem_exp_interval_of_window_error he hη hEtaLeFifth hh hh' hlPos j₁ j₂ μ fun heq => hMuCondition ?_
            apply NNReal.coe_injective
            rw [hGammaSumCoeEq, hWindowToNNRealCoeEq]
            exact heq)
      _ ≤ (550 * h / η) ^ 2 * ((((j₂ - j₁ : ℤ) : ℝ)) * h + 1) := mul_le_mul_of_nonneg_left hLogScaleRatioLe (sq_nonneg _)
      _ = (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hIndexSpanAddOneNonneg])
  have hsplit : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * xVal2 ^ c₁) =
      Real.log q * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) +
        xVal2 ^ c₁ * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc0]
    ring
  have h1 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) ≤
      (∫ μ, logWindowWeight (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h l j₁ j₂ μ) + 500 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) * h / η ^ 2 := scaled_integral_sum_le_window_integral he hη hEtaLeFifth hh hh' hlPos j₁ j₂
  have h2 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) ≤ 100 * (l * Real.exp (((j₂ : ℝ) + windowRadius η h) * h)) / η :=
    normalized_exp_sum_le he hη hEtaLeFifth hh hh' hlPos j₁ j₂
  have hX1 : 0 ≤ ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) / (sampleSum (fun x => (iteratedShave xVal2 (tentBumpNN η) x : ℝ)) η h) :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg hlPos.le (Real.exp_pos _).le) hI0) hAuxPos.le
  refine hSumEstimate.mono ?_ ?_
  · rw [hsplit]
    exact combined_error_terms_bound c₁ hL hAPos3 hqz hZNonneg3 hX1 h1 h2 hEtaAux hSPowLeA
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact error_sum_le_power_bound c₁ hL hS0 hK1 hCZeroRealLeOne hh.le hη (Real.sqrt_nonneg _)

end ZeroEstimates.Field.Quantitative2
