/- Reading edition
Derives a uniform sieve-type bound hypothesis from the positive path hypothesis, enlarging
the exponent by forty.
-/

module
public import P.ZeroEstimates.P.PositivePathHypothesisStatement
public import P.ZeroEstimates.P.PiecewisePeakProfileHypothesis
public import P.ZeroEstimates.I.IteratedLayeredAndExitCertificates
public import P.ZeroEstimates.R.RegularVectorsSwapAndExit
public import P.ZeroEstimates.P.PositivePathStepBound
public import P.ZeroEstimates.Q.QuadraticBarrierForThresholdIteration
public import P.ZeroEstimates.P.PrimePowerGainLogContinuity
public import P.ZeroEstimates.P.PlainLimitProfileOperations
public import P.ZeroEstimates.P.PlainLimitApproximationBasics
public import P.ZeroEstimates.M.MeasurableGainIteratesAndHeightBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem sieveBound_of_positivePath (h : positivePathHypothesis) : ParameterizedProfileApproximation := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀ + 40, ?_⟩
  intro w ω S G L z lam Y n B N k q _ hreg hThin hL2 hLogLeS hGProperty hLocFamily hTwoLe hB hnS hNLe hPowLeY3 hCeil hYBound3 hGScale hMemAll hHeightBound hqz hzLeS
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · intro X hX
    have h0 : (fun (_ : Nat.Primes) (_ : Unit) => thresholdProfile (rampDefectProfile k lam) (1 / (2 * (B : ℝ))) 0) = 0 := by
      funext P u
      exact GainIterationEstimates.gain_iterate_zero _ _
    rw [h0]
    exact (w.approx_zero_weights ω hS0.le n _).mono (by simp) (by simp)
  have hOneLePow : (1 : ℝ) ≤ S ^ (c₀ + 40) := one_le_pow₀ hS1
  have hOneLeKReal : (1 : ℝ) ≤ k := hOneLePow.trans hPowLeY3
  have hkPos : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hPowLeKPow : S ^ (c₀ + 40) ≤ ((k : ℝ) * S) ^ (c₀ + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left hS0.le hOneLeKReal) _
  have ht : S ^ (c₀ + 40) ≤ lam / k := hPowLeKPow.trans hCeil
  have hLamPos : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have : lam / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith [pow_pos hS0 (c₀ + 40)]
  have hLamDivKLeLam : lam / k ≤ lam := div_le_self hLamPos.le hOneLeKReal
  have hPowLeLam : S ^ (c₀ + 40) ≤ lam := ht.trans hLamDivKLeLam
  have hOneLeLam : (1 : ℝ) ≤ lam := hOneLePow.trans hPowLeLam
  have hLamLeY : lam ≤ Y := (le_self_pow₀ hOneLeLam (by omega)).trans hYBound3
  have hPowLeY2 : S ^ (c₀ + 40) ≤ Y := hPowLeLam.trans hLamLeY
  have hOneLeY : (1 : ℝ) ≤ Y := hOneLeLam.trans hLamLeY
  have hYPos : (0 : ℝ) < Y := by linarith
  have hKMulLamDivKEqLam : (k : ℝ) * (lam / k) = lam := mul_div_cancel₀ lam (by linarith)
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra hNonzero
    rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
    have := ω.weightSum3
    rw [hNonzero, Finset.sum_empty] at this
    norm_num at this
  have hfq : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hMemAll ()).2
  have hOneLeSPowTwenty : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have hPPowLeQ : ∀ P ∈ ω.S, (P : ℝ) ^ n ≤ q := by
    intro P hP
    have h1 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * S ^ 20 by linarith) h1
    linarith [hfq P hP]
  have hOneLeQ : (1 : ℝ) ≤ q := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.primeGe P₀ hP₀
    exact (one_le_pow₀ (by linarith)).trans (hPPowLeQ P₀ hP₀)
  have hqRealPos : (0 : ℝ) < q := by linarith
  have hSPowTwentyLeQ : S ^ 20 ≤ (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ 4 * (P₀ : ℝ) ^ n := by
      have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.primeGe P₀ hP₀
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ (P₀ : ℕ) by linarith) (n := n)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ S ^ 20)
    linarith [hfq P₀ hP₀]
  have hNLogPLeZ : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ z := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast (P.2.pos)
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) (hPPowLeQ P hP)).trans hqz
  have hTwentyLogSLeZ : 20 * Real.log S ≤ z := by
    rw [show (20 : ℝ) * Real.log S = Real.log (S ^ 20) by rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log (by positivity) hSPowTwentyLeQ).trans hqz
  have hSevenLePZero : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.primeGe P₀ hP₀
  have hOneLeLogPZero : 1 ≤ Real.log (P₀ : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hOneLeLogS : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hS0]
    linarith [Real.exp_one_lt_d9]
  have hYLeP : (Y : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast (hThin P₀ hP₀).1.le
  have hLogYLeLogPZero : Real.log Y ≤ Real.log (P₀ : ℕ) := Real.log_le_log hYPos hYLeP
  have hNLogYLeZ : (n : ℝ) * Real.log Y ≤ z :=
    (mul_le_mul_of_nonneg_left hLogYLeLogPZero (Nat.cast_nonneg _)).trans (hNLogPLeZ P₀ hP₀)
  have hnz : (n : ℝ) ≤ z := by
    have h1 := hNLogPLeZ P₀ hP₀
    have h2 := mul_le_mul_of_nonneg_left hOneLeLogPZero (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hNineLeN : 9 ≤ n := by omega
  have hNineLeN2 : (9 : ℝ) ≤ n := by exact_mod_cast hNineLeN
  have hLogSLeLogY : ((c₀ + 40 : ℕ) : ℝ) * Real.log S ≤ Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hPowLeY2
  have hZLower : (360 : ℝ) ≤ z := by
    have hFortyLe : (40 : ℝ) ≤ ((c₀ + 40 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c₀]
    have h1 := mul_le_mul hFortyLe hOneLeLogS (by norm_num) (by positivity)
    have h2 : (40 : ℝ) ≤ Real.log Y := by linarith
    have h3 := mul_le_mul hNineLeN2 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hsq : (360 : ℝ) ≤ Real.sqrt S := by linarith
  have hSqrtSMulSelf : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have hSqrtSLeS : Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt S by linarith) (Real.sqrt_nonneg S)
    linarith
  have hThreeSixtySqrtSLeS : 360 * Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    linarith
  have hLogYLeZ : Real.log Y ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (Real.log_nonneg hOneLeY)
    linarith
  have hTwoLeY : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (le_trans (by linarith) (le_self_pow₀ hS1 (show c₀ + 40 ≠ 0 by omega))) hPowLeY2
    exact_mod_cast this
  set sizeCeiling : ℕ := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊ with hSizeCeilingEq
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmax : (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := le_max_right _ _
  have hpow2 : 2 ≤ (2 * Y) ^ (n + 6) := by
    calc 2 ≤ 2 * Y := by omega
      _ ≤ (2 * Y) ^ (n + 6) := Nat.le_self_pow (by omega) _
  have hTwoLeSizeCeiling : 2 ≤ sizeCeiling := by
    calc 2 ≤ max q ((2 * Y) ^ (n + 6)) := hpow2.trans hmax
      _ ≤ sizeCeiling := Nat.le_mul_of_pos_right _ hceil
  have : NeZero (Y * sizeCeiling) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hDoubleYPowLeYSize : (2 * Y) ^ (n + 6) ≤ Y * sizeCeiling := by
    calc (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := hmax
      _ ≤ sizeCeiling := Nat.le_mul_of_pos_right _ hceil
      _ ≤ Y * sizeCeiling := Nat.le_mul_of_pos_left _ (by omega)
  have hDoubleYPowLeYSizeReal : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * sizeCeiling : ℕ) : ℝ) := by exact_mod_cast hDoubleYPowLeYSize
  have hLogYSizeLeSevenZ : Real.log ((Y * sizeCeiling : ℕ) : ℝ) ≤ 7 * z :=
    GainIterationEstimates.log_auxiliary_size_le_seven_mul hS1 (by omega) (by exact_mod_cast hOneLeQ) (by omega) hnz hNLogYLeZ hqz hTwentyLogSLeZ
  have hLogProductLeHalf : Real.log ((Y * sizeCeiling : ℕ) : ℝ) ≤ S / 2 := by linarith
  have hOneLeYSize : (1 : ℝ) ≤ ((Y * sizeCeiling : ℕ) : ℝ) := by
    have : 1 ≤ Y * sizeCeiling := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  have hQMulSPowLeYSize : (q : ℝ) * S ^ 20 ≤ ((Y * sizeCeiling : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h2 : S ^ 20 ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ Y := hOneLeY
    rw [hSizeCeilingEq]
    push_cast
    have h4 : (0 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (q : ℝ) * S ^ 20 ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) h4
      _ ≤ (Y : ℝ) * (((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = _ := by push_cast; ring
  have hSizeProp : SizeParams ω S n (fun _ : Unit => Y * sizeCeiling) := by
    intro _
    refine ⟨by linarith, fun P hP => ?_⟩
    calc 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := hfq P hP
      _ ≤ q * S ^ 20 := le_mul_of_one_le_right hqRealPos.le hOneLeSPowTwenty
      _ ≤ _ := hQMulSPowLeYSize
  have hinv : (S ^ (c₀ + 40))⁻¹ ≤ (S ^ c₀)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
  have hThinInv : ω.InDyadicRange Y (S ^ c₀)⁻¹ := fun P hP =>
    ⟨(hThin P hP).1, (hThin P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  have hPowMono : S ^ c₀ ≤ S ^ (c₀ + 40) := pow_le_pow_right₀ hS1 (by omega)
  have hBLeNReal : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hBS : (B : ℝ) ≤ S := by linarith
  have hKMulLamDivKPowLeY : ((k : ℝ) * (lam / k)) ^ c₀ ≤ Y := by
    rw [hKMulLamDivKEqLam]; exact (pow_le_pow_right₀ hOneLeLam (by omega)).trans hYBound3
  obtain ⟨cert, hR⟩ := hc₀ w ω S G hreg (lam / k) k Y B B n sizeCeiling (hPowMono.trans ht) (hPowMono.trans hPowLeY3) hKMulLamDivKPowLeY hThinInv
    hTwoLe hBS (by omega) hDoubleYPowLeYSizeReal hLogProductLeHalf
  have hLamDivKPos : (0 : ℝ) < lam / k := lt_of_lt_of_le (by positivity) ht
  have hWeightMeasurable : Measurable (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) := GainIterationEstimates.measurable_clipped_gain _ _
  have hWeightLeOne : ∀ μ, signedRampDifference (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 1 := fun μ =>
    GainIterationEstimates.clipped_gain_le_one (by rw [hKMulLamDivKEqLam]; exact hLamPos) μ
  have he1 : 1 / (2 * (B : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ B := by exact_mod_cast hTwoLe
    linarith
  have hB1 : 1 ≤ B := by omega
  have hNLogPLeS : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => (hNLogPLeZ P hP).trans (hzLeS.trans hSqrtSLeS)
  have hswap := pair_bound_of_size_and_prime_bounds w (G := G) hreg hR hNLogPLeS
  have hRegularityConsequence := modulus_bound_of_size_and_prime_bounds w (G := G) hreg hR hNLogPLeS
  have hNRealLeSqrtS : (N : ℝ) ≤ Real.sqrt S := hNLe
  have hOneLeNReal : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hFourNAddTwoLeS : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have hz : ∀ r < N, ∀ i, B ≤ i → ∀ μ, thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ = 0 := by
    intro r _ i hi μ
    show (ThresholdIteration.thresholdIterate _ _ r i).toNNReal = 0
    rw [ThresholdIteration.iterate_eq_zero_of_cutoff_le (hWeightLeOne μ) hB1 r hi]
    simp
  have hIterateLeSSubOne : ∀ r < N, ∀ i μ,
      (thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) ≤ S - 1 := by
    intro r hr i μ
    have h1 := GainIterationEstimates.iterate_le_quarter_steps hWeightLeOne he0 r i μ
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    linarith
  have hlip : ∀ r < N, ∀ i μ μ', 0 < μ → 0 < μ' →
      |(thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) -
        thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ'| ≤
        S * |Real.log μ - Real.log μ'| := by
    intro r hr i μ μ' hμ hμ'
    have h1 := GainIterationEstimates.iterate_log_lipschitz (lam := (k : ℝ) * (lam / k)) hLamDivKPos (by rw [hKMulLamDivKEqLam]; exact hLamDivKLeLam) he0 r i hμ hμ'
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h3 : (r : ℝ) / 2 ≤ S := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have hRowProp : ∀ r < N, ShiftChainCondition ω S n
      (fun _ => ![thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) (integerDigitPair Y sizeCeiling) := by
    intro r hr
    refine ⟨?_, ?_, fun P hP => ⟨?_, ?_, hNLogPLeS P hP, ?_⟩⟩
    · intro α
      fin_cases α
      · exact GainIterationEstimates.local_digit_zero_one Y sizeCeiling
      · exact GainIterationEstimates.local_digit_two_one sizeCeiling
    · simp; linarith
    · intro α
      fin_cases α <;> exact GainIterationEstimates.iterate_admissible_of_measurable hWeightMeasurable hWeightLeOne hB1 r (by omega)
    · intro α m μ
      fin_cases α <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hIterateLeSSubOne r hr m μ])
    · obtain ⟨E, hE, -⟩ := (hR.2.2 P hP).2
      exact ⟨E, hE⟩
  obtain ⟨hc, hcEq⟩ : ∃ x : ℝ, x = S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log ((Y * sizeCeiling : ℕ) : ℝ) + 2) *
      (1 + Real.log (Real.sqrt (2 * Real.log ((Y * sizeCeiling : ℕ) : ℝ) + 2) * G ^ 2)) + 4) ^ 2 *
        Real.log (2 * (2 * (Y : ℝ))) := ⟨_, rfl⟩
  have hLogYSizeNonneg : 0 ≤ Real.log ((Y * sizeCeiling : ℕ) : ℝ) := Real.log_nonneg hOneLeYSize
  have hσ1 : 1 ≤ Real.sqrt (2 * Real.log ((Y * sizeCeiling : ℕ) : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hSqrtLeS2 : Real.sqrt (2 * Real.log ((Y * sizeCeiling : ℕ) : ℝ) + 2) ≤ S := by
    rw [Real.sqrt_le_iff]
    have := mul_le_mul_of_nonneg_right hHundredLeS hS0.le
    exact ⟨hS0.le, by rw [sq]; linarith⟩
  have hhcNonneg : 0 ≤ hc := by
    rw [hcEq]
    have : 0 ≤ Real.log (2 * (2 * (Y : ℝ))) := Real.log_nonneg (by linarith)
    positivity
  have hOneLeG : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) hreg.2.1
  have hSPowFortyLeLam : S ^ 40 ≤ lam := (pow_le_pow_right₀ hS1 (by omega)).trans hPowLeLam
  have hAux := GainIterationEstimates.height_bound_or_degenerate (L := S) hOneLeNReal hHundredLeS hOneLeG (by linarith) (by linarith [Real.log_le_sub_one_of_pos hS0])
    hreg.2.2.1 (by linarith) hOneLeY hHeightBound hzLeS hOneLeYSize hLogYSizeLeSevenZ hSPowFortyLeLam
  have hHL := GainIterationEstimates.height_bound_or_degenerate (L := L) hOneLeNReal hHundredLeS hOneLeG hL2 hLogLeS hGProperty hLocFamily hOneLeY hHeightBound hzLeS hOneLeYSize hLogYSizeLeSevenZ hSPowFortyLeLam
  rw [← hcEq] at hAux hHL
  have hTotalLeG : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ G := by
    refine hAux.trans (le_trans ?_ hGScale)
    have hNZLeS : (N : ℝ) * z ≤ S := by
      have := mul_le_mul hNRealLeSqrtS hzLeS (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hLamSqLower : 4 * 10 ^ 8 * S ^ 4 ≤ lam ^ 2 := by
      have h1 : S ^ 80 ≤ lam ^ 2 := by
        calc S ^ 80 = (S ^ 40) ^ 2 := by ring
          _ ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) hSPowFortyLeLam 2
      have h2 : 4 * 10 ^ 8 * S ^ 4 ≤ S ^ 80 := by
        have h3 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
          calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
            _ ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hHundredLeS 5
        have h4 : S ^ 5 * S ^ 4 ≤ S ^ 80 := by
          rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by norm_num)
        have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hS0 4).le
        have hS4Pos := pow_pos hS0 4
        linarith
      linarith
    calc 4 * 10 ^ 8 * (N : ℝ) * lam * z * S ^ 3 = 4 * 10 ^ 8 * ((N : ℝ) * z) * lam * S ^ 3 := by ring
      _ ≤ 4 * 10 ^ 8 * S * lam * S ^ 3 := by gcongr
      _ = (4 * 10 ^ 8 * S ^ 4) * lam := by ring
      _ ≤ lam ^ 2 * lam := by gcongr
      _ = lam ^ 3 := by ring
  have hNMulSumLeG : (N : ℝ) * (hc + S ^ 30) ≤ G := by linarith [pow_pos hS0 30]
  have hKMulLamDivKLeG : (k : ℝ) * (lam / k) ≤ G := by
    rw [hKMulLamDivKEqLam]; linarith [le_self_pow₀ hOneLeLam (show 3 ≠ 0 by norm_num)]
  have hLogTwoYLeS : Real.log (((2 * Y : ℕ) : ℝ)) ≤ S := by
    push_cast
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hSPowFourLeLamDivK : S ^ 4 ≤ lam / k := (pow_le_pow_right₀ hS1 (by omega)).trans ht
  have hIterationStep : ∀ r < N, ∀ B' e', 0 ≤ B' → B' ≤ G → e' ≤ 4 * r / S →
      w.HasWeightedApprox ω S n (fun _ => ![thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) (integerDigitPair Y sizeCeiling) B' e' →
      w.HasWeightedApprox ω S n (fun _ => ![upperThreshold2 (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ)))
          (thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r),
        lowerThreshold2 (1 / (2 * (B : ℝ))) (thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r)])
        (integerDigitPair Y sizeCeiling) (B' + hc) (e' + 2 / S) := by
    intro r hr B' e' hB0 hBPrimeLeG hePrimeLeFourRDivS hH
    have hePrimeLeThreeHalves : e' ≤ 3 / 2 := by
      have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
      have : 4 * (r : ℝ) / S ≤ 3 / 2 := by rw [div_le_iff₀ hS0]; linarith
      linarith
    have hst := w.pair_bound_of_gain_step hreg cert le_rfl hSPowFourLeLamDivK (by rw [hKMulLamDivKEqLam]; exact hLamDivKLeLam) hKMulLamDivKLeG hσ1 hSqrtLeS2 hLogTwoYLeS hWeightMeasurable hWeightLeOne he0
      he1 (by omega) (GainIterationEstimates.iterate_admissible_of_measurable hWeightMeasurable hWeightLeOne hB1 r le_rfl) (hIterateLeSSubOne r hr)
      (fun i μ => GainIterationEstimates.iterate_le_succ_add_positive_gain _ he0 r i μ) (hlip r hr) (hRowProp r hr) hB0 hBPrimeLeG hePrimeLeThreeHalves hH
    refine hst.mono (le_of_eq ?_) le_rfl
    rw [hcEq, hKMulLamDivKEqLam]
    push_cast
    ring
  have hIterationResult := w.has_of_iterated_gain hreg hWeightMeasurable hWeightLeOne he0 he1 (by omega) hz hFourNAddTwoLeS hhcNonneg hNMulSumLeG hswap hRegularityConsequence hIterationStep
  have hFamilyCondition : HasUniformProfileBounds ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      thresholdProfile (signedRampDifference (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) N) := by
    refine ⟨fun P _ => ⟨fun _ => GainIterationEstimates.iterate_admissible_of_measurable hWeightMeasurable hWeightLeOne hB1 N (by omega), fun _ m μ => ?_⟩, by simp; linarith, hNLogPLeS⟩
    have h1 := GainIterationEstimates.iterate_le_quarter_steps hWeightLeOne he0 N m μ
    linarith
  have hBoxBound := Setup2.Has2.of_smaller_moduli hreg hFamilyCondition (by simp; linarith) hSizeProp hMemAll (fun _ => hQMulSPowLeYSize)
    (by linarith) (by rw [div_le_one hS0]; linarith) hIterationResult
  rw [GainIterationEstimates.scaled_gain_iterate_eq hkPos hLamPos he0 N]
  intro X hX
  refine (hBoxBound X hX).mono ?_ ?_
  · have hLc : 4 * 10 ^ 8 ≤ L ^ (c₀ + 37) := by
      calc (4 * 10 ^ 8 : ℝ) ≤ 2 ^ 37 := by norm_num
        _ ≤ 2 ^ (c₀ + 37) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ L ^ (c₀ + 37) := pow_le_pow_left₀ (by norm_num) hL2 _
    have hPowSplit : L ^ (c₀ + 40) = L ^ 3 * L ^ (c₀ + 37) := by rw [← pow_add]; ring_nf
    have hpos : 0 ≤ (N : ℝ) * lam * z * L ^ 3 := by positivity
    calc (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := hHL
      _ = (N * lam * z * L ^ 3) * (4 * 10 ^ 8) := by ring
      _ ≤ (N * lam * z * L ^ 3) * L ^ (c₀ + 37) := mul_le_mul_of_nonneg_left hLc hpos
      _ = N * lam * z * L ^ (c₀ + 40) := by rw [hPowSplit]; ring
  · rw [← add_div, div_le_div_iff_of_pos_right hS0]
    linarith

end ZeroEstimates
