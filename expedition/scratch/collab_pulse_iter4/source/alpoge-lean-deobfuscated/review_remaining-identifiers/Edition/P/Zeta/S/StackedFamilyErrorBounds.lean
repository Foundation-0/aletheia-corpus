/- Reading edition
Proves triangle inequalities for box-summed families, integer-lift disagreement bounds,
and quantitative error estimates to establish asymptotic monotonicity for stacked graded
families.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.ActionTransferLemmas
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.N.NestedModulusComparison
public import P.ZeroEstimates.C.CombinedApproximantStabilityAndGramBounds
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.C.ConeDistanceAndToleranceTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem errorTerm_le_three_div_T {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * (T ^ 4)⁻¹) :
    entropyScale x T ≤ 3 / T := by
  have hTPos4 : 0 < T := by linarith
  have hFourInvLe : 4 * (T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 4]
  have hb := bin_entropy_le_three_mul_sqrt_of_le_half h0 (hx.trans hFourInvLe)
  have hsx : √x ≤ 2 / T ^ 2 := by
    calc √x ≤ √(4 * (T ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = 2 / T ^ 2 := by
        rw [show 4 * (T ^ 4)⁻¹ = (2 / T ^ 2) ^ 2 by field_simp; ring]
        exact Real.sqrt_sq (by positivity)
  have hXLeT2 : x * T ≤ 3 / T ^ 2 := by
    calc x * T ≤ 4 * (T ^ 4)⁻¹ * T := mul_le_mul_of_nonneg_right hx hTPos4.le
      _ = 4 / T ^ 3 := by field_simp
      _ ≤ 3 / T ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hTPos4 2]
  unfold entropyScale
  calc √(Real.binEntropy x + x * T) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 6 / T ^ 2 + 3 / T ^ 2 := by field_simp; ring
        rw [this]
        have : 3 * √x ≤ 6 / T ^ 2 := by
          calc 3 * √x ≤ 3 * (2 / T ^ 2) := by gcongr
            _ = 6 / T ^ 2 := by ring
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

private theorem tailError_le_three_div_T {τ S T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 2 * (T ^ 3)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ T) : hKBound6 τ S ≤ 3 / T := by
  have hTPos4 : 0 < T := by linarith
  have hTauPowLe : τ ^ ((3 : ℝ) / 4) ≤ 2 / T ^ 2 := by
    have hp : (τ ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = τ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    have hTauLe8 : τ ^ (3 : ℕ) ≤ (2 / T ^ 2) ^ (4 : ℕ) := by
      calc τ ^ (3 : ℕ) ≤ (2 * (T ^ 3)⁻¹) ^ (3 : ℕ) := pow_le_pow_left₀ h0 hτ 3
        _ = 8 / T ^ 9 := by field_simp; ring
        _ ≤ 16 / T ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0:ℝ) < T ^ 8 := by positivity
          nlinarith
        _ = (2 / T ^ 2) ^ (4 : ℕ) := by field_simp; ring
    rw [← hp] at hTauLe8
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hTauLe8
  have hTauSLe : τ * S ≤ 2 / T ^ 2 := by
    calc τ * S ≤ 2 * (T ^ 3)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = 2 / T ^ 2 := by field_simp
  unfold hKBound6
  calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 9 / T ^ 2 := by ring
        rw [this]
        have : (0:ℝ) ≤ 1 / T ^ 2 := by positivity
        have hSumEq : 3 * (2 / T ^ 2) + 2 / T ^ 2 = 8 / T ^ 2 := by ring
        have hEightLeNine : 8 / T ^ 2 ≤ 9 / T ^ 2 := by gcongr; norm_num
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

theorem weight_test_cost_bound (hT : isAdmissible2 sc) {M : ℝ} (hSizeNonneg3 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) {τ S : ℝ}
    (hTauLower : 0 ≤ τ) (hτ : τ ≤ 2 * M * (sc.T ^ 4)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    M * (70 * sc.e + 40 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) +
      2 * (M * (50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) + M * sc.T ^ (-10 : ℝ) +
      100 * M * √sc.T * hKBound6 τ S ≤ lowDigitSum sc 1 * √M := by
  set T := sc.T with hTEq4
  have hHundredLeT : 100 ≤ T := sc.hundred_le_T
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have he0 := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / T := sc.power_bound
  have hScale16 := sc.tauPos
  have hTauLe5 : sc.τ ≤ (T ^ 4)⁻¹ / 2 := by
    have h1 : sc.e ≤ 1 / 100 := he1.trans (by rw [div_le_div_iff₀ hTPos4 (by norm_num)]; linarith)
    have h4 : sc.e ^ 4 ≤ 1 / 2 := by
      have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le h1 4
      linarith [show ((1:ℝ) / 100) ^ 4 ≤ 1 / 2 by norm_num]
    calc sc.τ ≤ (sc.e / T) ^ 4 := sc.tauBound2
      _ = sc.e ^ 4 * (T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ 1 / 2 * (T ^ 4)⁻¹ := by gcongr
      _ = (T ^ 4)⁻¹ / 2 := by ring
  have hTLeTPowTen : (T ^ 10)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by norm_num))
  have hErrorBound : entropyScale (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 3 / T :=
    errorTerm_le_three_div_T hHundredLeT (by positivity) (by linarith)
  have hErrorBoundFour : entropyScale (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 3 / T :=
    errorTerm_le_three_div_T hHundredLeT (by positivity) (by linarith)
  have hRpowLe : T ^ (-10 : ℝ) ≤ 1 / T := by
    calc T ^ (-10 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have hMLeT : M ≤ T := hM.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = T := Real.rpow_one T)
  have hTauLe8 : τ ≤ 2 * (T ^ 3)⁻¹ := by
    calc τ ≤ 2 * M * (T ^ 4)⁻¹ := hτ
      _ ≤ 2 * T * (T ^ 4)⁻¹ := by gcongr
      _ = 2 * (T ^ 3)⁻¹ := by field_simp
  have hK : hKBound6 τ S ≤ 3 / T := tailError_le_three_div_T hHundredLeT hTauLower hTauLe8 hS0 hS
  set r := √T with hrDef2
  have hr0 : 0 < r := Real.sqrt_pos.2 hTPos4
  have hRSq : r * r = T := Real.mul_self_sqrt hTPos4.le
  have hr1 : 1 ≤ r := by
    rw [hrDef2, show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hOneLeT5
  have hsum : M * (70 * sc.e + 40 * entropyScale (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) +
      2 * (M * (50 * sc.e + 4 * entropyScale (2 * (T ^ 4)⁻¹ + sc.τ) T)) + M * T ^ (-10 : ℝ) +
      100 * M * r * hKBound6 τ S ≤ 615 * M / r := by
    have a1 : M * (70 * sc.e + 40 * entropyScale (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) ≤ M * (190 / T) := by
      apply mul_le_mul_of_nonneg_left _ hSizeNonneg3
      have : 70 * sc.e ≤ 70 / T := by
        calc 70 * sc.e ≤ 70 * (1 / T) := by gcongr
          _ = 70 / T := by ring
      have : 40 * entropyScale (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 120 / T := by
        calc 40 * entropyScale (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 40 * (3 / T) := by gcongr
          _ = 120 / T := by ring
      have : (190 : ℝ) / T = 70 / T + 120 / T := by ring
      linarith
    have a2 : 2 * (M * (50 * sc.e + 4 * entropyScale (2 * (T ^ 4)⁻¹ + sc.τ) T)) ≤ M * (124 / T) := by
      have : 50 * sc.e + 4 * entropyScale (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 62 / T := by
        have hFiftyE : 50 * sc.e ≤ 50 * (1 / T) := by gcongr
        have hFourError : 4 * entropyScale (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 4 * (3 / T) := by gcongr
        have : (62 : ℝ) / T = 50 * (1 / T) + 4 * (3 / T) := by ring
        linarith
      have := mul_le_mul_of_nonneg_left this hSizeNonneg3
      have e : M * (124 / T) = 2 * (M * (62 / T)) := by ring
      linarith
    have a3 : M * T ^ (-10 : ℝ) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hRpowLe hSizeNonneg3
    have hHundredM : 100 * M * r * hKBound6 τ S ≤ 100 * M * r * (3 / T) := by
      apply mul_le_mul_of_nonneg_left hK; positivity
    have hT' : T = r * r := hRSq.symm
    have c1 : M * (190 / T) + M * (124 / T) + M * (1 / T) = 315 * M / r * (1 / r) := by
      rw [hT']; field_simp; ring
    have c2 : 100 * M * r * (3 / T) = 300 * M / r := by rw [hT']; field_simp; ring
    have hDivLe : 315 * M / r * (1 / r) ≤ 315 * M / r := by
      have : 0 ≤ 315 * M / r := by positivity
      have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
      nlinarith
    have hSplit : (615 : ℝ) * M / r = 315 * M / r + 300 * M / r := by ring
    linarith
  refine hsum.trans ?_
  have hm0 : 0 ≤ √M := Real.sqrt_nonneg M
  have hm : √M ≤ T ^ (1 / 2000 : ℝ) := by
    calc √M ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos4.le]; norm_num
  have hTPowLower3 : (615 : ℝ) ≤ T ^ (997 / 6000 : ℝ) := by
    have hPowLeT : (615 : ℝ) ^ 7 ≤ T := by
      have hPowLeTen : (615 : ℝ) ^ 7 ≤ 10 ^ 20 := by norm_num
      have hTenPowLe : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact hPowLeTen.trans (hTenPowLe.trans hT.1)
    calc (615 : ℝ) = ((615 : ℝ) ^ 7) ^ ((7 : ℕ)⁻¹ : ℝ) := by
          rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
      _ ≤ T ^ ((7 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) hPowLeT (by positivity)
      _ ≤ T ^ (997 / 6000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hSqrtMLe : 615 * √M ≤ T ^ (-(1 / 3) : ℝ) * r := by
    have hr' : r = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have hRpowSplit : T ^ (-(1 / 3) : ℝ) * r = T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by
      rw [hr', ← Real.rpow_add hTPos4, ← Real.rpow_add hTPos4]; norm_num
    rw [hRpowSplit]
    calc 615 * √M ≤ 615 * T ^ (1 / 2000 : ℝ) := by gcongr
      _ = T ^ (1 / 2000 : ℝ) * 615 := by ring
      _ ≤ T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by gcongr
  have hLowDigitOne : lowDigitSum sc 1 = T ^ (-(1 / 3) : ℝ) := by
    unfold lowDigitSum; rw [pow_one]
  rw [hLowDigitOne]
  have hMSqrt : M = √M * √M := (Real.mul_self_sqrt hSizeNonneg3).symm
  calc 615 * M / r = (615 * √M) * √M / r := by rw [mul_assoc 615 (√M) (√M), ← hMSqrt]
    _ ≤ (T ^ (-(1 / 3) : ℝ) * r) * √M / r := by gcongr
    _ = T ^ (-(1 / 3) : ℝ) * √M := by field_simp




private theorem dist_foldr_box_le_sum3 {A : ArithmeticModel} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finsetBoxSum_le_sum4 {A : ArithmeticModel} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_box_le_sum3 _ _ _

private theorem prob_integerLift_ne_le3 {m : ℕ} (X X' : SampleDomain → ZMod m) :
    prob (fun ω => lift2 X ω ≠ lift2 X' ω) ≤ prob (fun ω => X ω ≠ X' ω) :=
  AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun ω h heq => h (by unfold lift2; rw [heq])

private theorem scaled_error_le_sqrt_tail (hT : isAdmissible2 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) (hS : 0 ≤ S) :
    20 * sc.e + 20 * entropyScale (2 * τ + 2 * sc.τ) sc.T ≤ sc.T ^ (-10 : ℝ) + 100 * √sc.T * hKBound6 τ S := by
  have hThousandLeT : (1000 : ℝ) ≤ sc.T := le_trans (by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hTLeTPowTen : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  set u : ℝ := (sc.T ^ 10)⁻¹ with huDef
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    rw [huDef, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hu : sc.T ^ (-10 : ℝ) = u := by
    rw [Real.rpow_neg hTPos4.le]; norm_cast
  have he : sc.e ≤ u ^ 2 := by
    have h := hT.2.2
    rw [Real.rpow_neg hTPos4.le] at h
    have : sc.T ^ (20 : ℝ) = (sc.T ^ 10) ^ 2 := by
      rw [← pow_mul]; norm_cast
    rw [this, ← inv_pow] at h
    exact h
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hs0 : 0 < sc.τ := sc.tauPos
  have hTauLeEFour : sc.τ ≤ sc.e ^ 4 := by
    refine sc.tauBound2.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    exact div_le_self he0.le (by linarith)
  have hSqrtIdentity : sc.τ * sc.T ≤ sc.e ^ 4 := by
    have h1 := sc.tauBound2
    have h2 : (sc.e / sc.T) ^ 4 * sc.T ≤ sc.e ^ 4 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : sc.T ≤ sc.T ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [pow_pos he0 4]
    nlinarith
  have hSumNonneg : 0 ≤ 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by positivity
  rw [hu]
  by_cases hTauLe5 : τ ≤ sc.τ
  · have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hx : 2 * τ + 2 * sc.τ ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith
    have hUPowLe : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx12 : 2 * τ + 2 * sc.τ ≤ 1 / 2 := by nlinarith [pow_pos hu0 2]
    have hb := ZeroEstimates.bin_entropy_le_three_mul_sqrt_of_le_half             hx0 hx12
    have hsq : √(2 * τ + 2 * sc.τ) ≤ 2 * u ^ 4 := by
      rw [show 2 * u ^ 4 = √((2 * u ^ 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hXLeT2 : (2 * τ + 2 * sc.τ) * sc.T ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith [mul_le_mul_of_nonneg_right hTauLe5 hTPos4.le]
    have hf : entropyScale (2 * τ + 2 * sc.τ) sc.T ≤ u / 40 := by
      unfold entropyScale
      rw [show u / 40 = √((u / 40) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have h4 : u ^ 8 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      have h42 : u ^ 4 ≤ u ^ 2 / 16000 := by
        have : u ^ 2 ≤ 1 / 16000 := by nlinarith
        nlinarith [pow_pos hu0 2]
      nlinarith
    have hk : 0 ≤ 100 * √sc.T * hKBound6 τ S := by unfold hKBound6; positivity
    nlinarith [mul_le_mul_of_nonneg_right hu1 hu0.le]
  · replace hTauLe5 := not_le.1 hTauLe5
    have hTauPos : 0 < τ := lt_trans hs0 hTauLe5
    have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hSumLeFourTau : 2 * τ + 2 * sc.τ ≤ 4 * τ := by linarith
    have hx1 : 2 * τ + 2 * sc.τ ≤ 1 := by linarith
    have hb := ZeroEstimates.binEntropy_le_three_mul_rpow hx0 hx1
    have hr1 : (2 * τ + 2 * sc.τ) ^ ((3 : ℝ) / 4) ≤ 4 * τ ^ ((3 : ℝ) / 4) := by
      refine (Real.rpow_le_rpow hx0 hSumLeFourTau (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) h0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      simpa using this
    have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_ge hTauPos (by linarith : τ ≤ 1) (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
      simpa using this
    have hf : entropyScale (2 * τ + 2 * sc.τ) sc.T ≤ 5 * √sc.T * hKBound6 τ S := by
      unfold entropyScale hKBound6
      have heq : √(25 * sc.T * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) =
          5 * √sc.T * √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← heq]
      refine Real.sqrt_le_sqrt ?_
      have hrp : 0 ≤ τ ^ ((3 : ℝ) / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr hTPos4.le, mul_nonneg h0 hS, mul_nonneg hTPos4.le (mul_nonneg h0 hS)]
    have hTwentyELe : 20 * sc.e ≤ u := by nlinarith
    linarith

theorem stack_asympMonotone_bound (hT : isAdmissible2 sc) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLogQBound4 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (a α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) :
    AsympMonotone (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) S (100 * Fintype.card σ * √sc.T)
      (Fintype.card σ * sc.T ^ (-10 : ℝ)) := by
  intro X X' hX hX' τ hTauLower hτ1 hpr
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hSizeNonneg3 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hSqrtIdentity : 1 ≤ √sc.T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hOneLeT5
  have hSqrtNonneg : 0 ≤ hKBound6 τ S := Real.sqrt_nonneg _
  have hRpowNonneg : 0 ≤ sc.T ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hDistLe : dist ((StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData).Y X)
      ((StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData).Y X') ≤
      ∑ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) :=
    dist_finsetBoxSum_le_sum4 _ _ _
  by_cases hτ : τ ≤ 1 / 4
  · obtain ⟨hXNondeg, -⟩ := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
    obtain ⟨hXPrimeNondeg, -⟩ := (nondegenerate_family_iff (E := fun α ω => X' ω α)).1 hX'
    have hDistEach : ∀ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) ≤
        20 * sc.e + 20 * entropyScale (2 * τ + 2 * sc.τ) sc.T := fun α =>
      Setup2.VanishingWeights.dist_le_of_disagreement w (J₀ α) (J₀ α) (hXNondeg α) (hXPrimeNondeg α) hτ
        ((prob_integerLift_ne_le3 _ _).trans ((AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono fun ω h heq => h (congrFun heq α)).trans hpr))
    calc _ ≤ _ := hDistLe
      _ ≤ ∑ _α : σ, (20 * sc.e + 20 * entropyScale (2 * τ + 2 * sc.τ) sc.T) := Finset.sum_le_sum fun α _ => hDistEach α
      _ = Fintype.card σ * (20 * sc.e + 20 * entropyScale (2 * τ + 2 * sc.τ) sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) + 100 * √sc.T * hKBound6 τ S) :=
        mul_le_mul_of_nonneg_left (scaled_error_le_sqrt_tail hT hTauLower hτ hS0) hSizeNonneg3
      _ = _ := by ring
  · replace hτ := not_le.1 hτ
    by_cases hM : Fintype.card σ = 0
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hM
      refine hDistLe.trans ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
      have hKey := asympMonotone_stack hT hσ hLogQBound4 J₀ hS X X' hX hX' τ hTauLower hτ1 hpr
      have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < τ) hτ1
          (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
        simpa using this
      have hk : 1 / 2 ≤ hKBound6 τ S := by
        unfold hKBound6
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hTauLower hS0])
      have he1 : lowDigitSum sc 1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT5 (by norm_num)
      have he0 : 0 ≤ lowDigitSum sc 1 := Real.rpow_nonneg (by linarith) _
      have hSqrtCardLe : √(Fintype.card σ : ℝ) ≤ Fintype.card σ := by
        rw [Real.sqrt_le_left hSizeNonneg3]; nlinarith
      have hSqrtCardNonneg : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
      refine hKey.trans ?_
      have h1 : lowDigitSum sc 1 * √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (mul_le_of_le_one_left hSqrtCardNonneg he1).trans hSqrtCardLe
      nlinarith [mul_le_mul_of_nonneg_left hSqrtIdentity (mul_nonneg hSizeNonneg3 hSqrtNonneg), mul_nonneg hSizeNonneg3 hRpowNonneg]


end ZetaTheory.GradedFamilyApprox
