/- Reading edition
Establishes elementary numeric bounds on harmonic layer weights, threshold scales and ramp
profiles, then sums them over B to bound the weighted threshold profile by explicit
multiples of ℓ²·m·wd and ℓ·m.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.ZeroEstimates.C.ClampedRampPartition
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.W.WeightedThresholdSumProperties
public import P.ZeroEstimates.W.WeightedIterateProfileBounds
public import P.ZeroEstimates.Q.QuadraticBarrierIterateContraction
public import P.AuxiliaryBounds.T.ThresholdIterationProfiles
public import P.ZeroEstimates.Q.QuadraticBarrierForThresholdIteration
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace WeightedThresholdLeaves
open ZeroEstimates.RectangleRepresentation

theorem layer_weight_nonneg_and_le {B : ℕ} (hB : 2 ≤ B) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B ∧
    Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B ≤ 10 / (B : ℝ) ^ 2 := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hinv : 0 ≤ 1 / (B : ℝ) := by positivity
  have hLogNonneg37 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith)
  have hLogOneAddInvBLeInvB : Real.log (1 + 1 / (B : ℝ)) ≤ 1 / B := by
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / (B : ℝ)) (by linarith)
    linarith
  unfold bandStep bandGain
  have hL : 0 ≤ 8 * (1 / (2 * (B : ℝ) + 2)) := by positivity
  have hG : 0 ≤ ((B : ℝ) + 5) / ((B : ℝ) + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  calc Real.log (1 + 1 / (B : ℝ)) * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1))
      ≤ 1 / B * (8 * (1 / (2 * (B : ℝ) + 2))) * (((B : ℝ) + 5) / ((B : ℝ) + 1)) := by gcongr
    _ = 4 * ((B : ℝ) + 5) / ((B : ℝ) * ((B : ℝ) + 1) ^ 2) := by field_simp; ring
    _ ≤ 10 / (B : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (B : ℝ)]

theorem layer_count_le {B : ℕ} {ℓ : ℝ} (hB : 2 ≤ B) (hℓ : 200 ≤ ℓ) (hLogBound28 : Real.log B ≤ ℓ) :
    (sampleCount B : ℝ) ≤ 91 * (B : ℝ) ^ 2 * ℓ := by
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have h4 : (1 : ℝ) ≤ ((B : ℝ) + 4) ^ 4 := one_le_pow₀ (by linarith)
  have hOneLeScaledBFourth : (1 : ℝ) ≤ 24 * ((B : ℝ) + 4) ^ 4 := by linarith
  have hLogNonneg37 : 0 ≤ Real.log (24 * ((B : ℝ) + 4) ^ 4) := Real.log_nonneg hOneLeScaledBFourth
  have hx0 : 0 ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) := by positivity
  have hc := Nat.ceil_lt_add_one hx0
  have hlg : Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 31 + 4 * ℓ := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1 : Real.log 24 ≤ 23 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num); linarith
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have h2 : Real.log ((B : ℝ) + 4) ≤ Real.log 3 + Real.log B := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    push_cast
    linarith
  have hsq : ((B : ℝ) + 4) ^ 2 ≤ 9 * (B : ℝ) ^ 2 := by nlinarith
  have hR : (sampleCount B : ℝ) ≤ 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) + 1 := by
    unfold sampleCount; linarith
  have hA : 2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4) ≤ 2 * (9 * (B : ℝ) ^ 2) * (31 + 4 * ℓ) := by
    gcongr
  have hBLower2 : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hℓ (show (0 : ℝ) ≤ (B : ℝ) ^ 2 by positivity)]

theorem threshold_scale_bounds {m B : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hB : 2 ≤ B) (hBUpper3 : B ≤ blockParam m)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hVarPos : 0 < wd) :
    wd ≤ thresholdScale m wd r B ∧ thresholdScale m wd r B ≤ 3 * m * wd / B := by
  have hFourLeM : 4 ≤ m := by exact_mod_cast (show (4 : ℝ) ≤ m by linarith)
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hFourMulBAddOneLeIndex : 4 * (B + 1) ≤ rectangleScale (blockParam m) := by
    unfold rectangleScale; unfold blockParam at hBUpper3 ⊢; omega
  have hIndexLeM : rectangleScale (blockParam m) ≤ m := by
    unfold rectangleScale blockParam; omega
  have hFourMulBAddOneLeIndexReal : 4 * ((B : ℝ) + 1) ≤ (rectangleScale (blockParam m) : ℝ) := by exact_mod_cast hFourMulBAddOneLeIndex
  have hIndexLeMReal : (rectangleScale (blockParam m) : ℝ) ≤ m := by exact_mod_cast hIndexLeM
  have hg1 : 1 ≤ bandGain B := by
    unfold bandGain; rw [le_div_iff₀ (by positivity)]; linarith
  have hg2 : bandGain B ≤ 7 / 3 := by
    unfold bandGain; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hr1, hRUpper⟩ := hr
  have hIndexNonneg : (0 : ℝ) ≤ (rectangleScale (blockParam m) : ℝ) := by positivity
  unfold thresholdScale
  constructor
  · have hProductBound25 : 2 * (B : ℝ) ≤ bandGain B * (rectangleScale (blockParam m) : ℝ) * r := by
      calc 2 * (B : ℝ) ≤ 1 * (4 * ((B : ℝ) + 1)) * (1 / 2) := by linarith
        _ ≤ bandGain B * (rectangleScale (blockParam m) : ℝ) * r := by       gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hProductBound25 hVarPos.le]
  · have hProductBound25 : bandGain B * (rectangleScale (blockParam m) : ℝ) * r ≤ 6 * m := by
      calc bandGain B * (rectangleScale (blockParam m) : ℝ) * r ≤ 7 / 3 * (m : ℝ) * 2 := by
            gcongr
        _ ≤ 6 * m := by linarith [show (0 : ℝ) ≤ m by positivity]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hwB : 0 ≤ wd * (B : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hProductBound25 hwB]

theorem sum_inv_Icc_two_le_one_add_log (M : ℕ) : ∑ B ∈ Finset.Icc 2 M, (1 : ℝ) / B ≤ 1 + Real.log M := by
  have h := harmonic_le_one_add_log M
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  refine le_trans ?_ h
  simp_rw [one_div]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num))
    (fun _ _ _ => by positivity)

theorem weighted_layer_sums_le {m : ℕ} {wd r ℓ : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hVarPos : 0 < wd)
    (hℓ : 200 ≤ ℓ) (hLogBound28 : Real.log m ≤ ℓ) :
    (∑ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B *
        (sampleCount B : ℝ) * thresholdScale m wd r B ≤ 6000 * ℓ ^ 2 * m * wd) ∧
      (∑ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B *
        (sampleCount B : ℝ) ≤ 910 * ℓ * m) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hcg : blockParam m ≤ m := by unfold blockParam; omega
  have hLogBLeEll : ∀ B ∈ Finset.Icc 2 (blockParam m), Real.log B ≤ ℓ := by
    intro B hB
    have hBLower2 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hBUpper3 : (B : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hB).2.trans hcg
    have : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    exact (Real.log_le_log this hBUpper3).trans hLogBound28
  have hwn : ∀ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B *
      (sampleCount B : ℝ) ≤ 910 * ℓ := by
    intro B hB
    have hBLower2 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hBLower2
    obtain ⟨h0, h1⟩ := layer_weight_nonneg_and_le hBLower2
    have hN := layer_count_le hBLower2 hℓ (hLogBLeEll B hB)
    calc _ ≤ 10 / (B : ℝ) ^ 2 * (91 * (B : ℝ) ^ 2 * ℓ) := by gcongr
      _ = 910 * ℓ := by field_simp; ring
  constructor
  · have hLogWeightedProductBound : ∀ B ∈ Finset.Icc 2 (blockParam m), Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B *
        (sampleCount B : ℝ) * thresholdScale m wd r B ≤ 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by
      intro B hB
      have hBLower2 : 2 ≤ B := (Finset.mem_Icc.mp hB).1
      obtain ⟨hlo, hhi⟩ := threshold_scale_bounds hm hBLower2 (Finset.mem_Icc.mp hB).2 hr hVarPos
      have h0 := (layer_weight_nonneg_and_le hBLower2).1
      calc _ ≤ 910 * ℓ * (3 * m * wd / B) :=
            mul_le_mul (hwn B hB) hhi (le_trans hVarPos.le hlo) (by positivity)
        _ = 2730 * ℓ * m * wd * (1 / (B : ℝ)) := by ring
    calc _ ≤ ∑ B ∈ Finset.Icc 2 (blockParam m), 2730 * ℓ * m * wd * (1 / (B : ℝ)) := Finset.sum_le_sum hLogWeightedProductBound
      _ = 2730 * ℓ * m * wd * ∑ B ∈ Finset.Icc 2 (blockParam m), (1 / (B : ℝ)) := by rw [Finset.mul_sum]
      _ ≤ 2730 * ℓ * m * wd * (1 + ℓ) := by
          gcongr
          refine (sum_inv_Icc_two_le_one_add_log _).trans ?_
          have hc : Real.log (blockParam m) ≤ Real.log m := by
            rcases Nat.eq_zero_or_pos (blockParam m) with h | h
            · rw [h]; simp; exact Real.log_nonneg (by linarith)
            · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcg)
          linarith
      _ ≤ 6000 * ℓ ^ 2 * m * wd := by
          have : 0 ≤ ℓ * m * wd := by positivity
          nlinarith
  · calc _ ≤ ∑ B ∈ Finset.Icc 2 (blockParam m), 910 * ℓ := Finset.sum_le_sum hwn
      _ = (Finset.Icc 2 (blockParam m)).card * (910 * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (910 * ℓ) := by
          gcongr
          rw [Nat.card_Icc]
          exact_mod_cast (show blockParam m + 1 - 2 ≤ m by omega)
      _ = 910 * ℓ * m := by ring


theorem two_le_blockParam {m : ℕ} (hm : (10 : ℝ) ^ 6 ≤ m) : 2 ≤ blockParam m := by
  have hm' : 10 ^ 6 ≤ m := by exact_mod_cast hm
  unfold blockParam
  omega

theorem logCap_nonneg (B₁ : ℕ) : 0 ≤ profileHeightBound B₁ := by
  unfold profileHeightBound rectangleScale
  have : (1 : ℝ) ≤ ((4 * (B₁ + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * (B₁ + 1))
  have := Real.log_nonneg this
  linarith

theorem weightedThresholdSum_le_cap {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hVarPos : 0 < wd) (hr : 0 < r)
    (μ : ℝ) (i : ℕ) : weightedThresholdSum m k wd r μ i ≤ profileHeightBound (blockParam m) := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · rw [weightedThreshold_eq_zero_of_small hVarPos hr hk hμ i]
    exact logCap_nonneg _
  · replace hμ := not_le.mp hμ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ μ / (r * wd) := by
      have : 0 < r * wd / (2 * k) := by positivity
      exact div_nonneg (by linarith) (by positivity)
    exact (weightedThreshold_le_sum m k hVarPos hr μ i).trans (weightedIterateProfile_le_heightBound (two_le_blockParam hm) h0 i)

theorem rampDefectProfile_le_one {k : ℕ} {lam : ℝ} (hk : 1 ≤ k) (hl : 0 < lam) (μ : ℝ) : rampDefectProfile k lam μ ≤ 1 := by
  unfold rampDefectProfile
  rcases le_or_gt 0 μ with h | h
  · have h1 := min_le_left 1 (μ * k / lam)
    have : 0 ≤ 2 * μ / lam := by positivity
    linarith
  · have h1 := min_le_right 1 (μ * k / lam)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : μ * k / lam ≤ μ / lam := (div_le_div_iff_of_pos_right hl).2 (by nlinarith)
    have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem thresholdScale_pos2 {m B : ℕ} {wd r : ℝ} (hB : 1 ≤ B) (hVarPos : 0 < wd) (hr : 0 < r) : 0 < thresholdScale m wd r B := by
  unfold thresholdScale bandGain rectangleScale
  have : (0 : ℝ) < B := by exact_mod_cast hB
  positivity

theorem weightedThresholdSum_isDecreasing {m k : ℕ} {wd r : ℝ} (hm : (10 : ℝ) ^ 6 ≤ m) (hk : 1 ≤ k) (hVarPos : 0 < wd) (hr : 0 < r) :
    IsDecreasingProfile (2 * m) (fun i μ => (weightedThresholdSum m k wd r μ i).toNNReal) := by
  refine ⟨fun i => (weightedThreshold_measurable m k wd r i).real_toNNReal,
    ⟨(profileHeightBound (blockParam m)).toNNReal, fun i μ => Real.toNNReal_le_toNNReal (weightedThresholdSum_le_cap hm hk hVarPos hr μ i)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (weightedThreshold_antitone m k wd r μ (Nat.le_succ i)), fun i hi => ?_⟩
  funext μ
  show (weightedThresholdSum m k wd r μ i).toNNReal = 0
  suffices h : weightedThresholdSum m k wd r μ i = 0 by rw [h]; simp
  unfold weightedThresholdSum
  refine Finset.sum_eq_zero fun B hB => ?_
  rw [Finset.mem_Icc] at hB
  have hB' : B ≤ m / 4 - 1 := hB.2
  have hz := ThresholdIteration.iterate_eq_zero_of_cutoff_le (rampDefectProfile_le_one hk (thresholdScale_pos2 (m := m) (B := B) (by omega) hVarPos hr) μ)
    (B := B + 5) (by omega) (sampleCount B) (i := i) (by omega)
  push_cast at hz
  rw [hz, mul_zero]

theorem layer_weight_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B := by
  have h1 : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity])
  unfold bandStep bandGain
  positivity

theorem weightedThresholdSum_eq_smul_sum {m k : ℕ} {wd r : ℝ} (i : ℕ) (μ : ℝ) :
    ((∑ B ∈ Finset.Icc 2 (blockParam m), (Real.log (1 + 1 / (B : ℝ)) * (8 * bandStep B) * bandGain B).toNNReal •
      thresholdProfile (rampDefectProfile k (thresholdScale m wd r B)) (1 / (2 * ((B + 5 : ℕ) : ℝ))) (sampleCount B)) i μ : ℝ) =
      weightedThresholdSum m k wd r μ i := by
  simp only [Finset.sum_apply, NNReal.coe_sum, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, coe_iterate_apply]
  unfold weightedThresholdSum
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Real.coe_toNNReal _ (layer_weight_nonneg B)]
  push_cast
  ring


theorem has_of_le_bounds2 {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem leftLeaf_toNNReal (A α : ℕ) (x : ℝ) :
    (clippedAffineRamp A α x).toNNReal = min 1 (Real.toNNReal (A * x - α)) := by
  apply NNReal.coe_injective
  simp only [clippedAffineRamp, Real.coe_toNNReal', NNReal.coe_min, NNReal.coe_one]
  exact max_eq_left (le_min zero_le_one (le_max_right _ _))

theorem le_rpow_quarter_of_pow_four_le {x S : ℝ} (hx : 0 ≤ x) (hS : 0 ≤ S) (h : x ^ 4 ≤ S) :
    x ≤ S ^ ((1 : ℝ) / 4) := by
  have h4 : (S ^ ((1 : ℝ) / 4)) ^ 4 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have h0 : 0 ≤ S ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hS _
  exact (pow_le_pow_iff_left₀ (n := 4) hx h0 (by norm_num)).mp (by rw [h4]; exact h)

theorem height_le_of_two_pow_le {h m : ℕ} {ℓ : ℝ} (hm : (1 : ℝ) ≤ m) (hA : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6)
    (hLogBound28 : Real.log m ≤ ℓ) : (h : ℝ) ≤ 2 + 12 * ℓ := by
  have h1 : (h : ℝ) * Real.log 2 ≤ Real.log 2 + 6 * Real.log m := by
    have := Real.log_le_log (by positivity) hA
    rwa [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_two_lt_d9
  have h4 : 0 ≤ Real.log m := Real.log_nonneg hm
  nlinarith

end WeightedThresholdLeaves
end ZeroEstimates
