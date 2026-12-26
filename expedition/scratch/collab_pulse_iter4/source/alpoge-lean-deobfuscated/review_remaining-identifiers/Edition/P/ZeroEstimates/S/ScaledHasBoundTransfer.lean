/- Reading edition
Transfers a weighted bound to the clipped profile min(16g, 1) with adjusted constants, and
derives the unit-level bound hypothesis from the sieve bound hypothesis.
-/

module
public import P.ZeroEstimates.T.TentProfilesAndModulusChoice
public import P.ZeroEstimates.R.ResidueApproximationDefinitions
public import P.ZeroEstimates.P.PlainLimitProfileOperations
public import P.ZeroEstimates.P.PlainLimitApproximationBasics
public import P.ZeroEstimates.A.ApproximationStabilityUnderWeightChanges
public import P.ZeroEstimates.B.BalancedSplittingIntoResiduesAndQuotients

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem Setup2.Has2.has_min_scaled_of_has {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) (hS : 40000 ≤ S)
    {g : ℝ → ℝ≥0} (hgm : Measurable g) (hGLeQuarter : ∀ μ, (g μ : ℝ) ≤ 1 / 4)
    (hP : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S) {Q q : ℕ} [NeZero Q] [NeZero q]
    (hSizeThirteen2 : SizeParams ω S 13 (fun _ : Unit => Q)) (hPrimeParameterBound : SizeParams ω S 1 (fun _ : Unit => Q))
    (hq : SizeParams ω S 1 (fun _ : Unit => q)) (hPrimePowBound : ∀ P ∈ ω.S, 8 * ((P : ℕ) : ℝ) ^ 1 * S ^ 40 ≤ Q)
    (hqScaledLe : (q : ℝ) * S ^ 20 ≤ Q) {K : ℝ} (hK0 : 0 ≤ K) (hKG : 12800 * K + 4 * S ^ 30 ≤ G)
    (h : w.Has2 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile g) (fun _ => Q) (800 * K) (10 / S)) :
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => min (16 * g μ) 1) (fun _ => q) (12800 * K + 4 * S ^ 30)
      (181 / S) := by
  have hS1 : 1 ≤ S := by linarith
  have hSThirtyNonneg : 0 ≤ S ^ 30 := pow_nonneg (by linarith) 30
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / S := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hus : u ≤ 1 / 40000 := by rw [hu]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hOneDivSEqU : 1 / S = u := hu.symm
  have h2u : 2 / S = 2 * u := by rw [hu]; ring
  have hTenDivS : 10 / S = 10 * u := by rw [hu]; ring
  have hOneEightyOneDivS : 181 / S = 181 * u := by rw [hu]; ring
  have hst : ∀ m, 1 ≤ m → m ≤ 13 → ∀ (M : ℝ) (f : ℝ → ℝ≥0), Measurable f → 0 ≤ M →
      (∀ μ, (f μ : ℝ) ≤ M) → M ≤ S → HasUniformProfileBounds ω S m (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile f) :=
    fun m h1 h13 M f hf hM hfM hScaleBound => single_weight_standard hf hM hfM hScaleBound h1 hS1 (fun P hP' => by
      have h0 : (0 : ℝ) ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
      have hm : (m : ℝ) ≤ 13 := by exact_mod_cast h13
      nlinarith [hP P hP', mul_le_mul_of_nonneg_right hm h0])
  have hg1 : ∀ μ, (g μ : ℝ) ≤ 1 := fun μ => (hGLeQuarter μ).trans (by norm_num)
  have hGEstimate2 := hst 1 le_rfl (by norm_num) 1 g hgm zero_le_one hg1 (by linarith)
  have h1 : w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile g) (fun _ => Q) (800 * K) (10 / S + 1 / S) := by
    intro X hX
    exact (h X hX).model_integral_pos hreg (by norm_num)
      (shift_chain_of_integer_lifts hS1 (hst 13 (by norm_num) le_rfl 1 g hgm zero_le_one hg1 (by linarith)) hSizeThirteen2 hX) hGEstimate2
  have hSmulSixteenEq : (16 : ℝ≥0) • (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile g) =
      fun _ _ => singleLayerProfile (fun μ => 16 * g μ) := by
    funext P α m μ
    simp only [Pi.smul_apply, smul_eq_mul, singleLayerProfile]
    split_ifs <;> simp
  have hScaledMeasurable : Measurable fun μ => 16 * g μ := hgm.const_mul 16
  have hScaledLeFour : ∀ μ, ((16 * g μ : ℝ≥0) : ℝ) ≤ 4 := fun μ => by push_cast; linarith [hGLeQuarter μ]
  have hScaledGEstimate := hst 1 le_rfl (by norm_num) 4 (fun μ => 16 * g μ) hScaledMeasurable (by norm_num) hScaledLeFour (by linarith)
  have h2 := Setup2.Has2.smul hreg hGEstimate2 (c := 16) (by push_cast; linarith) (by rw [hSmulSixteenEq]; exact hScaledGEstimate) hPrimeParameterBound
    (by linarith) (by linarith) (by push_cast; linarith) h1
  rw [hSmulSixteenEq] at h2
  have h3 := Setup2.Has2.meet2 hreg hScaledGEstimate (by simp; linarith) hPrimeParameterBound (fun _ => hPrimePowBound) (θ := 1)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) h2
  have hIndexedFunctionEq : (fun (_ : Nat.Primes) (_ : Unit) (i : ℕ) (μ : ℝ) =>
      min (singleLayerProfile (fun μ => 16 * g μ) i μ) (1 : ℝ≥0)) = fun _ _ => singleLayerProfile fun μ => min (16 * g μ) 1 := by
    funext P α i μ
    simp only [singleLayerProfile]
    split_ifs <;> simp
  rw [hIndexedFunctionEq] at h3
  have hMinMeasurable : Measurable fun μ => min (16 * g μ) (1 : ℝ≥0) := hScaledMeasurable.min measurable_const
  have hMinLeOne : ∀ μ, ((min (16 * g μ) 1 : ℝ≥0) : ℝ) ≤ 1 := fun μ => by
    exact_mod_cast (min_le_right (16 * g μ) (1 : ℝ≥0))
  have h4 := Setup2.Has2.of_smaller_moduli hreg (hst 1 le_rfl (by norm_num) 1 _ hMinMeasurable zero_le_one hMinLeOne (by linarith))
    (by simp; linarith) hPrimeParameterBound hq (fun _ => hqScaledLe) (by push_cast; linarith) (by push_cast; linarith) h3
  intro X hX
  exact (h4 X hX).mono (by push_cast; linarith) (by push_cast; linarith)

theorem unitBound_of_sieveBound (h : ParameterizedProfileApproximation) : DepthOnePlateauApproximation := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c * c + 4 * c + 40, fun w ω S G L l Y q _inst hreg hL2 hSL hGEstimate hW hT hLogLeS hSPowLeLittleL _ _ hLogBound hYBound hq hQAux => ?_⟩
  have hHundredLeS : 100 ≤ S := hreg.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hsq := Real.sq_sqrt hS0
  have hSqrtSNonneg := Real.sqrt_nonneg S
  have hTwoHundredLeSqrtS : 200 ≤ Real.sqrt S := by linarith
  have hScaledSqrtSLeS : 200 * Real.sqrt S ≤ S := by nlinarith
  have hFortyThousandLeS : 40000 ≤ S := by linarith
  have hLNonneg : 0 ≤ L := by linarith
  have hHundredMulLLeS : 100 * L ≤ S := by linarith
  have hSLeEll : S ≤ l := (le_self_pow₀ hS1 (by omega)).trans hSPowLeLittleL
  have hEllPos : 0 < l := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [ω.weightSum3]; norm_num)
  have hζ : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hPrimeCastPos : ∀ P : Nat.Primes, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P => by exact_mod_cast P.2.pos
  have hPrimeLeTwoY : ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ≤ 2 * Y := fun P hP => by
    have h1 := (hT P hP).2
    have hYNonneg : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hζ hYNonneg]
  have hOneLeY : (1 : ℝ) ≤ Y := by
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast ω.primeGe P₀ hP₀
    linarith [hPrimeLeTwoY P₀ hP₀]
  have hLogPLeL : ∀ P ∈ ω.S, Real.log ((P : ℕ) : ℝ) ≤ L := fun P hP =>
    (Real.log_le_iff_le_exp (hPrimeCastPos P)).mpr (hW P hP).2
  have hLogYLeL : Real.log Y ≤ L := by
    have hYLePZero : (Y : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast (hT P₀ hP₀).1.le
    exact (Real.log_le_log (by linarith) hYLePZero).trans (hLogPLeL P₀ hP₀)
  have hinv : (S ^ (c * c + 4 * c + 40))⁻¹ ≤ (S ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) c) (pow_le_pow_right₀ hS1 (by nlinarith))
  have hT' : ω.InDyadicRange Y (S ^ c)⁻¹ := by
    intro P hP
    exact ⟨(hT P hP).1, (hT P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨k, hKCondition, hFactorBound, hCeil⟩ := exists_tent_resolution c hHundredLeS hSPowLeLittleL
  obtain ⟨Q, hQCondition, hQBound, hPrimePowBound, hqScaledLe, hQSpec⟩ :=
    exists_modulus_with_size (ω := ω) (q := q) hFortyThousandLeS hL2 hSL hHundredMulLLeS hOneLeY hLogYLeL hPrimeLeTwoY hQAux
  have : NeZero Q := ⟨hQCondition⟩
  have hEightEllLeEllSq : 8 * l ≤ l ^ 2 := by nlinarith
  have hEightEllPowLeY : (8 * l) ^ c ≤ (Y : ℝ) := by
    calc (8 * l) ^ c ≤ (l ^ 2) ^ c := pow_le_pow_left₀ (by linarith) hEightEllLeEllSq c
      _ = l ^ (2 * c) := by rw [pow_mul]
      _ ≤ l ^ (c * c + 4 * c + 40) := pow_le_pow_right₀ (by linarith) (by nlinarith)
      _ ≤ Y := hYBound
  have hEightEllCubeLeG : (8 * l) ^ 3 ≤ G := by
    have : (8 * l) ^ 3 ≤ l ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left (show (512 : ℝ) ≤ l by linarith) (pow_nonneg hEllPos.le 3)]
    linarith
  have hsr := hc w ω S G L (100 * L) (8 * l) Y 13 4 1 k Q hreg hT' hL2 hSL hGEstimate hLogYLeL
    (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) hFactorBound hCeil hEightEllPowLeY hEightEllCubeLeG
    (hQBound 13 le_rfl) (by linarith) hQSpec hLogLeS
  obtain ⟨hgm, hGLeQuarter, hGProperty⟩ := clipped_tent_props hKCondition hEllPos
  have hIterateEq : thresholdProfile (rampDefectProfile k (8 * l)) (1 / (2 * ((4 : ℕ) : ℝ))) 1 =
      singleLayerProfile fun μ => (max (max (rampDefectProfile k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal := by
    rw [show (1 / (2 * ((4 : ℕ) : ℝ))) = 1 / 8 by norm_num]
    exact iterate_bound_one_eq _ (by norm_num)
  obtain ⟨hKG, hKGCompanion⟩ := growth_constant_bounds c hFortyThousandLeS hL2 hHundredMulLLeS hSPowLeLittleL hLogBound
  have h13 : w.Has2 ω S 13 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ =>
      (max (max (rampDefectProfile k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) (fun _ => Q)
      (800 * (l * L ^ (c + 1))) (10 / S) := by
    intro X hX
    have hx := hsr X hX
    rw [hIterateEq] at hx
    exact hx.mono (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
  have hThirteenLogPrimeLeS : ∀ P ∈ ω.S, 13 * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by linarith [hLogPLeL P hP]
  have h4 := Setup2.Has2.has_min_scaled_of_has hreg hFortyThousandLeS hgm hGLeQuarter hThirteenLogPrimeLeS (hQBound 13 le_rfl) (hQBound 1 (by norm_num)) hq hPrimePowBound
    hqScaledLe (mul_nonneg hEllPos.le (pow_nonneg hLNonneg _)) hKG h13
  refine ⟨fun μ => min (16 * (max (max (rampDefectProfile k (8 * l) μ) 0 / 2 - 1 / 8) 0 / 2).toNNReal) 1,
    (hgm.const_mul 16).min measurable_const, fun μ => min_le_right _ _, fun μ hμ => ?_, ?_⟩
  · apply min_eq_right
    have := hGProperty μ hμ
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
    linarith
  · intro X hX
    exact (h4 X hX).mono hKGCompanion (by rw [div_le_div_iff_of_pos_right (by linarith)]; norm_num)

end ZeroEstimates
