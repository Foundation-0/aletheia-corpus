/- Reading edition
Shows that ramp-defect profiles are measurable and at most one. Decreasing profiles are
closed under sums and scalar multiples. These facts yield a parameterized profile
approximation statement with explicit size bounds.
-/

module
public import P.AuxiliaryBounds.I.IntegerApproximantCombination
public import P.AuxiliaryBounds.I.IntegerApproximationClosure
public import P.AuxiliaryBounds.R.RampDefectProfileHypothesis
public import P.ZeroEstimates.T.ThresholdIterateBasicProperties
public import P.ZeroEstimates.Q.QuadraticBarrierForThresholdIteration

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem measurable_gain_profile (k : ℕ) (lam : ℝ) : Measurable (rampDefectProfile k lam) :=
  (((measurable_const.min ((measurable_id.mul_const _).div_const _)).const_mul 2).sub_const 1).sub
    ((measurable_id.const_mul 2).div_const _)

theorem gain_profile_le_one {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hLamLowerBound : 0 < lam) (μ : ℝ) :
    rampDefectProfile k lam μ ≤ 1 := by
  unfold rampDefectProfile
  rcases le_total 0 μ with hμ | hμ
  · have h1 : min 1 (μ * k / lam) ≤ 1 := min_le_left _ _
    have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) hLamLowerBound.le
    linarith
  · have h1 : min 1 (μ * k / lam) ≤ μ * k / lam := min_le_right _ _
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h3 : μ * k ≤ μ * 1 := mul_le_mul_of_nonpos_left hk' hμ
    have h2 : μ * k / lam ≤ μ / lam := by
      rw [div_le_div_iff_of_pos_right hLamLowerBound]
      linarith
    have h4 : 2 * μ / lam = 2 * (μ / lam) := by ring
    linarith

theorem iterated_gain_le_quarter_mul {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hLamLowerBound : 0 < lam) (D N m : ℕ) (μ : ℝ) :
    (thresholdProfile (rampDefectProfile k lam) (1 / (2 * D)) N m μ : ℝ) ≤ N / 4 := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  show ((ThresholdIteration.thresholdIterate (rampDefectProfile k lam μ) (1 / (2 * D)) N m).toNNReal : ℝ) ≤ N / 4
  rw [Real.coe_toNNReal _ (ThresholdIteration.iterate_nonneg _ _ _ _)]
  exact ThresholdIteration.iterateBound_le_quarter (gain_profile_le_one hk hLamLowerBound μ) he N m

theorem bounded_step_iterated_gain {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hLamLowerBound : 0 < lam) {D n : ℕ} (hD : 1 ≤ D)
    (hDLeN2 : D ≤ n) (N : ℕ) : IsDecreasingProfile n (thresholdProfile (rampDefectProfile k lam) (1 / (2 * D)) N) := by
  have he : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  refine ⟨fun m => (ThresholdIteration.measurable_iterate (measurable_gain_profile k lam) _ N m).real_toNNReal,
    ⟨(N / 4 : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Real.toNNReal_le_toNNReal (ThresholdIteration.iterateBound_le_quarter (gain_profile_le_one hk hLamLowerBound μ) he N m)
  · exact Real.toNNReal_le_toNNReal (ThresholdIteration.iterate_antitone he N (Nat.le_succ m))
  · funext μ
    show (ThresholdIteration.thresholdIterate (rampDefectProfile k lam μ) (1 / (2 * D)) N m).toNNReal = 0
    rw [ThresholdIteration.iterate_eq_zero_of_cutoff_le (gain_profile_le_one hk hLamLowerBound μ) hD N (hDLeN2.trans hm), Real.toNNReal_zero]

theorem bounded_step_zero2 (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem bounded_step_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) :
    IsDecreasingProfile n (a + b) := by
  obtain ⟨ham, ⟨A, hA⟩, hEntryBound16, hVanishOn⟩ := ha
  obtain ⟨hbMeasurable, ⟨B, hB⟩, hbProperty, hbz⟩ := hb
  refine ⟨fun m => (ham m).add (hbMeasurable m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hEntryBound16 m μ) (hbProperty m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hVanishOn m hm, hbz m hm, add_zero]

theorem bounded_step_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) :
    IsDecreasingProfile n (t • a) := by
  obtain ⟨ham, ⟨A, hA⟩, hEntryBound16, hVanishOn⟩ := ha
  refine ⟨fun m => (ham m).const_smul t, ⟨t * A, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hA m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · exact mul_le_mul_of_nonneg_left (hEntryBound16 m μ) (zero_le : (0 : ℝ≥0) ≤ t)
  · rw [Pi.smul_apply, hVanishOn m hm, _root_.smul_zero]

theorem bounded_step_finset_sum {n : ℕ} (s : Finset ℕ) {a : ℕ → ℕ → ℝ → ℝ≥0} (ha : ∀ B ∈ s, IsDecreasingProfile n (a B)) :
    IsDecreasingProfile n (∑ B ∈ s, a B) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bounded_step_zero2 n
  | insert B s hB ih =>
    rw [Finset.sum_insert hB]
    exact bounded_step_add (ha B (Finset.mem_insert_self B s))
      (ih fun B' hB' => ha B' (Finset.mem_insert_of_mem hB'))

theorem admissible_family_const_unit {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {r : ℕ → ℝ → ℝ≥0} (hr : IsDecreasingProfile n r)
    (hrS : ∀ m μ, (r m μ : ℝ) ≤ S) (hS : 1 ≤ S) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    HasUniformProfileBounds ω S n (fun (_ : Nat.Primes) (_ : Unit) => r) :=
  ⟨fun _ _ => ⟨fun _ => hr, fun _ => hrS⟩, by simpa using hS, hn⟩

theorem mul_log_prime_le_of_size_params {ω : PrimeWeights2} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S) (hq : SizeParams ω S n (fun _ : Unit => q)) :
    ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  have hlq : Real.log (q : ℝ) ≤ S := (hq ()).1
  have hScaledPrimePowLeQ : 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (hq ()).2 P hP
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
  have hpos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos (by linarith) n
  have h4 : (1 : ℝ) ≤ 4 * S ^ 20 := by
    have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
  have h1 : (P : ℝ) ^ n ≤ q := by linarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := (Real.log_pow _ _).symm
    _ ≤ Real.log q := Real.log_le_log hpos h1
    _ ≤ S := hlq

theorem iterated_ramp_profile_approximation (hR : ParameterizedProfileApproximation) : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L z : ℝ)
    (Y n k q : ℕ) [NeZero q] (s : Finset ℕ) (lam : ℕ → ℝ) (D N : ℕ → ℕ) (wt : ℕ → ℝ≥0),
    GrowthScale ω S G → ω.InDyadicRange Y (S ^ c)⁻¹ → 2 ≤ L → Real.log S ≤ L → Real.log G ≤ L → Real.log Y ≤ L →
    (n : ℝ) ≤ Real.sqrt S → S ^ c ≤ k → SizeParams ω S n (fun _ : Unit => q) → 1 ≤ z → Real.log q ≤ z →
    z ≤ Real.sqrt S → (s.card : ℝ) ≤ S →
    (∀ B ∈ s, 2 ≤ D B ∧ 2 * D B + 5 ≤ n ∧ (N B : ℝ) ≤ Real.sqrt S ∧ ((k : ℝ) * S) ^ c ≤ lam B / k ∧
      lam B ^ c ≤ Y ∧ lam B ^ 3 ≤ G ∧ (wt B : ℝ) ≤ S ∧ wt B * (10 * N B / S) ≤ 1 / 2 ∧
      N B * lam B * z * L ^ c ≤ G) →
    ∑ B ∈ s, (wt B : ℝ) * N B ≤ S →
    ∑ B ∈ s, wt B * (N B * lam B * z * L ^ c) ≤ G →
    w.Has2 ω S n
      (fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ s, wt B • thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B))
      (fun _ => q) (∑ B ∈ s, wt B * (N B * lam B * z * L ^ c) + S ^ 30)
      (∑ B ∈ s, (wt B * (10 * N B / S) + 1 / S) + 1 / S) := by
  obtain ⟨c, hc⟩ := hR
  refine ⟨c, ?_⟩
  intro w ω S G L z Y n k q _ s lam D N wt hreg hThin hL hLogLeS hGProperty hLocFamily hn hk hq hz hzEq hzLeS hs hB hSizeLe hSumAux
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hOneLeK : 1 ≤ k := by
    have : (1 : ℝ) ≤ S ^ c := one_le_pow₀ hS1
    exact_mod_cast this.trans hk
  have hKPos : (0 : ℝ) < k := by exact_mod_cast hOneLeK
  have hLamLowerBound : ∀ B ∈ s, 0 < lam B := fun B hBs =>
    (div_pos_iff_of_pos_right hKPos).mp (lt_of_lt_of_le (pow_pos (mul_pos hKPos hS0) c) (hB B hBs).2.2.2.1)
  have hnl := mul_log_prime_le_of_size_params hS1 hq
  have hsq : (10 : ℝ) ≤ Real.sqrt S := by
    nlinarith [Real.sqrt_nonneg S, Real.mul_self_sqrt hS0.le]
  have hTenNLeS : ∀ B ∈ s, 10 * (N B : ℝ) ≤ S := fun B hBs => by
    have h := mul_le_mul hsq (hB B hBs).2.2.1 (Nat.cast_nonneg _) (Real.sqrt_nonneg S)
    rw [Real.mul_self_sqrt hS0.le] at h
    exact h
  have hinv : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hst : ∀ B ∈ s, IsDecreasingProfile n (thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B)) := fun B hBs =>
    bounded_step_iterated_gain hOneLeK (hLamLowerBound B hBs) (by have := (hB B hBs).1; omega)
      (by have := (hB B hBs).2.1; omega) (N B)
  have hIterateLeN : ∀ B ∈ s, ∀ m μ, (thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B) m μ : ℝ) ≤ N B :=
    fun B hBs m μ => by
      have h := iterated_gain_le_quarter_mul hOneLeK (hLamLowerBound B hBs) (D B) (N B) m μ
      have : (0 : ℝ) ≤ N B := Nat.cast_nonneg _
      linarith
  have hWtNLeS : ∀ B ∈ s, (wt B : ℝ) * N B ≤ S := fun B hBs =>
    (Finset.single_le_sum (f := fun B => (wt B : ℝ) * N B)
      (fun i _ => mul_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg _)) hBs).trans hSizeLe
  have hWeightedIterateProperty : ∀ B ∈ s, HasUniformProfileBounds ω S n
      (fun (_ : Nat.Primes) (_ : Unit) => wt B • thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B)) := by
    intro B hBs
    refine admissible_family_const_unit (bounded_step_smul (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (hIterateLeN B hBs m μ) (NNReal.coe_nonneg _)).trans (hWtNLeS B hBs)
  have hWeightedIterateFamily : ∀ B ∈ s, w.Has2 ω S n
      (fun (_ : Nat.Primes) (_ : Unit) => wt B • thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B))
      (fun _ => q) (wt B * (N B * lam B * z * L ^ c)) (wt B * (10 * N B / S) + 1 / S) := by
    intro B hBs
    obtain ⟨hD, hDLeN2, hN, hCeil, hYBound, hGScale, hWtAux, hwe, hNG⟩ := hB B hBs
    have h1 := hc w ω S G L z (lam B) Y n (D B) (N B) k q hreg hThin hL hLogLeS hGProperty hLocFamily hD hDLeN2 hn hN hk hCeil
      hYBound hGScale hq hz hzEq hzLeS
    have hr := hst B hBs
    have ha : HasUniformProfileBounds ω S n
        (fun (_ : Nat.Primes) (_ : Unit) => thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B)) :=
      admissible_family_const_unit hr (fun m μ => by linarith [hIterateLeN B hBs m μ, hTenNLeS B hBs]) hS1 hnl
    have hca : HasUniformProfileBounds ω S n (wt B •
        fun (_ : Nat.Primes) (_ : Unit) => thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B)) :=
      hWeightedIterateProperty B hBs
    have he : 10 * (N B : ℝ) / S ≤ 1 := by
      rw [div_le_one hS0]
      exact hTenNLeS B hBs
    exact Setup2.Has2.smul hreg ha hWtAux hca hq hNG he (by linarith) h1
  have heq : (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B)) =
      fun (_ : Nat.Primes) (_ : Unit) => ∑ B ∈ s, wt B • thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B) := by
    funext P α
    simp only [Finset.sum_apply]
  have hSumProperty : HasUniformProfileBounds ω S n (∑ B ∈ s, fun (_ : Nat.Primes) (_ : Unit) =>
      wt B • thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B)) := by
    rw [heq]
    refine admissible_family_const_unit
      (bounded_step_finset_sum s fun B hBs => bounded_step_smul (hst B hBs) (wt B)) (fun m μ => ?_) hS1 hnl
    rw [Finset.sum_apply, Finset.sum_apply, NNReal.coe_sum]
    refine le_trans (Finset.sum_le_sum fun B hBs => ?_) hSizeLe
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hIterateLeN B hBs m μ) (NNReal.coe_nonneg _)
  have hWeightedProductLeG : ∀ B ∈ s, (wt B : ℝ) * (N B * lam B * z * L ^ c) ≤ G := fun B hBs => by
    have hzNonneg : 0 ≤ z := by linarith
    have hLPowNonneg : 0 ≤ L ^ c := pow_nonneg (by linarith) c
    exact (Finset.single_le_sum (f := fun B => (wt B : ℝ) * (N B * lam B * z * L ^ c))
      (fun i hi => mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (hLamLowerBound i hi).le) hzNonneg) hLPowNonneg)) hBs).trans hSumAux
  have hsum := Setup2.Has2.sum2 hreg s hs
    (a := fun B => fun (_ : Nat.Primes) (_ : Unit) => wt B • thresholdProfile (rampDefectProfile k (lam B)) (1 / (2 * D B)) (N B))
    (B := fun B => (wt B : ℝ) * (N B * lam B * z * L ^ c)) (e := fun B => wt B * (10 * N B / S) + 1 / S)
    hWeightedIterateProperty
    hSumProperty hq hWeightedProductLeG hSumAux (fun B hBs => by linarith [(hB B hBs).2.2.2.2.2.2.2.1]) hWeightedIterateFamily
  rw [← heq]
  exact hsum

end ZeroEstimates
