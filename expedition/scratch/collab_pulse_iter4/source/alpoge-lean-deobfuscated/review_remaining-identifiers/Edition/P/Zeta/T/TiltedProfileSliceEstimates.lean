/- Reading edition
Establishes monotonicity and within-cell variation bounds for tilted profiles, verifies
admissibility of full slice counts, and estimates sums of slice indicators.
-/

module

public import P.Zeta.P.ProfileSlicingAndMass
public import P.Zeta.E.ExponentialBucketIndexing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.TiltedProfileSlices

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.GridApproximation ZetaTheory.GridApproximation.BucketIndexing

section ExcessPairs

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem signed_profile_apply {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    tiltedProfileWeights (n := k) f h η r h β i j μ = totalIndicatorProfile (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal * profile2 f h η β j μ := rfl

theorem profile_eq_sum_shifted_bounded_step (t : Fin N) (j : ℕ) (μ : ℝ) :
    totalIndicatorProfile (n := k) f h η t j μ = ∑ k' : Fin k, WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun K => f t K - k') h η j μ := by
  simp [totalIndicatorProfile, Finset.sum_apply]

theorem indicator_step_antitone (g : ℤ → ℕ) {j' j : ℕ} (hjLe2 : j' ≤ j) (μ : ℝ) :
    WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ ≤ WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j' μ := by
  unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num

theorem indicator_step_le_one (g : ℤ → ℕ) (j : ℕ) (μ : ℝ) : WeightSystem.toBoundedStep (WeightSystem.indicatorBelow g) h η j μ ≤ 1 := by
  unfold WeightSystem.toBoundedStep WeightSystem.indicatorBelow
  split_ifs <;> simp

theorem tilted_profile_antitone {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j' j : ℕ} (hjLe2 : j' ≤ j) (μ : ℝ) :
    tiltedProfileWeights (n := k) f h η r h β i j μ ≤ tiltedProfileWeights (n := k) f h η r h β i j' μ := by
  rw [signed_profile_apply, signed_profile_apply, profile_eq_sum_shifted_bounded_step, profile_eq_sum_shifted_bounded_step]
  exact add_le_add (Finset.sum_le_sum fun k' _ => indicator_step_antitone _ hjLe2 μ)
    (mul_le_mul_of_nonneg_left (indicator_step_antitone _ hjLe2 μ) (by positivity))

theorem support_bounds_of_signed_profile_ne_zero (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {j : ℕ} {μ : ℝ} (hNonzero : tiltedProfileWeights (n := k) f h η r h β i j μ ≠ 0) :
    0 < μ ∧ j < k ∧ 0 ≤ logGridIndex h η μ ∧ (logGridIndex h η μ + 1) * η ≤ β₀ := by
  by_cases hμ : 0 < μ
  · by_cases hj : j < f β.1 (logGridIndex h η μ)
    · have hw := hAdmissible22 β.1
      have hf : f β.1 (logGridIndex h η μ) ≠ 0 := by omega
      exact ⟨hμ, lt_of_lt_of_le hj (hw.1 _), (hw.2 _ hf).1, (hw.2 _ hf).2⟩
    · exfalso
      apply hNonzero
      have hz : ∀ c : ℕ, ¬ j < f β.1 (logGridIndex h η μ) - c := fun c hc => hj (lt_of_lt_of_le hc (Nat.sub_le _ _))
      rw [signed_profile_apply, profile_eq_sum_shifted_bounded_step]
      simp only [profile2, toBoundedStep_eq_bucket hμ, WeightSystem.indicatorBelow, hz, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  · exfalso
    apply hNonzero
    rw [signed_profile_apply, profile_eq_sum_shifted_bounded_step]
    simp [WeightSystem.toBoundedStep, hμ, profile2]

theorem tilted_variation_same_cell_le (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {D : ℕ} (hEtaLeInvD : η ≤ 1 / D) (j : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (hK : logGridIndex h η μ' = logGridIndex h η μ) (hK0 : 0 ≤ logGridIndex h η μ)
    (hKLePow : (logGridIndex h η μ + 1) * η ≤ β₀) :
    |(D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k)| ≤ 3 / 5 := by
  have hCardNe2 : (0 : ℝ) < k := by exact_mod_cast hk
  have hValMuEq : totalIndicatorProfile (n := k) f h η β.1 j μ' = totalIndicatorProfile (n := k) f h η β.1 j μ := by
    rw [profile_eq_sum_shifted_bounded_step, profile_eq_sum_shifted_bounded_step]
    simp only [toBoundedStep_eq_bucket hμ, toBoundedStep_eq_bucket hμ', hK]
  have hb_eq : profile2 f h η β j μ' = profile2 f h η β j μ := by
    simp only [profile2, toBoundedStep_eq_bucket hμ, toBoundedStep_eq_bucket hμ', hK]
  have hValNonneg : (0 : ℝ) ≤ (profile2 f h η β j μ : ℝ) := NNReal.coe_nonneg _
  have hb1 : (profile2 f h η β j μ : ℝ) ≤ 1 := by exact_mod_cast indicator_step_le_one _ j μ
  have hdiff : (tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) - tiltedProfileWeights (n := k) f h η r h β i j μ =
      ((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal : ℝ)) * (profile2 f h η β j μ : ℝ) := by
    rw [signed_profile_apply, signed_profile_apply, hValMuEq, hb_eq]
    push_cast
    ring
  have hmem := bucketIndex_spec hh hη hμ
  have hMuPrime := bucketIndex_spec hh hη hμ'
  rw [hK] at hMuPrime
  have hKNonneg : (0 : ℝ) ≤ (logGridIndex h η μ : ℝ) := by exact_mod_cast hK0
  have hAbsMuDiffLe : |μ' - μ| ≤ h * Real.exp ((logGridIndex h η μ + 1) * η) - h * Real.exp (logGridIndex h η μ * η) := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, hMuPrime.1, hMuPrime.2]
  have hEtaLeBetaZero : η ≤ β₀ := by nlinarith
  have hKEtaLeBeta : (logGridIndex h η μ : ℝ) * η ≤ β₀ := by nlinarith
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_pos hη] at this
    exact (le_abs_self _).trans this
  have hExpLe3 : Real.exp β₀ ≤ 1 + 2 * β₀ := by
    have := Real.abs_exp_sub_one_le (x := β₀) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ β₀ by linarith)] at this
    linarith [(le_abs_self (Real.exp β₀ - 1)).trans this]
  have hExpLeExpBeta : Real.exp (logGridIndex h η μ * η) ≤ Real.exp β₀ := Real.exp_le_exp.2 hKEtaLeBeta
  have hExpDiffLe : h * Real.exp ((logGridIndex h η μ + 1) * η) - h * Real.exp (logGridIndex h η μ * η) ≤
      h * (1 + 2 * β₀) * (2 * η) := by
    have hsplit : Real.exp ((logGridIndex h η μ + 1) * η) = Real.exp (logGridIndex h η μ * η) * Real.exp η := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have hExpSubOneNonneg : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    calc h * (Real.exp (logGridIndex h η μ * η) * Real.exp η) - h * Real.exp (logGridIndex h η μ * η)
        = h * Real.exp (logGridIndex h η μ * η) * (Real.exp η - 1) := by ring
      _ ≤ h * (1 + 2 * β₀) * (2 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hExpLeExpBeta.trans hExpLe3) hh.le) he1 hExpSubOneNonneg (by nlinarith)
  have hρ : |ProjectiveLineShells.rho2 r i| ≤ (r : ℝ) / 2 := by
    unfold ProjectiveLineShells.rho2
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have hiNonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have ha : |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineShells.rho2 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i)|
      ≤ 2 / (3 * h) * |μ' - μ| * ((r : ℝ) / 2) := by
    have heq : ((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineShells.rho2 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i)
        = -(2 / (3 * h)) * (μ' - μ) * ProjectiveLineShells.rho2 r i := by
      field_simp
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * h))]
    exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hs : |(tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) - tiltedProfileWeights (n := k) f h η r h β i j μ| ≤ 34 * k * η := by
    rw [hdiff, abs_mul, abs_of_nonneg hValNonneg]
    have hmax : |((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i).toNNReal : ℝ))| ≤
        |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineShells.rho2 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i)| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    have hProdEq : 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((50 * (k : ℝ)) / 2) =
        100 / 3 * (1 + 2 * β₀) * (k * η) := by
      field_simp
      ring
    have hkEtaNonneg : 0 ≤ (k : ℝ) * η := by positivity
    calc _ ≤ |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ProjectiveLineShells.rho2 r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ProjectiveLineShells.rho2 r i)| * 1 :=
          mul_le_mul hmax hb1 hValNonneg (abs_nonneg _)
      _ ≤ 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((r : ℝ) / 2) := by
          rw [mul_one]
          refine ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAbsMuDiffLe.trans hExpDiffLe) (by positivity)) (by positivity))
      _ = 100 / 3 * (1 + 2 * β₀) * (k * η) := by rw [hr]; push_cast; exact hProdEq
      _ ≤ 34 * k * η := by nlinarith
  have hDEtaLeOne : (D : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · simp [h0]
    · have hD0 : (0 : ℝ) < D := by exact_mod_cast h0
      have := (le_div_iff₀ hD0).1 hEtaLeInvD
      linarith
  have hScaledDiffEq : (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) =
      (D / (64 * k)) * ((tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) - tiltedProfileWeights (n := k) f h η r h β i j μ) := by ring
  rw [hScaledDiffEq, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) / (64 * k) * |(tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) - tiltedProfileWeights (n := k) f h η r h β i j μ| ≤ (D : ℝ) / (64 * k) * (34 * k * η) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 34 / 64 * (D * η) := by field_simp
    _ ≤ 3 / 5 := by nlinarith

theorem tilted_support_cell_bounds (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (hNonzero : tiltedProfileWeights (n := k) f h η r h β i j μ ≠ 0) :
    j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) := by
  obtain ⟨hμ, hjk, hK0, hKLePow⟩ := support_bounds_of_signed_profile_ne_zero f hAdmissible22 β i hNonzero
  have hmem := bucketIndex_spec hh hη hμ
  have hKNonneg : (0 : ℝ) ≤ (logGridIndex h η μ : ℝ) := by exact_mod_cast hK0
  refine ⟨hjk, ?_, ?_⟩
  · have : h ≤ h * Real.exp (logGridIndex h η μ * η) :=
      le_mul_of_one_le_right hh.le (Real.one_le_exp (by positivity))
    linarith [hmem.1]
  · exact hmem.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hKLePow) hh.le)

theorem full_slice_indicator_estimate (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hEtaLeInvD : η ≤ 1 / D) (n : ℕ) {j : ℕ} (hj : j < n) (μ : ℝ) (α : ℕ) :
    (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ = 1 ∧ (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ = 1) ∨
      (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ = 0 ∧ ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ = 0 ∨ ((α : ℝ) < (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2))) := by
  classical
  have hKCondition : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hCardNe2 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' hjLe2 => slice_mono hCardNe2 α (tilted_profile_antitone f β i hjLe2 μ')
  have hle : ∀ j' μ', slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  by_cases hμ : 0 < μ
  · rw [toBoundedStep_eq_bucket hμ]
    simp only [WeightSystem.indicatorBelow]
    by_cases hlt : j < fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n (logGridIndex h η μ)
    · left
      refine ⟨if_pos hlt, ?_⟩
      exact (lt_fullSliceCount_iff _ hanti hle hj _).1 hlt μ (bucketIndex_spec hh hη hμ).1 (bucketIndex_spec hh hη hμ).2
    · right
      refine ⟨if_neg hlt, ?_⟩
      by_cases hz : (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ = 0
      · exact Or.inl hz
      · right
        have hpos : (α : ℝ) < (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) := by
          by_contra hc
          apply hz
          unfold slice
          rw [Real.toNNReal_eq_zero.2 (by linarith)]
          simp
        have hsne : tiltedProfileWeights (n := k) f h η r h β i j μ ≠ 0 := by
          intro h0
          rw [h0] at hpos
          simp at hpos
          linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
        obtain ⟨-, -, hK0, hKLePow⟩ := support_bounds_of_signed_profile_ne_zero f hAdmissible22 β i hsne
        have hnot : ¬ ∀ μ', h * Real.exp (logGridIndex h η μ * η) < μ' → μ' ≤ h * Real.exp ((logGridIndex h η μ + 1) * η) →
            (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ' = 1 := fun hSliceEqOne => hlt ((lt_fullSliceCount_iff _ hanti hle hj _).2 hSliceEqOne)
        push_neg at hnot
        obtain ⟨μ', h1, h2, hne1⟩ := hnot
        have hμ' : 0 < μ' := lt_of_le_of_lt (by positivity) h1
        have hK' : logGridIndex h η μ' = logGridIndex h η μ := bucketIndex_eq_of_bounds hh hη h1 h2
        have hx' : (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) / (64 * k) < α + 1 := by
          by_contra hc
          apply hne1
          unfold slice
          have hOneLeToNNReal : (1 : ℝ≥0) ≤ Real.toNNReal ((D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - α) := by
            rw [← Real.toNNReal_one]
            exact Real.toNNReal_le_toNNReal (by linarith)
          exact min_eq_left hOneLeToNNReal
        have hStepEst := tilted_variation_same_cell_le f hβ₀ hh hη hr hk β i hEtaLeInvD j hμ hμ' hK' hK0 hKLePow
        rw [abs_le] at hStepEst
        exact ⟨hpos, by linarith [hStepEst.1, hStepEst.2]⟩
  · right
    refine ⟨by simp [WeightSystem.toBoundedStep, hμ], Or.inl ?_⟩
    have hs0 : tiltedProfileWeights (n := k) f h η r h β i j μ = 0 := by
      by_contra h0
      exact hμ (support_bounds_of_signed_profile_ne_zero f hAdmissible22 β i h0).1
    simp [slice, hs0]

theorem full_slice_count_admissible (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (hEtaLeInvD : η ≤ 1 / D) (n : ℕ) (hUpper13 : k ≤ n) (α : ℕ) :
    isAdmissibleProfile β₀ η k (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n) := by
  classical
  have hKCondition : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hCardNe2 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' hjLe2 => slice_mono hCardNe2 α (tilted_profile_antitone f β i hjLe2 μ')
  have hle : ∀ j' μ', slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  have hExpBand : ∀ (K : ℤ) (j : ℕ), (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) →
      (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ = 1) → j < k ∧ 0 ≤ K ∧ (K + 1) * η ≤ β₀ := by
    intro K j hP
    have hlt : h * Real.exp (K * η) < h * Real.exp ((K + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hh
    have h1 := hP _ hlt le_rfl
    have hNonzero : tiltedProfileWeights (n := k) f h η r h β i j (h * Real.exp ((K + 1) * η)) ≠ 0 := by
      intro h0
      rw [slice, h0] at h1
      simp at h1
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    obtain ⟨-, hjk, hK0, hKLePow⟩ := support_bounds_of_signed_profile_ne_zero f hAdmissible22 β i hNonzero
    rw [bucketIndex_eq_of_bounds hh hη hlt le_rfl] at hK0 hKLePow
    exact ⟨hjk, hK0, hKLePow⟩
  constructor
  · intro K
    unfold fullSliceCount
    refine (Finset.card_le_card (t := Finset.range k) fun j hj => ?_).trans (Finset.card_range k).le
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact (hExpBand K j hj.2).1
  · intro K hK
    have hnPos : 0 < n := by omega
    have hpos : 0 < fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n K := Nat.pos_of_ne_zero hK
    have hP := (lt_fullSliceCount_iff _ hanti hle hnPos K).1 hpos
    exact ⟨(hExpBand K 0 hP).2.1, (hExpBand K 0 hP).2.2⟩

theorem sum_tilted_threshold_indicators (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (j : ℕ) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  by_cases hc : j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀)
  · rw [if_pos hc, Finset.sum_boole, mul_one]
    exact_mod_cast card_overlapping_slices_le_two _ D
  · rw [if_neg hc, mul_zero]
    refine (Finset.sum_eq_zero fun α _ => if_neg fun hα => hc ?_).le
    have hNonzero : tiltedProfileWeights (n := k) f h η r h β i j μ ≠ 0 := by
      intro h0
      have := hα.1
      rw [h0] at this
      simp at this
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact tilted_support_cell_bounds f hAdmissible22 hh hη β i hNonzero

theorem sum_tilted_slice_discrepancy (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (hEtaLeInvD : η ≤ 1 / D) (n : ℕ) (hUpper13 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) -
        (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ)) ^ 2 ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (sum_tilted_threshold_indicators f hAdmissible22 hh hη β i D j μ)
  have hS0 : (0 : ℝ) ≤ ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
  have hS1 : ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ ≤ 1)
  rcases full_slice_indicator_estimate f hAdmissible22 hβ₀ hh hη hr hk β i hEtaLeInvD n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, if_pos h2]
    push_cast
    nlinarith

theorem val_sum_le_log_card (hAdmissible22 : ∀ t, isAdmissibleProfile β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (hEtaLeInvD : η ≤ 1 / D) (n : ℕ) (hUpper13 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) ≤
      ∑ α ∈ Finset.range D, (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) +
        2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  have hSliceLeStep : ∀ α, ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) ≤ (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by
    intro α
    have hS1 : ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ ≤ 1)
    have hI0 : (0 : ℝ) ≤ (if (α : ℝ) < (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rcases full_slice_indicator_estimate f hAdmissible22 hβ₀ hh hη hr hk β i hEtaLeInvD n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, if_pos h2]; push_cast; linarith
  calc ∑ α ∈ Finset.range D, ((slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) j μ : ℝ)
      ≤ ∑ α ∈ Finset.range D, ((WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0)) := Finset.sum_le_sum fun α _ => hSliceLeStep α
    _ = ∑ α ∈ Finset.range D, (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow (fullSliceCount (slice D (64 * k) (tiltedProfileWeights (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (tiltedProfileWeights (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (sum_tilted_threshold_indicators f hAdmissible22 hh hη β i D j μ)

end ExcessPairs

end ZetaTheory.GridApproximation.TiltedProfileSlices
