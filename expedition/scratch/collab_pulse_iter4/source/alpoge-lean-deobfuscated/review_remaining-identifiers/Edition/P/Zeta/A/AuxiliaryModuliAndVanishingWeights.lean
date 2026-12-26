/- Reading edition
Uses band approximants to obtain separated auxiliary moduli satisfying logarithmic bounds
and a family of vanishing weights for the bounded input profiles.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.T.TopScaleProfileExistence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ThreeNodeApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter

open Classical

private theorem indicator_profile_within_bounds {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : HasBandSupport η m g) (a : σ₀) :
    (WeightSystem.indicatorBelow (g a)).withinBounds m 0 (topScaleIndex η) := by
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [WeightSystem.indicatorBelow]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> simp
  · have h1 : ¬ j < g a k := not_lt.2 (le_trans (hg.1 a k) hj)
    simp [WeightSystem.indicatorBelow, h1]
  · have hj : j < g a k := by
      by_contra h1
      exact hNonzero (by simp [WeightSystem.indicatorBelow, h1])
    obtain ⟨hLeftAtK, hRightAtK⟩ := hg.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hneg : (k : ℝ) * η < 0 := by nlinarith
      have := Real.exp_lt_exp.2 hneg
      rw [Real.exp_zero] at this
      linarith
    · have hle : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact hRightAtK
      have hlt : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hk : (k : ℝ) < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        nlinarith
      exact Int.lt_ceil.2 hk

theorem exists_moduli_and_vanishing_weights (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) (U : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → Real.log q ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → PrimePowerApproximation.isAdmissible2 sc →
    ∀ Q₀ : ℕ, (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∃ (Q₁ : ℕ) (_ : NeZero Q₁), (q : ℝ) * sc.T ^ 10 ≤ Q₁ ∧ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ ∧
      3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ ∧ Real.log Q₁ ≤ U ∧
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (∀ a : σ₀, w.VanishingWeights sc Q₁ ((WeightSystem.indicatorBelow (g a)).toBoundedStep h η)) := by
  obtain ⟨threshold3, hce⟩ := HalfThresholdStage.TopScaleProfileExistence.topScale_profile_existence hH
  refine ⟨threshold3, fun ce hCe => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce hCe
  refine ⟨4, fun C hC => ⟨max c₁ 2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' U hProdCompat hEnergy hr1 hrm hmn hSize hq hq' hStepLe hStepAux hScaleOk Q₀ hQ hQZeroSpec hQZeroAux
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hTwoThousandLeC : 2000 ≤ c := le_trans (le_max_right _ _) hc
  have hTwoThousandLeCReal : (2000 : ℝ) ≤ c := by exact_mod_cast hTwoThousandLeC
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos]
    have := Real.exp_one_lt_d9
    linarith [sc.hundred_le_T]
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) hProdCompat.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hOneLeY : 1 ≤ sc.Y := by
    have hNonzero : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := sc.ω.weightSum3
      rw [hS, Finset.sum_empty] at h1
      norm_num at h1
    obtain ⟨P, hP⟩ := hNonzero
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
    have hPrimeLeY := (sc.bounded2 P hP).2
    have : ((P : ℕ) : ℝ) ≤ sc.Y := hPrimeLeY
    linarith
  have hOneLeQPrime : (1 : ℝ) ≤ q' :=
    le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeY) (one_le_pow₀ hOneLeHT)) hq'
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hOneLeQ0 : (1 : ℝ) ≤ Q₀ := le_trans (one_le_mul_of_one_le_of_one_le hOneLeQPrime hOneLeTPowTen) hQ
  have hQZeroPos : (0 : ℝ) < Q₀ := by linarith
  have hTenLogTLeLogQZero : 10 * Real.log sc.T ≤ Real.log Q₀ := by
    have h1 := Real.log_le_log (by positivity) hQ
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_nonneg hOneLeQPrime
    push_cast at h1
    linarith
  have hNCastNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hEnergy.hNBound5
  have hFourNLeCN : 4 * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right hC hNCastNonneg
  have hScaledLogTLeCLogT : 2000 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right hTwoThousandLeCReal (by linarith)
  have hScaledLogTLeU : 2005 * Real.log sc.T ≤ U := by linarith
  have hΘ : Θ ≤ U / 10 := by
    have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hEnergy.ge]
    have hTRootNonneg : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      norm_num
    have hThetaSqPowLeTRootPow : (Θ ^ 2) ^ (1000 : ℕ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [htT, ← pow_mul]
      exact le_trans (pow_le_pow_right₀ hOneLeTheta hTwoThousandLeC) hEnergy.pow_le
    have hsq : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num) hTRootNonneg hThetaSqPowLeTRootPow
    have hHundredThetaLeThetaSq : 100 * Θ ≤ Θ ^ 2 := by nlinarith [hEnergy.ge]
    linarith
  have hOneLeScaleFactor : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])) hOneLeTPowTen
  have hQZeroLeScaledQZero : (Q₀ : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have e : (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = (Q₀ : ℝ) * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := by ring
    rw [e]
    exact le_mul_of_one_le_right hQZeroPos.le hOneLeScaleFactor
  have hb1 : (1 : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := le_trans hOneLeQ0 hQZeroLeScaledQZero
  have hM1 : (1 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := le_trans hb1 (le_max_right _ _)
  have hMaxLeCeil : max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := Nat.le_ceil _
  have hcM : (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ 2 * max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
    linarith
  have hcpos : (0 : ℝ) < (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by linarith
  have hLogScaledQZeroAddLogTwoLeU : Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) + Real.log 2 ≤ U := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hr1 : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1)
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hRLogThreeLeTwiceR : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h3 hr0
    push_cast
    linarith
  have hLogScaledQLeUOfPos : 0 < q → Real.log ((q : ℝ) * sc.T ^ 10) + Real.log 2 ≤ U := by
    intro hQNonneg2
    have hQCastPos : (0 : ℝ) < q := by exact_mod_cast hQNonneg2
    rw [Real.log_mul hQCastPos.ne' (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have hLogCeilMaxLeU : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ U := by
    have h1 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hcpos hcM
    rcases le_total ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) with hab | hab
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by rw [max_eq_right hab]
      linarith
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((q : ℝ) * sc.T ^ 10) := by rw [max_eq_left hab]
      have hQNonneg2 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hab
          simp at hab
          linarith
        · exact h0
      linarith [hLogScaledQLeUOfPos hQNonneg2]
  have hQZeroLeCeilMax : (Q₀ : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := le_trans hQZeroLeScaledQZero (le_trans (le_max_right _ _) hMaxLeCeil)
  have hLogQ0Le : Real.log Q₀ ≤ U := by linarith
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  haveI hNonzero : NeZero ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ := ⟨by
    intro h0
    rw [h0] at hcpos
    simp at hcpos⟩
  have hYPowMulHTPowLeQPrime : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ (q' : ℝ) := by
    refine le_trans ?_ hq'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeY (by omega)) (by positivity)
  have hQPrimeLeCeilMax : (q' : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) hOneLeTPowTen
    linarith
  have hAppliedCOne := hc₁ c hc1 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hProdCompat hEnergy hmn hYPowMulHTPowLeQPrime
  refine ⟨⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊, hNonzero, le_trans (le_max_left _ _) hMaxLeCeil, le_trans (le_max_right _ _) hMaxLeCeil,
    le_trans hQZeroSpec (Real.log_le_log hQZeroPos hQZeroLeCeilMax), hLogCeilMaxLeU, by linarith,
    ⟨fun a => Classical.choice ((hAppliedCOne (WeightSystem.indicatorBelow (g a)) (indicator_profile_within_bounds hEnergy.hEtaPos7 hSize a)).2
      ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ hQPrimeLeCeilMax (by linarith))⟩⟩

end ZetaTheory.DefectVanishesOn.ThreeNodeApproximation
