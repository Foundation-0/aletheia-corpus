/- Reading edition
Gathers bounds on truncated profiles, logarithms and large scale parameters, then states
and proves a local expansion step producing certified cells for shifted level profiles.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.ProfileFamilyConstruction

theorem truncated_shift_withinBounds (f : ℤ → ℕ) (k' m : ℕ) (k₀ k₁ : ℤ) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → k₀ ≤ k ∧ k < k₁) : (WeightSystem.indicatorBelow fun k => f k - k').withinBounds m k₀ k₁ := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hj => ?_⟩
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> (simp; try omega)
  · simp only [WeightSystem.indicatorBelow]
    split_ifs <;> simp
  · have := hm k
    simp only [WeightSystem.indicatorBelow]
    split_ifs with h1
    · omega
    · rfl
  · apply hs k
    intro h0
    apply hj
    simp [WeightSystem.indicatorBelow, h0]

theorem support_lt_topScale {η : ℝ} (hη : 0 < η) {Λ : Type} {f : Λ → ℤ → ℕ} (hW : UnitIntervalModel η f) (t : Λ)
    (k : ℤ) (hk : f t k ≠ 0) : 0 ≤ k ∧ k < topScaleIndex η := by
  obtain ⟨h0, h1⟩ := hW t k hk
  refine ⟨h0, ?_⟩
  have h2 : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h1
  have h3 : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
    rw [le_div_iff₀ hη]
    exact h2
  have h4 : ((k + 1 : ℤ) : ℝ) ≤ ((⌈Real.log 1.8 / η⌉ : ℤ) : ℝ) := by
    push_cast
    exact h3.trans (Int.le_ceil _)
  have h5 := Int.cast_le.mp h4
  show k < ⌈Real.log 1.8 / η⌉
  omega

theorem scaling_lo_le_Y (sc : InfiniteDepthScaling) : sc.lo ≤ sc.Y := by
  have hSNonempty : sc.ω.S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 := sc.ω.weightSum3
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hSNonempty
  exact (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2

theorem log_le_two_sqrt2 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

theorem product_log_le_sq {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hx2 : 2 + c ≤ x)
    (hx3 : 16 * (b + 2) ^ 2 ≤ x) : (x + 2 + c) * (b + 2) * Real.log x ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := log_le_two_sqrt2 hx0
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 4 * (b + 2) ≤ Real.sqrt x := by
    have h1 : (4 * (b + 2)) ^ 2 ≤ x := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc (x + 2 + c) * (b + 2) * Real.log x ≤ (2 * x) * (b + 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hl hLogXNonneg (by positivity)
    _ = x * (4 * (b + 2)) * Real.sqrt x := by ring
    _ ≤ x * Real.sqrt x * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hs hx0.le
    _ = x ^ 2 := by rw [mul_assoc, hsq]; ring

theorem large_T_root_bounds {x T : ℝ} (hx : 100 ≤ x) (hT : x ^ 6000 ≤ T) :
    x ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 2 ∧ Real.log 2 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 2 ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hx0 : 0 < x := by linarith
  have hTPos2 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos2.le _
  have hTEqRootPow : T = (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos2.le]
    norm_num
  set u := T ^ (1 / 1000 : ℝ) with hu
  have hXSixthLeU : x ^ 6 ≤ u := by
    have h1 : (x ^ 6) ^ 1000 ≤ u ^ 1000 := by
      rw [← pow_mul, ← hTEqRootPow]
      exact hT
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hx3 : (10 : ℝ) ^ 6 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢
    linarith
  have hSixthEqCubeMulCube : x ^ 6 = x ^ 3 * x ^ 3 := by ring
  have k1_2 : x ^ 3 ≤ u / 2 := by nlinarith
  have hFourLeU : 4 ≤ u := by nlinarith
  refine ⟨k1_2, ?_, ?_⟩
  · have hXCubeLeSqrtU : x ^ 3 ≤ Real.sqrt u := by
      have h0 : (x ^ 3) ^ 2 ≤ u := by nlinarith
      have h1 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlu := log_le_two_sqrt2 (by linarith : (0 : ℝ) < u)
    have hLogTEqScaledLogU : Real.log T = 1000 * Real.log u := by
      conv_lhs => rw [hTEqRootPow]
      rw [Real.log_pow]
      norm_num
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [hLogTEqScaledLogU]
    nlinarith
  · have h1 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [← hTEqRootPow] at h1
    nlinarith

theorem log_five_le_two : Real.log 5 ≤ 2 := by
  have hFiveLeExpTwo : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith
  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) hFiveLeExpTwo
    _ = 2 := Real.log_exp 2

theorem boundedStep_decreasing {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (h η : ℝ) :
    IsDecreasingProfile m (P.toBoundedStep h η) := by
  obtain ⟨hA, h1, hz, -⟩ := hP
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold WeightSystem.toBoundedStep
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    exact (Measurable.of_discrete (f := fun k : ℤ => P j (k - 1))).comp hc
  · unfold WeightSystem.toBoundedStep
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hA _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold WeightSystem.toBoundedStep
    split_ifs
    · exact hz _ _ hj
    · rfl

def LocalStepStatement : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS cutBoxAtSix : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ cutBoxAtSix → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : Setup2) (sc sc' : InfiniteDepthScaling) (h : ℝ) (k₀ : ℤ), FinitePlace2 cutBoxAtSix B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc' →
      ProfileScaleHypotheses ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → UniformGoodModuli w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ stages cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → UnitIntervalModel η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ stages → (2 : ℝ) ^ stages ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      stageDegreeBound2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (plateauExponents e₀ stages) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      StageExpansion w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (plateauExponents e₀ stages) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', IsDecreasingProfile n ((WeightSystem.indicatorBelow fun k => g α.1 (k + k₀) - α.2.1).toBoundedStep h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.VanishingWeights sc' Q ((WeightSystem.indicatorBelow fun k => g α.1 k - α.2.1).toBoundedStep (h * Real.exp (-(k₀ * η))) η))) ∧
      (∀ α : Fin N × Fin n × Fin M', r ≤ (α.2.1 : ℕ) →
        ∃ ζ : CellStableFamily w sc' q ((WeightSystem.indicatorBelow fun k => g α.1 k - α.2.1).toBoundedStep (h * Real.exp (-(k₀ * η))) η),
          PrimePowerApproximation.CellApproximationBounds ζ)

theorem localStepStatement_holds : LocalStepStatement := by
  refine ⟨6000, fun c₄ hc₄ A a₄ ce cS cutBoxAtSix hce hCS B => ?_⟩
  refine ⟨max (max 100 (2 + (cS : ℝ))) (16 * (max B 0 + 2) ^ 2), ?_⟩
  intro x hx η hη hHalf n hn hnx w sc sc' h k₀ hProdCompat hk₀ hKBound hn' hT' hY' heBound hScaleOk hSE hSup q _ hqLower hTwoLe
    r N M' g e₀ stages cF E ρ o ε D R hr1 hr hN hM' he₀ hNM hGrowth28 hg hLogBound28 hDyadicLower hDyadicUpper hENonneg hEBound hRhoSign hStepBound20 hONonneg hInvScaleEq hε0 hEpsLeNegPow
    hD hR st
  have hHundredLeX : (100 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : 2 + (cS : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : 16 * (max B 0 + 2) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hExponentLower2 : 6000 ≤ cutBoxAtSix := by
    have : c₄ ≤ c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hXPowLeT : x ^ 6000 ≤ sc.T := (pow_le_pow_right₀ hx1 hExponentLower2).trans hProdCompat.hundred_le_T
  obtain ⟨k1_2, hRootBound, hLogBound⟩ := large_T_root_bounds hHundredLeX hXPowLeT
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hQRealPos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hTY : sc.T ≤ sc.Y := by
    have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hProdCompat.hPowLeH
    have hTLeHT : sc.T ≤ h * sc.T := le_mul_of_one_le_left hTPos.le hOneLeH
    have hOneLeHT : (1 : ℝ) ≤ h * sc.T := hOneLeT.trans hTLeHT
    calc sc.T ≤ h * sc.T := hTLeHT
      _ ≤ (h * sc.T) ^ cutBoxAtSix := le_self_pow₀ hOneLeHT (by omega)
      _ ≤ sc.lo := hProdCompat.lamLower
      _ ≤ sc.Y := scaling_lo_le_Y sc
  have hLogTLeLogY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hTPos hTY
  have hLogXNonneg3 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hOneLeLogX2 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hMaxBNonneg : 0 ≤ max B 0 := le_max_right _ _
  have hLogYUpper : Real.log sc.Y ≤ max B 0 * Real.log x :=
    hProdCompat.hLogBound18.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLogXNonneg3)
  have hLogYNonneg : 0 ≤ Real.log sc.Y := hLogTNonneg.trans hLogTLeLogY
  have hNLeX : (n : ℝ) ≤ x := by
    have h1 : x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hnx.trans h1
  have hrx : (r : ℝ) ≤ x := (Nat.cast_le.mpr hr).trans hNLeX
  have hP := product_log_le_sq hMaxBNonneg (Nat.cast_nonneg cS) hx1 hxc hxb
  have hCSLogTBound : (cS : ℝ) * Real.log sc.T ≤ cS * (max B 0 * Real.log x) :=
    mul_le_mul_of_nonneg_left (hLogTLeLogY.trans hLogYUpper) (Nat.cast_nonneg _)
  have hMaxBMulLogXNonneg : 0 ≤ max B 0 * Real.log x := mul_nonneg hMaxBNonneg hLogXNonneg3
  have hLogSumLeXSq : ((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : ((n : ℝ) + 2) * Real.log sc.Y ≤ (x + 2) * (max B 0 * Real.log x) :=
      mul_le_mul (by linarith) hLogYUpper hLogYNonneg (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + 2 * ((x + 2 + cS) * Real.log x) := by ring
    have h2 : 0 ≤ (x + 2 + cS) * Real.log x := mul_nonneg (by linarith) hLogXNonneg3
    linarith
  have h5 := log_five_le_two
  have hRLogFiveSumLeXSq : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : (r : ℝ) * Real.log 5 ≤ x * 2 :=
      mul_le_mul hrx h5 (Real.log_nonneg (by norm_num)) hx0.le
    have h2 : x * 2 * 1 ≤ x * 2 * Real.log x := mul_le_mul_of_nonneg_left hOneLeLogX2 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + x * 2 * Real.log x +
          2 * ((2 + cS) * Real.log x) := by ring
    have h3 : 0 ≤ (x + 2) * (max B 0 * Real.log x) := mul_nonneg (by linarith) hMaxBMulLogXNonneg
    have h4 : 0 ≤ (2 + cS) * Real.log x := mul_nonneg (by linarith) hLogXNonneg3
    linarith
  have hrn : r ≤ sc'.n := hn' ▸ hr
  have hSupBound2 := hSup r hrn (((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4)
    (by rw [hn', hY', hT']) (by rw [hT'])
  have hShiftedFamily : ∀ α : Fin N × Fin n × Fin M',
      (WeightSystem.indicatorBelow fun k => g α.1 k - α.2.1).withinBounds r 0 (topScaleIndex η) := fun α =>
    truncated_shift_withinBounds (g α.1) α.2.1 r 0 (topScaleIndex η) (hg α.1) (support_lt_topScale hη hGrowth28 α.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT']
    linarith
  · intro α
    have hShiftedInterval : (WeightSystem.indicatorBelow fun k => g α.1 (k + k₀) - α.2.1).withinBounds n (-k₀) (topScaleIndex η - k₀) :=
      truncated_shift_withinBounds (fun k => g α.1 (k + k₀)) α.2.1 n (-k₀) (topScaleIndex η - k₀)
        (fun k => (hg α.1 _).trans hr) (fun k hk => by
          have := support_lt_topScale hη hGrowth28 α.1 (k + k₀) hk
          omega)
    exact boundedStep_decreasing hShiftedInterval h η
  · intro α
    have hQ : NeZero (2 ^ stages) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hCastTwoPowTags : ((2 ^ stages : ℕ) : ℝ) = (2 : ℝ) ^ stages := by push_cast; ring
    have hTwoPowTagsPos : (0 : ℝ) < (2 : ℝ) ^ stages := by positivity
    have hTTenthPos : (0 : ℝ) < sc.T ^ 10 := by positivity
    have hLogTwoPowTagsLower : Real.log q + 10 * Real.log sc.T ≤ Real.log ((2 ^ stages : ℕ) : ℝ) := by
      rw [hCastTwoPowTags]
      have h1 := Real.log_le_log (mul_pos hQRealPos hTTenthPos) hDyadicLower
      rw [Real.log_mul hQRealPos.ne' hTTenthPos.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have hLogTwoPowTagsUpper : Real.log ((2 ^ stages : ℕ) : ℝ) ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
      rw [hCastTwoPowTags]
      have h1 := Real.log_le_log hTwoPowTagsPos hDyadicUpper
      rw [Real.log_mul (by positivity) hTTenthPos.ne', Real.log_mul (by norm_num) hQRealPos.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have hLogPowTwo : Real.log ((2 ^ stages : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨2 ^ stages, hQ, ?_, ?_, ?_⟩
    · rw [hT', hCastTwoPowTags]
      exact hDyadicLower
    · rw [hT']
      exact hLogPowTwo
    · refine (hSupBound2 _ (hShiftedFamily α)).1 (2 ^ stages) ?_ ?_
      · linarith
      · exact hLogPowTwo.trans hLogBound
  · intro α _
    refine (hSupBound2 _ (hShiftedFamily α)).2 q ?_ ?_
    · rw [hT']
      exact hRLogFiveSumLeXSq.trans hqLower
    · linarith

end ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
