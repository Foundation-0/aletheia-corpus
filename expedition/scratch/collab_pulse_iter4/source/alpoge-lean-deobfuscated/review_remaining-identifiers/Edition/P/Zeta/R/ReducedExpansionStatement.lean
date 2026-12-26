/- Reading edition
States and proves that under the scale hypotheses a local product expansion exists for
shifted level profiles indexed by reduced coordinates, with explicit error parameters.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.T.TaggedLevelReindexing
public import P.Zeta.E.ErrorBudgetPowerBounds
public import P.Zeta.C.CoordinateProjectionValuationTransfer
public import P.Zeta.R.RestrictionValuationTransfer
public import P.Zeta.S.ScalingLogarithmComparison

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.ProfileFamilyConstruction ZetaTheory.ProfileFamilyConstruction.TaggedLevelReindexing

def ReducedExpansionStatement : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS cutBoxAtSix : ℕ), c₄ ≤ ce →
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
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧ 0 ≤ ε₁ ∧
        o₁ + (ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T) *
              Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) +
            2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤
          x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (HasLocalProductExpansion w sc' (h * Real.exp (-(k₀ * η))) η
          (fun β : Fin N × Fin r × Fin M' => WeightSystem.indicatorBelow fun k => g β.1 k - β.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

set_option maxHeartbeats 800000 in
theorem reducedExpansion_holds : ReducedExpansionStatement := by
  obtain ⟨cd, hDeduction⟩ := exists_left_projection_transfer
  obtain ⟨cr, hres⟩ := exists_restriction_transfer
  refine ⟨cd + cr + 10000, fun c₄ hc₄ A a₄ ce cS cutBoxAtSix hce hcS B => ⟨100 * (|B| + cd + cr + 100), ?_⟩⟩
  intro x hx η hEtaPos hEtaLe n hn1 hnx w sc sc' h k₀ hLevelSet hk₀ hKBound hn' hT' hY' heBound hScaleSpec hDefect hsup q _ hTwoLe hq3
    r N M' g e₀ stages cF E ρ o ε D R hr1 hr hN hM' he₀ hNM hGrowth28 hg hLogBound28 hDyadicLower hDyadicUpper hENonneg hEBound hRhoSign hStepBound20 hONonneg hInvScaleEq hε0 hEpsLeNegPow
    hD hR st
  rw [← hT'] at hLogBound28 hDyadicLower hDyadicUpper hInvScaleEq
  have hXPowLeT : x ^ cutBoxAtSix ≤ sc'.T := by rw [hT']; exact hLevelSet.hundred_le_T
  have hTGePow12 : (10 : ℝ) ^ 12 ≤ sc'.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hScaleSpec.1
  have hTGeOne : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) hTGePow12
  have hTPos : (0 : ℝ) < sc'.T := lt_of_lt_of_le one_pos hTGeOne
  have hK0EtaNonneg : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) hEtaPos.le
  have hExpLeOne : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hOneLeHExp : 1 ≤ h * Real.exp (-(k₀ * η)) := le_trans (one_le_pow₀ hTGeOne) hDefect.hPowLeH
  have hHExpLeH : h * Real.exp (-(k₀ * η)) ≤ h := by
    have hHPos : 0 < h := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith [Real.exp_pos (-(k₀ * η))]
    calc h * Real.exp (-(k₀ * η)) ≤ h * 1 := mul_le_mul_of_nonneg_left hExpLeOne hHPos.le
      _ = h := mul_one h
  generalize hH : h * Real.exp (-(k₀ * η)) = H at st hDefect hsup hD hHExpLeH hOneLeHExp
  have hB0 := abs_nonneg B
  have hCdNonneg : (0 : ℝ) ≤ cd := Nat.cast_nonneg _
  have hCrNonneg : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hx0 : 10000 + 100 * |B| + 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hHundredPow : ∀ k : ℕ, 100 * x ^ k ≤ x ^ k * x := fun k => by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ x by linarith) (pow_nonneg hxpos.le k)
    linarith
  have hBTermLe : 100 * |B| ≤ x := by linarith
  have hHundredLeX : 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hXPowLeT2 : x ^ c₄ ≤ sc'.T := hDefect.hundred_le_T
  have hHT : sc'.T ^ c₄ ≤ H := hDefect.hPowLeH
  have hSpecBound := ZetaTheory.DefectVanishesOn.mul_log_hT_le_mul_log_x hDefect hxpos
  have hOneLeC4 : (1 : ℝ) ≤ c₄ := by exact_mod_cast (by omega : 1 ≤ c₄)
  have hLogXLeX : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have hLogXNonneg5 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hTLeHT : sc'.T ≤ H * sc'.T := le_mul_of_one_le_left hTPos.le hOneLeHExp
  have hOneLeHT : 1 ≤ H * sc'.T := hTGeOne.trans hTLeHT
  have hLogHTNonneg4 : 0 ≤ Real.log (H * sc'.T) := Real.log_nonneg hOneLeHT
  have hBLogLe : B * Real.log x ≤ |B| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) hLogXNonneg5).trans (mul_le_mul_of_nonneg_left hLogXLeX hB0)
  have hLogHTLe : Real.log (H * sc'.T) ≤ |B| * x := by
    have := mul_le_mul_of_nonneg_right hOneLeC4 hLogHTNonneg4
    linarith
  have hLogTNonneg3 : 0 ≤ Real.log sc'.T := Real.log_nonneg hTGeOne
  have hLogTLe : Real.log sc'.T ≤ |B| * x := (Real.log_le_log hTPos hTLeHT).trans hLogHTLe
  have hThirtyBX : 30 * (|B| * x) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 30 * |B| ≤ x by linarith) hxpos.le
    linarith
  have hT14LeH : sc'.T ^ 14 ≤ H := le_trans (pow_le_pow_right₀ hTGeOne (show 14 ≤ c₄ by omega)) hHT
  have hCeilSumLe : 10000 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) ≤ cutBoxAtSix := le_trans (Nat.mul_le_mul (by omega) (by omega)) hcS
  have hu : x ^ (10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1)) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have := pow_le_rpow_inv_of_pow_mul_le hx1 hTPos _ 1000 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) * 1000 ≤ cutBoxAtSix by omega)) hXPowLeT)
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = 1 / 1000 by norm_num] at this
  have hw : x ^ (⌈A⌉₊ + ⌈a₄⌉₊ + 6) ≤ sc'.T ^ (1 / 243 : ℝ) := by
    have := pow_le_rpow_inv_of_pow_mul_le hx1 hTPos _ 243 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show (⌈A⌉₊ + ⌈a₄⌉₊ + 6) * 243 ≤ cutBoxAtSix by omega)) hXPowLeT)
    rwa [show ((243 : ℕ) : ℝ)⁻¹ = 1 / 243 by norm_num] at this
  have hXPowGeOne : (1 : ℝ) ≤ x ^ ⌈a₄⌉₊ := one_le_pow₀ hx1
  have hua : x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    rw [← pow_add, ← pow_add]
    exact le_trans (pow_le_pow_right₀ hx1 (show ⌈a₄⌉₊ + ⌈a₄⌉₊ + 9 ≤ 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) by omega)) hu
  have hSqGeOne : 1 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ := one_le_mul_of_one_le_of_one_le hXPowGeOne hXPowGeOne
  have hX9Le : x ^ 9 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 := le_mul_of_one_le_left (by positivity) hSqGeOne
  have hu0 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := by positivity
  have hTRootLe : 3 * sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := three_root_le_self hTPos (by
    linarith [hHundredPow 1, hHundredPow 2, pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num)])
  have hOneLeNM : (1 : ℝ) ≤ ((N * M' : ℕ) : ℝ) := by exact_mod_cast (by simpa using Nat.mul_le_mul hN hM' : 1 ≤ N * M')
  have hRpowLeCeil : x ^ a₄ ≤ x ^ ⌈a₄⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a₄)
  have hX1 : (1 : ℝ) ≤ x ^ a₄ := hOneLeNM.trans hNM
  have hNLeX : (n : ℝ) ≤ x :=
    hnx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans (Real.rpow_one x).le)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hRGeOne : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hNGeOne : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hCardEq : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardREq : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * r := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardNEq : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcF : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) ≤ ((N * M' : ℕ) : ℝ) * n := by
    have h1 : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    have h2 : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hCardLe : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ a₄ * (2 * x) := by
    rw [hCardEq]
    exact mul_le_mul hNM (by linarith) (by positivity) (by positivity)
  have hCardLeCeil : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ ⌈a₄⌉₊ * (2 * x) :=
    hCardLe.trans (mul_le_mul_of_nonneg_right hRpowLeCeil (by positivity))
  have hCardRLe : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := by
    rw [hCardEq, hCardREq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hCardLeXPow : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ x ^ a₄ * x := by
    rw [hCardREq]
    exact mul_le_mul hNM (hrn.trans hNLeX) (by positivity) (by positivity)
  have hCardRGeOne : (1 : ℝ) ≤ Fintype.card (Fin N × Fin r × Fin M') := by
    rw [hCardREq]
    exact one_le_mul_of_one_le_of_one_le hOneLeNM hRGeOne
  have hCardNGeOne : (1 : ℝ) ≤ Fintype.card (Fin N × Fin n × Fin M') := by
    rw [hCardNEq]
    exact one_le_mul_of_one_le_of_one_le hOneLeNM hNGeOne
  have hCardNLe : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ≤ x ^ ⌈a₄⌉₊ * x := by
    rw [hCardNEq]
    exact mul_le_mul (hNM.trans hRpowLeCeil) hNLeX (by positivity) (by positivity)
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLog2LtOne : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hLogFiveNonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hLogFive2 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hLogLeScale : Real.log q + 10 * Real.log sc'.T ≤ (stages : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) hDyadicLower
    rw [Real.log_mul hQPos.ne' (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hScaleLe : (stages : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc'.T := by
    have := Real.log_le_log (by positivity) hDyadicUpper
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hQPos.ne', Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  push_cast at hLogBound28
  have hCfLogNonneg : 0 ≤ (cF : ℝ) * Real.log sc'.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg3
  have hE0Nonneg : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have hE0Log : (e₀ : ℝ) * Real.log 2 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left hLog2LtOne.le hE0Nonneg
    linarith
  have hRLogLe2 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ (e₀ : ℝ) * Real.log 2 := by linarith
  have hRLogLe : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ x ^ 2 := hRLogLe2.trans hE0Log
  have hCSLogT : (cS : ℝ) * Real.log sc'.T ≤ x ^ 2 := by
    have : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) hLogFiveNonneg
    linarith
  have hlm : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (dyadicModulus r (plateauExponents e₀ stages) α) =
      ((plateauExponents e₀ stages α.2 : ℕ) : ℝ) * Real.log 2 := by
    intro α
    unfold dyadicModulus
    push_cast
    exact Real.log_pow _ _
  have hStep2 := hHundredPow 2
  have hx12 := hHundredPow 1
  have hStep3 := hHundredPow 3
  have hLogLeCube : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (dyadicModulus r (plateauExponents e₀ stages) α) ≤ 2 * x ^ 3 := by
    intro α
    rw [hlm]
    unfold plateauExponents
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hLowerAll : ∀ α : (Fin N × Fin M') × Fin (r + 1),
      (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log (dyadicModulus r (plateauExponents e₀ stages) α) := by
    intro α
    rw [hlm]
    unfold plateauExponents
    split_ifs
    · exact hRLogLe2
    · linarith
  have hqz : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (dyadicModulus r (plateauExponents e₀ stages) α) ≤ x ^ 4 :=
    fun α => (hLogLeCube α).trans (by linarith [pow_nonneg hxpos.le 3])
  have hX4GeOne : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
  have hLogYLe : max (Real.log sc'.Y) 0 ≤ |B| * x := max_le (hDefect.hLogBound18.trans hBLogLe) (by positivity)
  have hNLogYLe : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ x ^ 3 := by
    have h1 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ (3 * x) * (|B| * x) :=
      mul_le_mul (by linarith) hLogYLe (le_max_right _ _) (by positivity)
    have h2 : 3 * |B| * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : ((sc'.n : ℝ) + 2) * Real.log sc'.Y + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    rw [hn']
    have h1 : ((n : ℝ) + 2) * Real.log sc'.Y ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) hLogFiveNonneg
    linarith
  have hXCubeLe : 100 * x ^ 3 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [hHundredPow 4, hHundredPow 5, hHundredPow 6, hHundredPow 7, hHundredPow 8, pow_nonneg hxpos.le 3, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6,
      pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have hX2LeT : x ^ 2 ≤ sc'.T := by linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hUT : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T / 4 := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hsupp := hsup r (by omega) (((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
    cS * Real.log sc'.T) (sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T) hlo hUT
  have hELeInv : ∀ c : ℕ, c ≤ ce → sc'.e ≤ (sc'.T ^ c)⁻¹ := fun c hc => by
    rw [heBound, ← hT']
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hTGeOne hc)
  have hed : sc'.e ≤ (sc'.T ^ cd)⁻¹ := hELeInv cd (by omega)
  have hELeCr : sc'.e ≤ (sc'.T ^ cr)⁻¹ := hELeInv cr (by omega)
  have hValidAll : ∀ α : (Fin N × Fin M') × Fin (r + 1), (shiftedWeightSystem r (fun α : Fin N × Fin M' => g α.1) α).withinBounds r 0 (topScaleIndex η) :=
    shiftedWeight_withinBounds hEtaPos (fun ℓ k hk => hGrowth28 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k)
  have hCardX4Le2 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ 2 * x ^ ⌈a₄⌉₊ * x ^ 5 := by
    have := mul_le_mul_of_nonneg_right hCardLeCeil (by positivity : (0 : ℝ) ≤ x ^ 4)
    linarith
  have hPowFiveNine : 2 * x ^ 5 ≤ x ^ 9 := by
    linarith [hHundredPow 5, hHundredPow 6, hHundredPow 7, hHundredPow 8, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have hXPowLe4 : x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hua
    have := mul_le_mul_of_nonneg_right hXPowGeOne (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ 9)
    linarith
  have hcz : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine hCardX4Le2.trans (le_trans ?_ hXPowLe4)
    have := mul_le_mul_of_nonneg_left hPowFiveNine (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have hRpowLeT : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by linarith
  have hCardX4Le : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T := hcz.trans hRpowLeT
  have hCardRX4Le : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hCardRLe (by positivity)) hcz
  have hCardTripleX4Le : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T := hCardRX4Le.trans hRpowLeT
  have hApproxSpec : ApproxRegime ((H * sc'.T) ^ 2) sc'.T (1 / sc'.T) :=
    approxRegime_of_large_scales hTGePow12 (le_trans (pow_le_pow_right₀ hTGeOne (show 3 ≤ c₄ by omega)) hHT)
      (le_trans (pow_le_pow_right₀ hOneLeHT (show 280 ≤ c₄ by omega)) hDefect.lambdaLe)
  have hRhoLeRoot : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := hCardRGeOne.trans hCardRLe
    have h1 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤
        x ^ ⌈a₄⌉₊ * (x ^ ⌈a₄⌉₊ * (2 * x)) :=
      mul_le_mul (hStepBound20.trans hRpowLeCeil) ((hsq _ hs1).trans hCardLeCeil) (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans (le_trans ?_ hua)
    have h2 : 2 * x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 9)
      linarith [hHundredPow 1]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊)
    linarith
  have hRhoLeHalf : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T / 2 := by linarith
  have hRhoSumLe : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) + 1 / sc'.T ≤ sc'.T / 2 := by
    have : 1 / sc'.T ≤ 1 := (div_le_one hTPos).mpr hTGeOne
    linarith
  have hHNonneg : (0 : ℝ) ≤ H := by linarith
  have hScaleLog : ∀ s : ℕ, ((plateauExponents e₀ stages s : ℕ) : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    intro s
    unfold plateauExponents
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hFnLeHT : stageDegreeBound2 H η r (fun α : Fin N × Fin M' => g α.1) (plateauExponents e₀ stages) E ≤ H * sc'.T := by
    refine (weighted_sum_le_card_mul_bound (Λ := Fin N × Fin M') hHNonneg hEtaPos hEtaLe (fun α : Fin N × Fin M' => g α.1) (fun ℓ k => hg ℓ.1 k) (plateauExponents e₀ stages) E (2 * x ^ 3) hScaleLog).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hHNonneg
    have hRNCube := mul_le_mul_of_nonneg_right (hrn.trans hNLeX) (pow_nonneg hxpos.le 3)
    have hSum7 : 3 * (r : ℝ) * (2 * x ^ 3) + E ≤ 7 * x ^ 6 := by
      linarith [hHundredPow 4, hHundredPow 5, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5]
    have hc1 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * (3 * (r : ℝ) * (2 * x ^ 3) + E) ≤
        (x ^ ⌈a₄⌉₊ * (2 * x)) * (7 * x ^ 6) :=
      mul_le_mul hCardLeCeil hSum7 (by positivity) (by positivity)
    have h7 : 14 * x ^ 7 ≤ x ^ 9 := by
      linarith [hHundredPow 7, hHundredPow 8, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
    have hMulCeil := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have hHTLarge2 : 2 * 10 ^ 10 ≤ H * sc'.T := le_trans (by norm_num) (hTGePow12.trans hTLeHT)
  have hTwoHTLe : 2 * (H * sc'.T) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hHTLarge2 (by linarith : (0 : ℝ) ≤ H * sc'.T)
    linarith
  have hFnLeSq : stageDegreeBound2 H η r (fun α : Fin N × Fin M' => g α.1) (plateauExponents e₀ stages) E ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have hLogHTSq : Real.log ((H * sc'.T) ^ 2) ≤ x ^ 2 := by
    rw [Real.log_pow]
    push_cast
    linarith
  have hT7LeH : sc'.T ^ 7 ≤ H := le_trans (pow_le_pow_right₀ hTGeOne (show 7 ≤ 14 by norm_num)) hT14LeH
  have hT6Log : sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ sc'.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (hLogHTSq.trans hX2LeT) (by positivity : (0 : ℝ) ≤ sc'.T ^ 6)
    linarith
  have hT7LeHT : sc'.T ^ 7 ≤ H * sc'.T := hT7LeH.trans (le_mul_of_one_le_right hHNonneg hTGeOne)
  have hFnSum : stageDegreeBound2 H η r (fun α : Fin N × Fin M' => g α.1) (plateauExponents e₀ stages) E +
      sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have hLogQAll : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (dyadicModulus r (plateauExponents e₀ stages) α) + 30 * Real.log sc'.T ≤
      sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    have := hLogLeCube α
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc : ∀ c : ℕ, (c : ℝ) ≤ cd + cr → ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
      cS * Real.log sc'.T + (c + 30) * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun c hc => by
    have h1 : ((c : ℝ) + 30) * Real.log sc'.T ≤ x * (|B| * x) :=
      mul_le_mul (by linarith) hLogTLe hLogTNonneg3 (by linarith)
    have h2 : |B| * x * x ≤ x * x * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : |B| ≤ x) (by positivity : (0 : ℝ) ≤ x * x)
      linarith
    have h3 : (r : ℝ) * Real.log 5 ≤ x * 4 := mul_le_mul (hrn.trans hNLeX) hLogFive2 hLogFiveNonneg (by linarith)
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hLocCd := hloc cd (by linarith)
  have hLocCr := hloc cr (by linarith)
  have hRLogLe3 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    have : 0 ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have hRootLogLe : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hpos : 0 < Fintype.card (Fin N × Fin r × Fin M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hN (Nat.mul_pos hr1 hM')
  obtain ⟨s1, -, -⟩ := hDeduction (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := topScaleIndex η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (deltaR := 1 / sc'.T) (tagLevelEquiv N r M') hScaleSpec hed hsupp hValidAll
    hLowerAll hqz hX4GeOne hcz hApproxSpec hRhoLeHalf hCardX4Le hFnLeSq hLogQAll hLocCd hRLogLe3 hRootLogLe hpos st
  have hRLogLeLogQ : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log q := hRLogLe.trans hTwoLe
  have hQT4Le : ∀ a : Fin N × Fin r × Fin M', (q : ℝ) * sc'.T ^ 4 ≤
      (dyadicModulus r (plateauExponents e₀ stages) (tagLevelEquiv N r M' (Sum.inl a)) : ℝ) := by
    intro a
    rw [dyadicModulus_inl]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hTGeOne (by norm_num)) (Nat.cast_nonneg _)) hDyadicLower
  have hCardPos : 1 ≤ Fintype.card (Fin N × Fin r × Fin M') := hpos
  obtain ⟨s2, -, -⟩ := hres (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := topScaleIndex η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (deltaR := 1 / sc'.T) (fun _ => q) hScaleSpec hELeCr hsupp
    (fun a => hValidAll _) (fun a => hLowerAll _) (fun a => hqz _) hX4GeOne hCardRX4Le hApproxSpec hRhoSumLe hCardTripleX4Le hFnSum (fun a => hLogQAll _) hLocCr hRLogLe3
    hRootLogLe hQT4Le (fun _ => hRLogLeLogQ) hCardPos s1
  have hFunEq : (fun a : Fin N × Fin r × Fin M' =>
      shiftedWeightSystem r (fun α : Fin N × Fin M' => g α.1) (tagLevelEquiv N r M' (Sum.inl a))) =
      fun β : Fin N × Fin r × Fin M' => WeightSystem.indicatorBelow fun k => g β.1 k - β.2.1 :=
    funext fun a => shiftedWeight_inl g a
  rw [hFunEq] at s2
  have hO1Nonneg : 0 ≤ o₁ sc' := by unfold o₁ PrimePowerApproximation.lowDigitSum; positivity
  refine ⟨_, _, _, _, ?_, ?_, add_nonneg (add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) hO1Nonneg) hO1Nonneg, ?_, ⟨s2⟩⟩
  ·
    have h3 : 3 * sc'.T ^ 7 ≤ sc'.T ^ 14 := by
      have := pow_le_pow_right₀ hTGeOne (by norm_num : 8 ≤ 14)
      have hT3Mul := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ sc'.T by linarith) (pow_nonneg hTPos.le 7)
      linarith
    linarith
  ·
    exact error_terms_le_power (by linarith) hBTermLe hTGeOne hX1 hStepBound20 (hCardRGeOne.trans hCardRLe) hCardLe hCardRGeOne hCardLeXPow hLogTNonneg3 hLogTLe hR
  ·
    have hcc : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 4 * Fintype.card (Fin N × Fin r × Fin M') := by
      rw [hCardEq, hCardREq]
      have := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 4 * r by linarith)
        (by positivity : (0 : ℝ) ≤ ((N * M' : ℕ) : ℝ))
      linarith
    exact combined_error_le_of_root_scale ⌈A⌉₊ ⌈a₄⌉₊ (by linarith) hTGeOne hw hε0 hEpsLeNegPow (Nat.le_ceil A) hInvScaleEq (by unfold o₁ PrimePowerApproximation.lowDigitSum; rfl) hCardNGeOne hCardNLe
      (hcF.trans hCardNEq.symm.le) (by linarith) hcc

end ZetaTheory.ProfileFamilyConstruction.LocalExpansionStep2
