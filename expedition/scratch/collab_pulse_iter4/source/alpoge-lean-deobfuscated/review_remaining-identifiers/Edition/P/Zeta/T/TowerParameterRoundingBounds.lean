/- Reading edition
Establishes monotonicity of the approximation conditions and controls rounding errors for
inverse powers, binary logarithms, and logarithmic grid endpoints.
-/

module
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem approximation_bounds_mono {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {f : Λ → ℤ → ℕ} {e : ℕ → ℕ} {E ρ o ε lo U δ E' ρ' o' ε' U' δ' : ℝ} (hh : 0 ≤ h) (hE : E ≤ E')
    (hρ : ρ ≤ ρ') (ho : o ≤ o') (hε : ε ≤ ε') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hL : stageDominates w sc h η m f e E ρ o ε lo U δ) : stageDominates w sc h η m f e E' ρ' o' ε' lo U' δ' := by
  obtain ⟨S, hS⟩ := hL
  have hD : stageDegreeBound2 h η m f e E ≤ stageDegreeBound2 h η m f e E' := by
    unfold stageDegreeBound2
    have : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E' :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    linarith
  have hR : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ ρ' * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) :=
    mul_le_mul_of_nonneg_right hρ (Real.sqrt_nonneg _)
  obtain ⟨S', hy⟩ := HasLocalProductExpansion.mono hD hR ho hε S
  refine ⟨S', ?_⟩
  rw [hy]
  exact dominance_mono_upper_error hU hδ hS

theorem exists_threshold_le_and_le_rpow {ϑ : ℝ} (hTheta13 : 0 < ϑ) (X Y : ℝ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → X ≤ x ∧ Y ≤ x ^ ϑ := by
  refine ⟨max X (max 1 ((max Y 1) ^ ϑ⁻¹)), fun x hx => ⟨le_trans (le_max_left _ _) hx, ?_⟩⟩
  have hMaxYNonneg : (0 : ℝ) ≤ max Y 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (max Y 1) ^ ϑ⁻¹ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h0 : 0 ≤ (max Y 1) ^ ϑ⁻¹ := Real.rpow_nonneg hMaxYNonneg _
  calc Y ≤ max Y 1 := le_max_left _ _
    _ = ((max Y 1) ^ ϑ⁻¹) ^ ϑ := (Real.rpow_inv_rpow hMaxYNonneg hTheta13.ne').symm
    _ ≤ x ^ ϑ := Real.rpow_le_rpow h0 h1 hTheta13.le

theorem ceil_inv_neg_rpow_sq_bounds {n : ℕ} {expo2 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ expo2) :
    1 ≤ ⌈((n : ℝ) ^ (-expo2))⁻¹ ^ 2⌉₊ ∧ (⌈((n : ℝ) ^ (-expo2))⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (2 * expo2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnNonneg : (0 : ℝ) ≤ n := by linarith
  have he : ((n : ℝ) ^ (-expo2))⁻¹ ^ 2 = (n : ℝ) ^ (2 * expo2) := by
    rw [Real.rpow_neg hnNonneg, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hnNonneg]
    congr 1; push_cast; ring
  have hOneLeNPow : (1 : ℝ) ≤ (n : ℝ) ^ (2 * expo2) := Real.one_le_rpow hn1 (by positivity)
  rw [he]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne', ?_⟩
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) ^ (2 * expo2) by linarith)
  linarith

theorem pow_two_clog_bounds {n P : ℕ} (hn : 2 ≤ n) (hP : 1 ≤ P) :
    (n : ℝ) ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) ∧ (2 : ℝ) ^ Nat.clog 2 (n ^ P) ≤ 2 * (n : ℝ) ^ P := by
  have h1 : n ^ P ≤ 2 ^ Nat.clog 2 (n ^ P) := Nat.le_pow_clog (by norm_num) _
  have hOneLtNPow : 1 < n ^ P := Nat.one_lt_pow (by omega) (by omega)
  have h2 : 2 ^ (Nat.clog 2 (n ^ P)).pred < n ^ P := Nat.pow_pred_clog_lt_self (by norm_num) hOneLtNPow
  have hc : 0 < Nat.clog 2 (n ^ P) := Nat.clog_pos (by norm_num) hOneLtNPow
  have h3 : 2 ^ Nat.clog 2 (n ^ P) ≤ 2 * n ^ P := by
    have e : 2 ^ Nat.clog 2 (n ^ P) = 2 * 2 ^ (Nat.clog 2 (n ^ P)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    rw [e]
    exact Nat.mul_le_mul_left 2 h2.le
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h3

theorem floor_log_grid_exp_bounds {n : ℕ} {expo2 η : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ expo2) (hη : 0 < η) (hEtaLe : η ≤ 1) :
    ⌊Real.log ((n : ℝ) ^ (-expo2)) / η⌋ ≤ 0 ∧
      Real.exp (-(((⌊Real.log ((n : ℝ) ^ (-expo2)) / η⌋ : ℤ) : ℝ) * η)) ≤ Real.exp 1 * (n : ℝ) ^ expo2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnNonneg : (0 : ℝ) < n := by linarith
  have hl : Real.log ((n : ℝ) ^ (-expo2)) = -(expo2 * Real.log n) := by
    rw [Real.log_rpow hnNonneg]; ring
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [hl]
  constructor
  · apply Int.floor_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hη.le
  · have hf := Int.lt_floor_add_one (-(expo2 * Real.log n) / η)
    have h1 : -((⌊-(expo2 * Real.log n) / η⌋ : ℝ) * η) < expo2 * Real.log n + η := by
      have := mul_lt_mul_of_pos_right hf hη
      rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
      linarith
    calc Real.exp (-((⌊-(expo2 * Real.log n) / η⌋ : ℝ) * η)) ≤ Real.exp (expo2 * Real.log n + 1) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * (n : ℝ) ^ expo2 := by
          rw [Real.exp_add, Real.rpow_def_of_pos hnNonneg, mul_comm (Real.log _) expo2]; ring

theorem height_and_scale_bounds {K C' : ℝ} {n : ℕ} (hK : 1 ≤ K) (hC' : 0 < C') (hn : 1 ≤ n) (hL : 1 ≤ Real.log n) :
    K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n) ≤
        max 6 (K * (2 * C' + 1)) * n ^ 2 * Real.log n ∧
      ((6 * n : ℕ) : ℝ) ≤ max 6 (K * (2 * C' + 1)) * n * Real.log n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : K * (2 * C' + 1) ≤ max 6 (K * (2 * C' + 1)) := le_max_right _ _
  have hSixLeMax : (6 : ℝ) ≤ max 6 (K * (2 * C' + 1)) := le_max_left _ _
  have h0 : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (by linarith)
  have hNLeSqMulLog : (n : ℝ) ≤ n ^ 2 * Real.log n := by nlinarith
  constructor
  · calc K * (C' * (n : ℝ) ^ 2 * Real.log n + n * (C' * n * Real.log n) + n)
          = K * (2 * C') * (n ^ 2 * Real.log n) + K * n := by ring
      _ ≤ K * (2 * C') * (n ^ 2 * Real.log n) + K * (n ^ 2 * Real.log n) := by nlinarith
      _ = K * (2 * C' + 1) * (n ^ 2 * Real.log n) := by ring
      _ ≤ max 6 (K * (2 * C' + 1)) * (n ^ 2 * Real.log n) := mul_le_mul_of_nonneg_right hm1 h0
      _ = _ := by ring
  · push_cast
    have hSixNLeSixNMulLog : (6 : ℝ) * n ≤ 6 * n * Real.log n := by nlinarith
    have h7 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (by linarith) (by linarith)
    nlinarith

end ZetaTheory.SieveParams.towerOutputBound.PowerEstimates4
