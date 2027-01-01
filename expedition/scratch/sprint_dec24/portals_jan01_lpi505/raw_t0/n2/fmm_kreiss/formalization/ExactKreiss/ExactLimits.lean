import ExactKreiss.Base
import ExactKreiss.KEqOne
import ExactKreiss.UpperBound
import ExactKreiss.JoinedShift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Sections 1, 6, and 7: Exact Limit Theorem, Corollary 4, Endpoint & Asymptotics

Formalizes:
1. Genuine definitions of `M₂ N K` (finite-dimensional `N × N` Kreiss supremum) and
   `M_pow n K` (power-index Kreiss supremum over all complex Hilbert spaces), with explicit
   `BddAbove` and `Nonempty` proofs.
2. **Exact Limit Theorem (Section 1):**
   - `tendsto_log_M2_div_log`: `log (M₂ N K) / log N → bVal K` as `N → ∞` for every `K > 1`.
   - `tendsto_log_M_pow_div_log`: `log (M_pow n K) / log (n + 1) → bVal K` as `n → ∞` for every `K > 1`.
3. **Corollary 4 (Section 6):**
   - `weightedShift_exact_kreissConst`: `weightedShift b` has exact Kreiss constant
     `K = (2 - b) / (2 √(1 - b))` (`HasKreissBound (weightedShift b) K` and
     `∀ K' < K, ¬ HasKreissBound (weightedShift b) K'`).
   - `sharp_critical_sampling_exponent`: no uniform `ℓ^q` resolvent sampling bound (5) holds
     for `2 ≤ q < 2 * DVal K ^ 2`.
4. **Section 7 Endpoint & Asymptotics:**
   - `M2_k_eq_one_eq_two`: `M₂ N 1 = 2` for all `N ≥ 2`, hence `tendsto_log_M2_k_eq_one` (`β(1) = 0`).
   - `no_inv_K_gap_large_K`: no `c > 0` gives `M₂ N K = O_K(N^(1 - c / K))` for all large `K`.
-/

noncomputable section

namespace ExactKreiss

open Real Complex Filter Topology

section SupremumDefinitions

/-- Genuine finite-dimensional Kreiss power supremum `M₂(N, K)` on `EuclideanSpace ℂ (Fin N)`. -/
def M₂ (N : ℕ) (K : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : ℕ),
    HasKreissBound T K ∧ r = ‖T ^ n‖}

/-- Genuine Hilbert-space power-index Kreiss supremum `sup_{H, K(T) ≤ K} ‖T ^ n‖`. -/
def M_pow (n : ℕ) (K : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (T : H →L[ℂ] H), HasKreissBound T K ∧ r = ‖T ^ n‖}

theorem M2_nonempty (N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    {r : ℝ | ∃ (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : ℕ),
      HasKreissBound T K ∧ r = ‖T ^ n‖}.Nonempty :=
  ⟨‖(0 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) ^ 0‖, 0, 0,
    hasKreissBound_zero hK, rfl⟩

theorem M2_bddAbove {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK1 : 1 < K) :
    BddAbove {r : ℝ | ∃ (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : ℕ),
      HasKreissBound T K ∧ r = ‖T ^ n‖} := by
  refine ⟨C_upper K * (N : ℝ) ^ (bVal K) * (1 + Real.log (N : ℝ)) ^ (3 - bVal K), ?_⟩
  rintro r ⟨T, n, hT, rfl⟩
  exact upper_bound_fin_dim hK1 hN hT n

theorem M2_le_upper {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK1 : 1 < K) :
    M₂ N K ≤ C_upper K * (N : ℝ) ^ (bVal K) * (1 + Real.log (N : ℝ)) ^ (3 - bVal K) := by
  refine csSup_le (M2_nonempty N hK1.le) ?_
  rintro r ⟨T, n, hT, rfl⟩
  exact upper_bound_fin_dim hK1 hN hT n

theorem M2_ge_of_op {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK1 : 1 < K)
    {T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)}
    (hT : HasKreissBound T K) (n : ℕ) :
    ‖T ^ n‖ ≤ M₂ N K :=
  le_csSup (M2_bddAbove hN hK1) ⟨T, n, hT, rfl⟩

theorem M2_ge_lower {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK1 : 1 < K) :
    Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K) ≤ M₂ N K := by
  obtain ⟨T, _, hT, hlow⟩ := exists_nilpotent_lower_bound hK1 hN
  exact hlow.trans (M2_ge_of_op hN hK1 hT (N - 1))

theorem M_pow_nonempty (n : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    {r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (T : H →L[ℂ] H), HasKreissBound T K ∧ r = ‖T ^ n‖}.Nonempty :=
  ⟨‖(0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1)) ^ n‖,
    EuclideanSpace ℂ (Fin 1), inferInstance, inferInstance, inferInstance,
    0, hasKreissBound_zero hK, rfl⟩

theorem M_pow_bddAbove (n : ℕ) {K : ℝ} (hK1 : 1 < K) :
    BddAbove {r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (T : H →L[ℂ] H), HasKreissBound T K ∧ r = ‖T ^ n‖} := by
  refine ⟨C_upper K * ((n : ℝ) + 1) ^ (bVal K) * (1 + Real.log ((n : ℝ) + 1)) ^ (3 - bVal K), ?_⟩
  rintro r ⟨H, _, _, _, T, hT, rfl⟩
  exact upper_bound_power_index hK1 hT n

theorem M_pow_le_upper (n : ℕ) {K : ℝ} (hK1 : 1 < K) :
    M_pow n K ≤ C_upper K * ((n : ℝ) + 1) ^ (bVal K) *
      (1 + Real.log ((n : ℝ) + 1)) ^ (3 - bVal K) := by
  refine csSup_le (M_pow_nonempty n hK1.le) ?_
  rintro r ⟨H, _, _, _, T, hT, rfl⟩
  exact upper_bound_power_index hK1 hT n

theorem M_pow_ge_lower (n : ℕ) {K : ℝ} (hK1 : 1 < K) :
    Real.exp (-5 * K) * (((n : ℝ) + 1) / 4) ^ (bVal K) ≤ M_pow n K := by
  obtain ⟨T, _, hT, hlow⟩ := exists_nilpotent_lower_bound hK1 (Nat.succ_pos n)
  have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
  rw [hsub, Nat.cast_succ] at hlow
  exact hlow.trans (le_csSup (M_pow_bddAbove n hK1)
    ⟨EuclideanSpace ℂ (Fin (n + 1)), inferInstance, inferInstance, inferInstance, T, hT, rfl⟩)

end SupremumDefinitions

section AsymptoticHelpers

/-- Helper: `log x → ∞` as `x → ∞` implies `c / log x → 0` for any constant `c`. -/
private theorem tendsto_const_div_log_atTop (c : ℝ) :
    Tendsto (fun x : ℝ => c / Real.log x) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa [div_eq_mul_inv] using tendsto_const_nhds (x := c).mul hinv

/-- Elementary bound: `log (1 + y) ≤ 2 * √(1 + y)` for `y ≥ 0`. -/
private theorem log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) :
    Real.log (1 + y) ≤ 2 * Real.sqrt (1 + y) := by
  have hpos : 0 < Real.sqrt (1 + y) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + y) ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hlog : Real.log (1 + y) = 2 * Real.log (Real.sqrt (1 + y)) := by
    rw [← hsq, Real.log_pow]; norm_num
  have hle : Real.log (Real.sqrt (1 + y)) ≤ Real.sqrt (1 + y) - 1 :=
    Real.log_le_sub_one_of_pos hpos
  linarith

/-- Helper: `log (1 + log x) / log x → 0` as `x → ∞`. -/
private theorem tendsto_log_one_add_log_div_log :
    Tendsto (fun x : ℝ => Real.log (1 + Real.log x) / Real.log x) atTop (𝓝 0) := by
  have hbound : ∀ᶠ x : ℝ in atTop,
      0 ≤ Real.log (1 + Real.log x) / Real.log x ∧
      Real.log (1 + Real.log x) / Real.log x ≤
        2 * Real.sqrt ((Real.log x)⁻¹ ^ 2 + (Real.log x)⁻¹) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hlog_pos.le, ?_⟩
    have h1 := log_one_add_le_two_sqrt hlog_pos.le
    have h2 : 2 * Real.sqrt (1 + Real.log x) / Real.log x =
        2 * Real.sqrt ((Real.log x)⁻¹ ^ 2 + (Real.log x)⁻¹) := by
      rw [mul_div_assoc]
      congr 1
      rw [show (Real.log x)⁻¹ ^ 2 + (Real.log x)⁻¹ = (1 + Real.log x) / Real.log x ^ 2 by
            field_simp [hlog_pos.ne'],
        Real.sqrt_div (by positivity), Real.sqrt_sq hlog_pos.le]
    calc
      Real.log (1 + Real.log x) / Real.log x ≤ 2 * Real.sqrt (1 + Real.log x) / Real.log x :=
        div_le_div_of_nonneg_right h1 hlog_pos.le
      _ = 2 * Real.sqrt ((Real.log x)⁻¹ ^ 2 + (Real.log x)⁻¹) := h2
  have hupper : Tendsto (fun x : ℝ => 2 * Real.sqrt ((Real.log x)⁻¹ ^ 2 + (Real.log x)⁻¹))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hsum : Tendsto (fun x : ℝ => (Real.log x)⁻¹ ^ 2 + (Real.log x)⁻¹) atTop (𝓝 0) := by
      simpa using (hinv.pow 2).add hinv
    have hrt : Tendsto (fun x : ℝ => Real.sqrt ((Real.log x)⁻¹ ^ 2 + (Real.log x)⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsum
    simpa using tendsto_const_nhds (x := (2 : ℝ)).mul hrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

/-- Helper: `log (c * (x / 4)^β) / log x → β` as `x → ∞` for `c > 0`. -/
private theorem tendsto_log_lower_form {c β : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.log (c * (x / 4) ^ β) / Real.log x) atTop (𝓝 β) := by
  have heq : ∀ᶠ x : ℝ in atTop,
      Real.log (c * (x / 4) ^ β) / Real.log x =
        (Real.log c - β * Real.log 4) / Real.log x + β := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (by positivity) β).ne',
      Real.log_rpow (by positivity), Real.log_div hx_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
    field_simp [hlog_pos.ne']
    ring
  rw [tendsto_congr' heq]
  simpa using (tendsto_const_div_log_atTop (Real.log c - β * Real.log 4)).add tendsto_const_nhds

/-- Helper: `log (C * x^β * (1 + log x)^α) / log x → β` as `x → ∞` for `C > 0`. -/
private theorem tendsto_log_upper_form {C β α : ℝ} (hC : 0 < C) :
    Tendsto (fun x : ℝ => Real.log (C * x ^ β * (1 + Real.log x) ^ α) / Real.log x) atTop (𝓝 β) := by
  have heq : ∀ᶠ x : ℝ in atTop,
      Real.log (C * x ^ β * (1 + Real.log x) ^ α) / Real.log x =
        Real.log C / Real.log x + β + α * (Real.log (1 + Real.log x) / Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx
    have h1l_pos : 0 < 1 + Real.log x := by linarith
    rw [Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hx_pos β)).ne'
        (Real.rpow_pos_of_pos h1l_pos α).ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos hx_pos β).ne',
      Real.log_rpow hx_pos, Real.log_rpow h1l_pos]
    field_simp [hlog_pos.ne']
  rw [tendsto_congr' heq]
  have h1 := tendsto_const_div_log_atTop (Real.log C)
  have h2 := tendsto_const_nhds (x := α).mul tendsto_log_one_add_log_div_log
  simpa using (h1.add (tendsto_const_nhds (x := β))).add h2

end AsymptoticHelpers

section ExactLimitTheorem

/-- **Exact Limit Theorem — Dimension Exponent (Section 1, equation (1)):**
For every `K > 1`, `lim_{N → ∞} log (M₂ N K) / log N = bVal K`. -/
theorem tendsto_log_M2_div_log {K : ℝ} (hK1 : 1 < K) :
    Tendsto (fun N : ℕ => Real.log (M₂ N K) / Real.log (N : ℝ)) atTop (𝓝 (bVal K)) := by
  have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto (fun N : ℕ =>
      Real.log (Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K)) / Real.log (N : ℝ))
      atTop (𝓝 (bVal K)) :=
    (tendsto_log_lower_form (Real.exp_pos (-5 * K))).comp hnat
  have hup_lim : Tendsto (fun N : ℕ =>
      Real.log (C_upper K * (N : ℝ) ^ (bVal K) * (1 + Real.log (N : ℝ)) ^ (3 - bVal K)) / Real.log (N : ℝ))
      atTop (𝓝 (bVal K)) :=
    (tendsto_log_upper_form (C_upper_pos hK1)).comp hnat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNr
    have hlow_pos : 0 < Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
    exact div_le_div_of_nonneg_right (Real.log_le_log hlow_pos (M2_ge_lower (by omega) hK1)) hlog_pos.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNr
    have hM2_pos : 0 < M₂ N K :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _))
        (M2_ge_lower (by omega) hK1)
    exact div_le_div_of_nonneg_right (Real.log_le_log hM2_pos (M2_le_upper (by omega) hK1)) hlog_pos.le

/-- **Exact Limit Theorem — Power-Index Exponent (Section 1):**
For every `K > 1`, `lim_{n → ∞} log (M_pow n K) / log (n + 1) = bVal K`. -/
theorem tendsto_log_M_pow_div_log {K : ℝ} (hK1 : 1 < K) :
    Tendsto (fun n : ℕ => Real.log (M_pow n K) / Real.log ((n : ℝ) + 1)) atTop (𝓝 (bVal K)) := by
  have hshift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlow_lim : Tendsto (fun n : ℕ =>
      Real.log (Real.exp (-5 * K) * (((n : ℝ) + 1) / 4) ^ (bVal K)) / Real.log ((n : ℝ) + 1))
      atTop (𝓝 (bVal K)) :=
    (tendsto_log_lower_form (Real.exp_pos (-5 * K))).comp hshift
  have hup_lim : Tendsto (fun n : ℕ =>
      Real.log (C_upper K * ((n : ℝ) + 1) ^ (bVal K) * (1 + Real.log ((n : ℝ) + 1)) ^ (3 - bVal K)) /
        Real.log ((n : ℝ) + 1))
      atTop (𝓝 (bVal K)) :=
    (tendsto_log_upper_form (C_upper_pos hK1)).comp hshift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (1 : ℝ) < (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos hnr
    have hlow_pos : 0 < Real.exp (-5 * K) * (((n : ℝ) + 1) / 4) ^ (bVal K) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
    exact div_le_div_of_nonneg_right (Real.log_le_log hlow_pos (M_pow_ge_lower n hK1)) hlog_pos.le
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (1 : ℝ) < (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos hnr
    have hMp_pos : 0 < M_pow n K :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _))
        (M_pow_ge_lower n hK1)
    exact div_le_div_of_nonneg_right (Real.log_le_log hMp_pos (M_pow_le_upper n hK1)) hlog_pos.le

end ExactLimitTheorem

section Corollary4

/-- **Corollary 4 (Part 1) — Exact Kreiss Constant of the Infinite Weighted Shift:**
For every `0 < b < 1`, setting `K = (2 - b) / (2 * √(1 - b))`, the infinite weighted shift
`weightedShift b` on `ℓ²(ℕ)` satisfies `HasKreissBound (weightedShift b) K` AND
`∀ K' < K, ¬ HasKreissBound (weightedShift b) K'`. -/
theorem weightedShift_exact_kreissConst {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    let K := (2 - b) / (2 * Real.sqrt (1 - b))
    HasKreissBound (weightedShift b) K ∧
      ∀ K' < K, ¬ HasKreissBound (weightedShift b) K' := by
  intro K
  have hK_eq : K = KOfB b := rfl
  have hK1 : 1 < K := hK_eq ▸ one_lt_KOfB hb0 hb1
  have hbK : bVal K = b := hK_eq ▸ bVal_KOfB hb0 hb1
  refine ⟨?_, ?_⟩
  · rw [← hbK]; exact weightedShift_hasKreissBound hK1
  · intro K' hK'_lt hS'
    set K'' : ℝ := max K' ((1 + K) / 2)
    have hK''1 : 1 < K'' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hK''_lt : K'' < K := max_lt hK'_lt (by linarith)
    have hS'' : HasKreissBound (weightedShift b) K'' := hS'.mono (le_max_left _ _)
    have hb_lt : bVal K'' < b := by
      rw [← hbK]
      exact bVal_strictMono hK''1.le hK1.le hK''_lt
    -- Compare `e^{-5 K''} (N/4)^b ≤ M₂ N K''` via `log / log N`
    have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlow_lim : Tendsto (fun N : ℕ =>
        Real.log (Real.exp (-5 * K'') * ((N : ℝ) / 4) ^ b) / Real.log (N : ℝ))
        atTop (𝓝 b) :=
      (tendsto_log_lower_form (Real.exp_pos (-5 * K''))).comp hnat
    have hM2_lim := tendsto_log_M2_div_log hK''1
    have hle_ev : ∀ᶠ N : ℕ in atTop,
        Real.log (Real.exp (-5 * K'') * ((N : ℝ) / 4) ^ b) / Real.log (N : ℝ) ≤
          Real.log (M₂ N K'') / Real.log (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNr
      obtain ⟨T, _, hT, hlow⟩ := exists_nilpotent_lower_bound_of_shift hb0 hb1 hK''1.le hS'' (N := N) (by omega)
      have hlow_M2 : Real.exp (-5 * K'') * ((N : ℝ) / 4) ^ b ≤ M₂ N K'' :=
        hlow.trans (M2_ge_of_op (by omega) hK''1 hT (N - 1))
      have hlow_pos : 0 < Real.exp (-5 * K'') * ((N : ℝ) / 4) ^ b :=
        mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
      exact div_le_div_of_nonneg_right (Real.log_le_log hlow_pos hlow_M2) hlog_pos.le
    have hle_lim : b ≤ bVal K'' := le_of_tendsto_of_tendsto hlow_lim hM2_lim hle_ev
    linarith

/-- Monotonicity of finite `ℓ^q` norms: `0 < q₁ ≤ q₂` implies
`(∑ i ∈ S, a i ^ q₂)^(1 / q₂) ≤ (∑ i ∈ S, a i ^ q₁)^(1 / q₁)`. -/
private theorem lp_sum_rpow_le_of_le {α : Type*} {S : Finset α} {q₁ q₂ : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) (a : α → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ i ∈ S, a i ^ q₂) ^ (1 / q₂) ≤ (∑ i ∈ S, a i ^ q₁) ^ (1 / q₁) := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  set M : ℝ := (∑ i ∈ S, a i ^ q₁) ^ (1 / q₁)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _) _
  by_cases hM0 : M = 0
  · have ha0 : ∀ i ∈ S, a i = 0 := by
      intro i hi
      have hsum0 : ∑ j ∈ S, a j ^ q₁ = 0 := by
        by_contra hne
        have hpos : 0 < ∑ j ∈ S, a j ^ q₁ :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j hj => Real.rpow_nonneg (ha j hj) _) (Ne.symm hne)
        have : 0 < M := Real.rpow_pos_of_pos hpos _
        linarith
      have hterm0 : a i ^ q₁ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => Real.rpow_nonneg (ha j hj) _)).mp hsum0 i hi
      by_contra hne
      have hpos : 0 < a i := lt_of_le_of_ne (ha i hi) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos q₁).ne' hterm0
    have hq2_zero : ∑ i ∈ S, a i ^ q₂ = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, Real.zero_rpow hq₂.ne']
    rw [hq2_zero, Real.zero_rpow (by positivity), hM0]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hMq1 : M ^ q₁ = ∑ i ∈ S, a i ^ q₁ := by
      dsimp [M]; rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _),
        one_div_mul_cancel hq₁.ne', Real.rpow_one]
    have hdiv_le1 : ∀ i ∈ S, a i / M ≤ 1 := by
      intro i hi
      rw [div_le_one hM_pos]
      have hpow : a i ^ q₁ ≤ M ^ q₁ := by
        rw [hMq1]
        exact Finset.single_le_sum (fun j hj => Real.rpow_nonneg (ha j hj) _) hi
      by_contra hgt
      have hlt : M < a i := lt_of_not_ge hgt
      have : M ^ q₁ < a i ^ q₁ := Real.rpow_lt_rpow hM_pos.le hlt hq₁
      linarith
    have hsum_le1 : ∑ i ∈ S, (a i / M) ^ q₂ ≤ 1 := by
      calc
        ∑ i ∈ S, (a i / M) ^ q₂ ≤ ∑ i ∈ S, (a i / M) ^ q₁ := by
          refine Finset.sum_le_sum fun i hi =>
            Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (ha i hi) hM_pos.le) (hdiv_le1 i hi) hq₁.le hq
        _ = (∑ i ∈ S, a i ^ q₁) / M ^ q₁ := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i hi => Real.div_rpow (ha i hi) hM_pos.le q₁
        _ = 1 := by rw [← hMq1]; exact div_self (Real.rpow_pos_of_pos hM_pos q₁).ne'
    have hmul : ∑ i ∈ S, a i ^ q₂ ≤ M ^ q₂ := by
      have hrew : ∑ i ∈ S, (a i / M) ^ q₂ = (∑ i ∈ S, a i ^ q₂) / M ^ q₂ := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi => Real.div_rpow (ha i hi) hM_pos.le q₂
      rw [hrew, div_le_one (Real.rpow_pos_of_pos hM_pos q₂)] at hsum_le1
      exact hsum_le1
    calc
      (∑ i ∈ S, a i ^ q₂) ^ (1 / q₂) ≤ (M ^ q₂) ^ (1 / q₂) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _) hmul (by positivity)
      _ = M := by rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hq₂.ne', Real.rpow_one]

/-- **Corollary 4 (Part 2) — Sharp Critical Sampling Exponent:**
For every `K > 1` and every `2 ≤ q < 2 * DVal K ^ 2`, no uniform `ℓ^q` resolvent sampling
bound (5) holds across all complex Hilbert space operators with `HasKreissBound T K`. -/
theorem sharp_critical_sampling_exponent {K q : ℝ} (hK1 : 1 < K)
    (hq_lo : 2 ≤ q) (hq_hi : q < 2 * DVal K ^ 2) :
    ¬ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : H →L[ℂ] H), HasKreissBound T K → HasSamplingBound T q B := by
  rintro ⟨B, hB_nn, hB⟩
  have hD_gt1 : 1 < DVal K := DVal_gt_one hK1
  have hD2_gt1 : 1 < DVal K ^ 2 := by nlinarith
  set q' : ℝ := max q ((2 + 2 * DVal K ^ 2) / 2)
  have hq'_gt2 : 2 < q' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hq_le_q' : q ≤ q' := le_max_left _ _
  have hq'_lt : q' < 2 * DVal K ^ 2 := max_lt hq_hi (by linarith)
  have hq_pos : 0 < q := by linarith
  have hq'_pos : 0 < q' := by linarith
  -- Monotonicity lifts `HasSamplingBound T q B` to `HasSamplingBound T q' B`
  have hB' : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →L[ℂ] H), HasKreissBound T K → HasSamplingBound T q' B := by
    intro H _ _ _ T hT s hs hs1 E hsep x
    exact (lp_sum_rpow_le_of_le hq_pos hq_le_q' _ (fun _ _ => norm_nonneg _)).trans
      (hB H T hT s hs hs1 E hsep x)
  -- Check `γ' := 1 - 2 / q' < bVal K`
  set γ' : ℝ := 1 - 2 / q'
  have hγ'_lt : γ' < bVal K := by
    unfold bVal
    dsimp [γ']
    have h1 : (DVal K ^ 2)⁻¹ < 2 / q' := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) hq'_pos]; linarith
    linarith
  -- Rule out `B = 0` immediately at `N = 1`
  by_cases hB0 : B = 0
  · obtain ⟨T, _, hT, hlow⟩ := exists_nilpotent_lower_bound hK1 le_rfl
    have hup := power_bound_of_sampling hT hq'_gt2 hB_nn
      (hB' (EuclideanSpace ℂ (Fin 1)) T hT)
      (hB' (EuclideanSpace ℂ (Fin 1)) (ContinuousLinearMap.adjoint T) hT.adjoint) 0
    rw [hB0, zero_pow two_ne_zero, mul_zero, zero_mul] at hup
    have hpos : 0 < Real.exp (-5 * K) * ((1 : ℝ) / 4) ^ (bVal K) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by norm_num) _)
    simp only [Nat.sub_self, Nat.cast_one] at hlow
    linarith
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
    set C : ℝ := 28 * Real.exp 1 * B ^ 2
    have hC_pos : 0 < C := by dsimp [C]; positivity
    -- Compare lower bound `e^{-5 K} (N/4)^{bVal K}` against `C * N^{γ'}` as `N → ∞`
    have hnat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlow_lim : Tendsto (fun N : ℕ =>
        Real.log (Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K)) / Real.log (N : ℝ))
        atTop (𝓝 (bVal K)) :=
      (tendsto_log_lower_form (Real.exp_pos (-5 * K))).comp hnat
    have hup_lim : Tendsto (fun N : ℕ =>
        Real.log (C * (N : ℝ) ^ γ') / Real.log (N : ℝ)) atTop (𝓝 γ') := by
      have h1 : Tendsto (fun x : ℝ => Real.log (C * x ^ γ') / Real.log x) atTop (𝓝 γ') := by
        have heq : ∀ᶠ x : ℝ in atTop,
            Real.log (C * x ^ γ') / Real.log x = Real.log C / Real.log x + γ' := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          have hx_pos : 0 < x := by linarith
          have hlog_pos : 0 < Real.log x := Real.log_pos hx
          rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hx_pos γ').ne',
            Real.log_rpow hx_pos]
          field_simp [hlog_pos.ne']
        rw [tendsto_congr' heq]
        simpa using (tendsto_const_div_log_atTop (Real.log C)).add tendsto_const_nhds
      exact h1.comp hnat
    have hle_ev : ∀ᶠ N : ℕ in atTop,
        Real.log (Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K)) / Real.log (N : ℝ) ≤
          Real.log (C * (N : ℝ) ^ γ') / Real.log (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNr
      obtain ⟨T, _, hT, hlow⟩ := exists_nilpotent_lower_bound hK1 (by omega : 1 ≤ N)
      have hup := power_bound_of_sampling hT hq'_gt2 hB_nn
        (hB' (EuclideanSpace ℂ (Fin N)) T hT)
        (hB' (EuclideanSpace ℂ (Fin N)) (ContinuousLinearMap.adjoint T) hT.adjoint) (N - 1)
      have hNm1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
      rw [hNm1] at hup
      have hlow_pos : 0 < Real.exp (-5 * K) * ((N : ℝ) / 4) ^ (bVal K) :=
        mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _)
      exact div_le_div_of_nonneg_right (Real.log_le_log hlow_pos (hlow.trans hup)) hlog_pos.le
    have hle_lim : bVal K ≤ γ' := le_of_tendsto_of_tendsto hlow_lim hup_lim hle_ev
    linarith

end Corollary4

section Section7EndpointAndAsymptotics

/-- **Section 7 `K = 1` endpoint:** `M₂ N 1 = 2` for every `N ≥ 2`. -/
theorem M2_k_eq_one_eq_two {N : ℕ} (hN : 2 ≤ N) : M₂ N 1 = 2 := by
  have hbdd : BddAbove {r : ℝ | ∃ (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : ℕ),
      HasKreissBound T 1 ∧ r = ‖T ^ n‖} := by
    refine ⟨2, ?_⟩
    rintro r ⟨T, n, hT, rfl⟩
    exact k_eq_one_power_bound hT n
  apply le_antisymm
  · refine csSup_le (M2_nonempty N le_rfl) ?_
    rintro r ⟨T, n, hT, rfl⟩
    exact k_eq_one_power_bound hT n
  · have hmem : (2 : ℝ) ∈ {r : ℝ | ∃ (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (n : ℕ),
        HasKreissBound T 1 ∧ r = ‖T ^ n‖} := by
      refine ⟨shiftTwo N hN, 1, shiftTwo_kreiss_one N hN, ?_⟩
      rw [pow_one, shiftTwo_norm N hN]
    exact le_csSup hbdd hmem

/-- **Section 7 `K = 1` exponent:** `β(1) = lim_{N → ∞} log (M₂ N 1) / log N = 0`. -/
theorem tendsto_log_M2_k_eq_one :
    Tendsto (fun N : ℕ => Real.log (M₂ N 1) / Real.log (N : ℝ)) atTop (𝓝 0) := by
  have heq : ∀ᶠ N : ℕ in atTop,
      Real.log (M₂ N 1) / Real.log (N : ℝ) = Real.log 2 / Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [M2_k_eq_one_eq_two hN]
  rw [tendsto_congr' heq]
  exact (tendsto_const_div_log_atTop (Real.log 2)).comp tendsto_natCast_atTop_atTop

/-- **Section 7 Large-`K` Corollary:**
No constant `c > 0` yields `M₂ N K = O_K(N^(1 - c / K))` for all sufficiently large `K`. -/
theorem no_inv_K_gap_large_K :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℝ, 1 < K₀ ∧
      ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 1 ≤ N → M₂ N K ≤ C * (N : ℝ) ^ (1 - c / K) := by
  rintro ⟨c, hc_pos, K₀, hK₀1, hbound⟩
  -- For every `K ≥ K₀`, taking `log / log N` as `N → ∞` yields `bVal K ≤ 1 - c / K`,
  -- i.e. `c ≤ K * (1 - bVal K)`.
  have hle_ev : ∀ᶠ K : ℝ in atTop, c ≤ K * (1 - bVal K) := by
    filter_upwards [eventually_ge_atTop K₀] with K hK
    have hK1 : 1 < K := lt_of_lt_of_le hK₀1 hK
    have hK_pos : 0 < K := by linarith
    obtain ⟨C, hC_pos, hC⟩ := hbound K hK
    have hM2_lim := tendsto_log_M2_div_log hK1
    have hup_lim : Tendsto (fun N : ℕ =>
        Real.log (C * (N : ℝ) ^ (1 - c / K)) / Real.log (N : ℝ)) atTop (𝓝 (1 - c / K)) := by
      have h1 : Tendsto (fun x : ℝ => Real.log (C * x ^ (1 - c / K)) / Real.log x)
          atTop (𝓝 (1 - c / K)) := by
        have heq : ∀ᶠ x : ℝ in atTop,
            Real.log (C * x ^ (1 - c / K)) / Real.log x = Real.log C / Real.log x + (1 - c / K) := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          have hx_pos : 0 < x := by linarith
          have hlog_pos : 0 < Real.log x := Real.log_pos hx
          rw [Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hx_pos _).ne',
            Real.log_rpow hx_pos]
          field_simp [hlog_pos.ne']
        rw [tendsto_congr' heq]
        simpa using (tendsto_const_div_log_atTop (Real.log C)).add tendsto_const_nhds
      exact h1.comp tendsto_natCast_atTop_atTop
    have hle_N : ∀ᶠ N : ℕ in atTop,
        Real.log (M₂ N K) / Real.log (N : ℝ) ≤
          Real.log (C * (N : ℝ) ^ (1 - c / K)) / Real.log (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNr : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNr
      have hM2_pos : 0 < M₂ N K :=
        lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by positivity) _))
          (M2_ge_lower (by omega) hK1)
      exact div_le_div_of_nonneg_right (Real.log_le_log hM2_pos (hC N (by omega))) hlog_pos.le
    have hb_le : bVal K ≤ 1 - c / K := le_of_tendsto_of_tendsto hM2_lim hup_lim hle_N
    have hc_div : c / K ≤ 1 - bVal K := by linarith
    have hc_mul := (div_le_iff₀ hK_pos).mp hc_div
    linarith
  -- Yet `4 K² (1 - bVal K) → 1` implies `K (1 - bVal K) → 0` as `K → ∞`
  have hzero : Tendsto (fun K : ℝ => K * (1 - bVal K)) atTop (𝓝 0) := by
    have heq : ∀ᶠ K : ℝ in atTop,
        K * (1 - bVal K) = (4 * K ^ 2 * (1 - bVal K)) * (4 * K)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
      field_simp [hK.ne']
    rw [tendsto_congr' heq]
    have hinv : Tendsto (fun K : ℝ => (4 * K)⁻¹) atTop (𝓝 0) := by
      have h4K : Tendsto (fun K : ℝ => 4 * K) atTop atTop :=
        tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      exact tendsto_inv_atTop_zero.comp h4K
    simpa using one_sub_bVal_tendsto_atTop.mul hinv
  have hc_le0 : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hzero hle_ev
  linarith

end Section7EndpointAndAsymptotics

end ExactKreiss
