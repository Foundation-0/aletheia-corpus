import Ising.Shared.Anisotropic.NormalForms.NormalClus

/-!
# The homological step of the resonant normal form

Ingredients of the induction over the degree in Lemma `aniso:normal`
(`CombAnisoAuxNormalExist.lean`).

* `D⁻¹` (`combAN_diagDinv`) and the conjugation `S ↦ D⁻¹ S D`, which multiplies the entry from
  `S` to `S'` by `q^{k(S) - k(S')}` (`combAN_conj_eq_scale`) and commutes with truncated
  exponentials and their products (`combAN_conj_prodExp`).
* The resonant projection `combAN_resProj` and the homological solution `combAN_homSolve` of a
  matrix `Y`: on the non-resonant entries `S_{S'S} = -Y_{S'S} / (q^{k(S) - k(S')} - 1)`, so that
  `D⁻¹ S D - S + Y` is the resonant part of `Y` (`combAN_homological`). The divisors are units at
  a primitive `r`-th root of unity `ζ`, so `S` is regular at `ζ` when `Y` is.
* The homogeneous part `combAN_hom j V` of degree `j` of a matrix.
* `combAN_step`: if `U ≡ exp W + Y` up to order `d + 2`, with `Y, Z, S, D⁻¹ S D` of order
  `d + 1` and `D⁻¹ S D - S + Y = Z`, then `exp(D⁻¹ S D) U exp(-S) ≡ exp(W + Z)` modulo degree
  `> d + 1`.
-/

open Finset
open scoped Matrix

namespace Ising3D

variable {Ω : Finset Site}

/-! ### Orders of exponentials -/

/-- Every matrix has order `0`. -/
theorem combAN_ord_zero_aux (P : combA_Mat Ω) : combAN_Ord 0 P :=
  fun _ _ _ hμ ↦ absurd hμ (Nat.not_lt_zero _)

/-- For `X` of order `a`, `exp X - 1 - X` has order `2a`. -/
theorem combAN_ord_expTrunc_sub {a N : ℕ} (hN : 1 ≤ N) {X : combA_Mat Ω}
    (hX : combAN_Ord a X) : combAN_Ord (2 * a) (combA_expTrunc X N - 1 - X) := by
  intro S' S μ hμ
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, map_sub, combAN_expTrunc_apply, map_sum]
  rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ N + 1 by omega)]
  have hrest : ∑ k ∈ Finset.Ico 2 (N + 1), MvPowerSeries.coeff μ
      (MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹) * (X ^ k) S' S) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk2 := (Finset.mem_Ico.mp hk).1
    have hpow : combAN_Ord (k * a) (X ^ k) := by
      clear hk hk2
      induction k with
      | zero => simpa using combAN_ord_zero_aux (1 : combA_Mat Ω)
      | succ k ih => rw [pow_succ, Nat.succ_mul]; exact combAN_ord_mul ih hX
    rw [MvPowerSeries.coeff_C_mul, hpow S' S μ (by nlinarith), mul_zero]
  rw [hrest, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- For `W` of order `1` and `Z` of order `d + 1`, `exp(W + Z) - exp W - Z` has order
`d + 2`. -/
theorem combAN_ord_expTrunc_add {d N : ℕ} (hN : 1 ≤ N) {W Z : combA_Mat Ω} (hW : combAN_Ord 1 W)
    (hZ : combAN_Ord (d + 1) Z) :
    combAN_Ord (d + 2) (combA_expTrunc (W + Z) N - combA_expTrunc W N - Z) := by
  -- the powers
  have hpow : ∀ k : ℕ, combAN_Ord (d + 2)
      ((W + Z) ^ k - W ^ k - if k = 1 then Z else 0) := by
    intro k
    induction k with
    | zero => simp [combAN_ord_zero]
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp [combAN_ord_zero]
      · have e : (W + Z) ^ (k + 1) - W ^ (k + 1) - (if k + 1 = 1 then Z else 0) =
            ((W + Z) ^ k - W ^ k - (if k = 1 then Z else 0)) * (W + Z) +
              (if k = 1 then Z else 0) * (W + Z) + W ^ k * Z := by
          rw [ite_eq_right (by omega), pow_succ, pow_succ]
          noncomm_ring
        rw [e]
        refine combAN_ord_add (combAN_ord_add ?_ ?_) ?_
        · simpa using combAN_ord_mul ih (combAN_ord_zero_aux (W + Z))
        · split_ifs
          · exact combAN_ord_mono (le_of_eq (by omega))
              (combAN_ord_mul hZ (combAN_ord_add hW (combAN_ord_mono (by omega) hZ)))
          · rw [zero_mul]
            exact combAN_ord_zero _
        · have hWk : combAN_Ord k (W ^ k) := combAN_ord_pow hW k
          exact combAN_ord_mono (by omega) (combAN_ord_mul hWk hZ)
  intro S' S μ hμ
  rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, map_sub, combAN_expTrunc_apply,
    combAN_expTrunc_apply, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have h1 : ∀ k ∈ Finset.range (N + 1), MvPowerSeries.coeff μ
      (MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹) * ((W + Z) ^ k) S' S) -
      MvPowerSeries.coeff μ (MvPowerSeries.C ((k.factorial : RatFunc ℚ)⁻¹) * (W ^ k) S' S) =
      if k = 1 then MvPowerSeries.coeff μ (Z S' S) else 0 := by
    intro k _
    have := hpow k S' S μ hμ
    rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, map_sub, sub_eq_zero] at this
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul, ← mul_sub, this]
    split_ifs with hk
    · subst hk
      simp
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (Finset.range (N + 1)) 1,
    ite_eq_left (Finset.mem_range.mpr (by omega)), sub_self]

/-! ### Conjugation by `D` -/

/-- The diagonal matrix `D⁻¹ = diag(q^{-k(S)})`. -/
noncomputable def combAN_diagDinv (Ω : Finset Site) : combA_Mat Ω :=
  Matrix.diagonal fun S ↦
    MvPowerSeries.C (((RatFunc.X : RatFunc ℚ) ^ ((S : Finset Site).card / 2))⁻¹)

/-- `q^k ≠ 0`. -/
theorem combAN_X_pow_ne_zero (k : ℕ) : (RatFunc.X : RatFunc ℚ) ^ k ≠ 0 :=
  pow_ne_zero _ RatFunc.X_ne_zero

/-- `D D⁻¹ = 1`. -/
theorem combAN_D_mul_Dinv (Ω : Finset Site) : combA_diagD Ω * combAN_diagDinv Ω = 1 := by
  rw [combA_diagD, combAN_diagDinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext S
  rw [← map_mul, mul_inv_cancel₀ (combAN_X_pow_ne_zero _), map_one]

/-- `D⁻¹ D = 1`. -/
theorem combAN_Dinv_mul_D (Ω : Finset Site) : combAN_diagDinv Ω * combA_diagD Ω = 1 := by
  rw [combA_diagD, combAN_diagDinv, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext S
  rw [← map_mul, inv_mul_cancel₀ (combAN_X_pow_ne_zero _), map_one]

/-- The conjugation `S ↦ D⁻¹ S D`. -/
noncomputable def combAN_conj (S : combA_Mat Ω) : combA_Mat Ω :=
  combAN_diagDinv Ω * S * combA_diagD Ω

/-- The conjugation multiplies the entry from `S` to `S'` by `q^{k(S) - k(S')}`. -/
theorem combAN_conj_eq_scale (M : combA_Mat Ω) :
    combAN_conj M = combAN_scale (fun δ ↦ (RatFunc.X : RatFunc ℚ) ^ δ) M := by
  funext S' S
  rw [combAN_conj, combAN_diagDinv, combA_diagD, Matrix.mul_diagonal, Matrix.diagonal_mul,
    combAN_scale, zpow_sub₀ RatFunc.X_ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv,
    map_mul]
  ring

/-- Conjugation commutes with powers. -/
theorem combAN_conj_pow (M : combA_Mat Ω) (k : ℕ) : combAN_conj (M ^ k) = combAN_conj M ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, combAN_conj, Matrix.mul_one, combAN_Dinv_mul_D]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih, combAN_conj, combAN_conj, combAN_conj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (combA_diagD Ω) (combAN_diagDinv Ω), combAN_D_mul_Dinv,
      Matrix.one_mul]

/-- Conjugation commutes with the truncated exponential. -/
theorem combAN_conj_expTrunc (M : combA_Mat Ω) (d : ℕ) :
    combAN_conj (combA_expTrunc M d) = combA_expTrunc (combAN_conj M) d := by
  rw [combA_expTrunc, combA_expTrunc, combAN_conj, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← combAN_conj_pow, combAN_conj]

/-- Conjugation of a product of exponentials. -/
theorem combAN_conj_prodExp (N : ℕ) (L : List (combA_Mat Ω)) :
    combAN_conj (combAN_prodExp N L) = combAN_prodExp N (L.map combAN_conj) := by
  induction L with
  | nil => rw [combAN_prodExp_nil, List.map_nil, combAN_prodExp_nil, combAN_conj,
      Matrix.mul_one, combAN_Dinv_mul_D]
  | cons X L ih =>
    rw [combAN_prodExp_cons, List.map_cons, combAN_prodExp_cons, ← ih, ← combAN_conj_expTrunc,
      combAN_conj, combAN_conj, combAN_conj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (combA_diagD Ω) (combAN_diagDinv Ω), combAN_D_mul_Dinv,
      Matrix.one_mul]

/-! ### Resonant projection and homological solution -/

/-- `q^δ` is regular at `z ≠ 0`, with value `z^δ`. -/
theorem combAN_zpow_regAt {z : ℂ} (hz : z ≠ 0) (δ : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ δ ∈ regAt z ∧ ratEval z ((RatFunc.X : RatFunc ℚ) ^ δ) = z ^ δ := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg δ
  · rw [zpow_natCast, zpow_natCast]
    exact ⟨Subring.pow_mem _ (X_mem_regAt z) n, by rw [ratEval_pow (X_mem_regAt z), ratEval_X]⟩
  · have hne : ratEval z ((RatFunc.X : RatFunc ℚ) ^ n) ≠ 0 := by
      rw [ratEval_pow (X_mem_regAt z), ratEval_X]
      exact pow_ne_zero _ hz
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine ⟨inv_mem_regAt hne, ?_⟩
    rw [ratEval_inv hne, ratEval_pow (X_mem_regAt z), ratEval_X]

/-- The gain of the homological equation: `0` on resonant charges `δ ∈ rℤ`, and
`-1 / (q^δ - 1)` otherwise. -/
noncomputable def combAN_homGain (r : ℕ) (δ : ℤ) : RatFunc ℚ :=
  if (r : ℤ) ∣ δ then 0 else -((RatFunc.X : RatFunc ℚ) ^ δ - 1)⁻¹

/-- The resonant projection: keep the entries with `k(S') ≡ k(S) mod r`. -/
noncomputable def combAN_resProj (r : ℕ) (Y : combA_Mat Ω) : combA_Mat Ω :=
  combAN_scale (fun δ ↦ if (r : ℤ) ∣ δ then 1 else 0) Y

/-- The homological solution `S_{S'S} = -Y_{S'S} / (q^{k(S) - k(S')} - 1)` on the non-resonant
entries. -/
noncomputable def combAN_homSolve (r : ℕ) (Y : combA_Mat Ω) : combA_Mat Ω :=
  combAN_scale (combAN_homGain r) Y

/-- At a primitive `r`-th root of unity, `q^δ - 1` is a unit at `ζ` for `r ∤ δ`. -/
theorem combAN_ratEval_zpow_sub_one_ne_zero {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r)
    (hζ : IsPrimitiveRoot ζ r) {δ : ℤ} (hδ : ¬ (r : ℤ) ∣ δ) :
    (RatFunc.X : RatFunc ℚ) ^ δ - 1 ∈ regAt ζ ∧
      ratEval ζ ((RatFunc.X : RatFunc ℚ) ^ δ - 1) ≠ 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h := combAN_zpow_regAt hz δ
  refine ⟨Subring.sub_mem _ h.1 (Subring.one_mem _), ?_⟩
  rw [ratEval_sub h.1 (Subring.one_mem _), h.2, ratEval_one, sub_ne_zero]
  intro h1
  exact hδ ((hζ.zpow_eq_one_iff_dvd δ).mp h1)

/-- The gain is regular at `ζ`. -/
theorem combAN_homGain_mem_regAt {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (δ : ℤ) : combAN_homGain r δ ∈ regAt ζ := by
  rw [combAN_homGain]
  split_ifs with h
  · exact Subring.zero_mem _
  · exact Subring.neg_mem _ (inv_mem_regAt (combAN_ratEval_zpow_sub_one_ne_zero hr hζ h).2)

/-- **The homological equation:** `D⁻¹ S D - S + Y` is the resonant part of `Y`. -/
theorem combAN_homological {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (Y : combA_Mat Ω) :
    combAN_conj (combAN_homSolve r Y) - combAN_homSolve r Y + Y = combAN_resProj r Y := by
  funext S' S
  rw [combAN_conj_eq_scale, Matrix.add_apply, Matrix.sub_apply]
  simp only [combAN_scale, combAN_homSolve, combAN_resProj, combAN_homGain]
  set δ := (((S : Finset Site).card / 2 : ℕ) : ℤ) - (((S' : Finset Site).card / 2 : ℕ) : ℤ)
  split_ifs with h
  · simp
  · have hne : (RatFunc.X : RatFunc ℚ) ^ δ - 1 ≠ 0 := fun h0 ↦
      (combAN_ratEval_zpow_sub_one_ne_zero hr hζ h).2 (by rw [h0, ratEval_zero])
    have e : (RatFunc.X : RatFunc ℚ) ^ δ * -((RatFunc.X : RatFunc ℚ) ^ δ - 1)⁻¹ -
        -((RatFunc.X : RatFunc ℚ) ^ δ - 1)⁻¹ + 1 = 0 := by
      field_simp
      ring
    calc MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ δ) *
          (MvPowerSeries.C (-((RatFunc.X : RatFunc ℚ) ^ δ - 1)⁻¹) * Y S' S) -
          MvPowerSeries.C (-((RatFunc.X : RatFunc ℚ) ^ δ - 1)⁻¹) * Y S' S + Y S' S
        = MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ δ * -((RatFunc.X : RatFunc ℚ) ^ δ - 1)⁻¹ -
            -((RatFunc.X : RatFunc ℚ) ^ δ - 1)⁻¹ + 1) * Y S' S := by
          rw [map_add, map_sub, map_mul, map_one]
          ring
      _ = MvPowerSeries.C 0 * Y S' S := by rw [e]

/-- The resonant projection only has resonant entries. -/
theorem combAN_resProj_res (r : ℕ) (Y : combA_Mat Ω) (S' S : combA_State Ω) (ν : Bond →₀ ℕ)
    (h : MvPowerSeries.coeff ν (combAN_resProj r Y S' S) ≠ 0) : combAN_Res r S' S := by
  rw [combAN_resProj, combAN_coeff_scale] at h
  split_ifs at h with hd
  · have := dvd_neg.mpr hd
    rwa [neg_sub] at this
  · exact absurd (zero_mul _) h

/-! ### Homogeneous parts -/

/-- The homogeneous part of degree `j` of the entries of `V`. -/
noncomputable def combAN_hom (j : ℕ) (V : combA_Mat Ω) : combA_Mat Ω := fun S' S ↦
  (fun μ ↦ if μ.degree = j then MvPowerSeries.coeff μ (V S' S) else 0 : BondSeries)

/-- The coefficients of the homogeneous part. -/
theorem combAN_coeff_hom (j : ℕ) (V : combA_Mat Ω) (S' S : combA_State Ω) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (combAN_hom j V S' S) =
      if μ.degree = j then MvPowerSeries.coeff μ (V S' S) else 0 := rfl

/-- Homogeneous parts of local matrices are local. -/
theorem combAN_loc_hom {𝔅 : Finset Bond} {V : combA_Mat Ω} (h : combAN_Loc 𝔅 V) (j : ℕ) :
    combAN_Loc 𝔅 (combAN_hom j V) := by
  refine ⟨fun S' S ν hν ↦ h.sup S' S ν ?_, fun S' S ν hν ↦ h.grading S' S ν ?_,
    fun ν S T S' T' hST hS hT ↦ ?_⟩
  · intro h0
    rw [combAN_coeff_hom, h0, ite_self] at hν
    exact hν rfl
  · intro h0
    rw [combAN_coeff_hom, h0, ite_self] at hν
    exact hν rfl
  · rw [combAN_coeff_hom, combAN_coeff_hom, h.localized ν S T S' T' hST hS hT]

/-- Homogeneous parts of regular matrices are regular. -/
theorem combAN_reg_hom {ζ : ℂ} {V : combA_Mat Ω} (h : combAN_Reg ζ V) (j : ℕ) :
    combAN_Reg ζ (combAN_hom j V) := fun S' S μ ↦ by
  rw [combAN_coeff_hom]
  split_ifs
  · exact h S' S μ
  · exact Subring.zero_mem _

/-- The homogeneous part of degree `j` has order `j`. -/
theorem combAN_ord_hom (j : ℕ) (V : combA_Mat Ω) : combAN_Ord j (combAN_hom j V) :=
  fun S' S μ hμ ↦ by rw [combAN_coeff_hom, ite_eq_right (by omega)]

/-- A matrix of order `d + 1` agrees with its homogeneous part of degree `d + 1` up to order
`d + 2`. -/
theorem combAN_ord_sub_hom {d : ℕ} {V : combA_Mat Ω} (h : combAN_Ord (d + 1) V) :
    combAN_Ord (d + 2) (V - combAN_hom (d + 1) V) := by
  intro S' S μ hμ
  rw [Matrix.sub_apply, map_sub, combAN_coeff_hom]
  split_ifs with h1
  · rw [sub_self]
  · rw [h S' S μ (by omega), sub_zero]

/-! ### The step -/

/-- **The homological step.** If `U ≡ exp W + Y` up to order `d + 2`, with `Y, Z, S, D⁻¹ S D` of
order `d + 1`, `W` of order `1`, and `D⁻¹ S D - S + Y = Z`, then
`exp(D⁻¹ S D) U exp(-S) ≡ exp(W + Z)` modulo degree `> d + 1`. -/
theorem combAN_step {N d : ℕ} (hd : d + 1 ≤ N) {W Z S U Y : combA_Mat Ω}
    (hW : combAN_Ord 1 W) (hZ : combAN_Ord (d + 1) Z) (hS : combAN_Ord (d + 1) S)
    (hS' : combAN_Ord (d + 1) (combAN_conj S)) (hY : combAN_Ord (d + 1) Y)
    (hU : combAN_Ord (d + 2) (U - combA_expTrunc W N - Y))
    (hrel : combAN_conj S - S + Y = Z) :
    combA_EqModDeg (d + 1) (combA_expTrunc (combAN_conj S) N * U * combA_expTrunc (-S) N)
      (combA_expTrunc (W + Z) N) := by
  rw [combAN_eqModDeg_iff_ord]
  set S' := combAN_conj S
  set E' := combA_expTrunc S' N
  set E := combA_expTrunc (-S) N
  set F := combA_expTrunc W N
  have hN : 1 ≤ N := by omega
  have hR₁ : combAN_Ord (d + 2) (E' - 1 - S') :=
    combAN_ord_mono (by omega) (combAN_ord_expTrunc_sub hN hS')
  have hR₂ : combAN_Ord (d + 2) (E - 1 + S) := by
    have : combAN_Ord (d + 2) (E - 1 - -S) :=
      combAN_ord_mono (by omega) (combAN_ord_expTrunc_sub hN (combAN_ord_neg hS))
    rwa [sub_neg_eq_add] at this
  have hR₄ := combAN_ord_expTrunc_add (N := N) hN hW hZ
  have hG : combAN_Ord 1 (F - 1) := combAN_ord_expTrunc_sub_one hW N
  have e : E' * U * E - combA_expTrunc (W + Z) N =
      (S' - S + Y - Z) + (E' - 1 - S') * U * E + (1 + S') * (U - F - Y) * E +
        (1 + S') * (F + Y) * (E - 1 + S) - (F - 1) * S - Y * S + S' * (F - 1) + S' * Y -
        S' * F * S - S' * Y * S - (combA_expTrunc (W + Z) N - F - Z) := by
    noncomm_ring
  rw [e, hrel, sub_self, zero_add]
  have o0 := combAN_ord_zero_aux (Ω := Ω)
  have hd1 : combAN_Ord 1 S := combAN_ord_mono (by omega) hS
  have hY1 : combAN_Ord 1 Y := combAN_ord_mono (by omega) hY
  refine combAN_ord_sub (combAN_ord_sub (combAN_ord_sub (combAN_ord_add (combAN_ord_add
    (combAN_ord_sub (combAN_ord_sub (combAN_ord_add (combAN_ord_add ?_ ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) hR₄
  · exact combAN_ord_mono (by omega) (combAN_ord_mul (combAN_ord_mul hR₁ (o0 U)) (o0 E))
  · exact combAN_ord_mono (by omega) (combAN_ord_mul (combAN_ord_mul (o0 (1 + S')) hU) (o0 E))
  · exact combAN_ord_mono (by omega) (combAN_ord_mul (o0 ((1 + S') * (F + Y))) hR₂)
  · exact combAN_ord_mono (by omega) (combAN_ord_mul hG hS)
  · exact combAN_ord_mono (by omega) (combAN_ord_mul hY hd1)
  · exact combAN_ord_mono (by omega) (combAN_ord_mul hS' hG)
  · exact combAN_ord_mono (by omega) (combAN_ord_mul hS' hY1)
  · exact combAN_ord_mono (by omega) (combAN_ord_mul (combAN_ord_mul hS' (o0 F)) hd1)
  · exact combAN_ord_mono (by omega) (combAN_ord_mul (combAN_ord_mul hS' hY1) hd1)

end Ising3D
