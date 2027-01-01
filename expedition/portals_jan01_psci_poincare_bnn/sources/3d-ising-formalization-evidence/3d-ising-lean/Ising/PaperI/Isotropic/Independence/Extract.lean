import Ising.Shared.Isotropic.Extraction.Weight
import Ising.Shared.Theta.Growth.Jets

/-!
# The inverse series `V = T⁻¹` of the extraction lemma and its weights

Proof of the lemma "Extraction of theta fields by Hasse jets" of the combined manuscript, the
passage on the inverse of the normalised substitution. Over `𝕄 = F₂[B_1, B_2, …]` (`B_j` of
weight `j`) let `R(v) = 1 + Σ_{j ≥ 1} B_j v^j` and

`T(v) = (1 + v) R(v)⁸ - 1 = v + Σ_{j ≥ 1} B_j⁸ (v^{8j} + v^{8j+1})`

(`combQI_T`, the universal `combI2_T`; `combQI_T_eq`, `combQI_T_coeff_one`,
`combQI_T_coeff_mul`, `combQI_T_coeff_mul_add_one`, `combQI_T_coeff_eq_zero`). Its
compositional inverse `V = T⁻¹ = Σ_{n ≥ 1} v_n tⁿ` is `combQI_V`
(`combQI_T_subst_V`, `combQI_V_subst_T`), and

* `v_1 = 1` (`combQI_V_coeff_one`) and, for `n ≥ 2`,
  `v_n = Σ_{j ≥ 1} B_j⁸ [tⁿ](V^{8j} + V^{8j+1})` (`combQI_V_rec`; the sum is over
  `1 ≤ j ≤ n/8`, the other terms vanish);
* `wt(v_n) ≤ (8/7)(n - 1)` (`combQI_V_Wt`, `combQI_V_weight`: `7 wt(v_n) ≤ 8 (n - 1)`): a summand
  `B_j⁸ Π_{i ≤ k} v_{n_i}` of `B_j⁸ [tⁿ] V^k`, `k ∈ {8j, 8j+1}`, has
  `7 wt ≤ 56 j + 8 (n - k) ≤ 8 (n - 1)`.
-/

set_option autoImplicit false

open PowerSeries

namespace Ising3D

local notation "𝕄" => MvPolynomial ℕ (ZMod 2)

/-! ## The universal increment `T` and its coefficients -/

/-- The universal normalised increment `T(v) = (1 + v) R(v)⁸ - 1` over `F₂[B_1, B_2, …]`,
`R(v) = 1 + Σ_{j ≥ 1} B_j v^j` (`combI2_T` for the sequence of variables). -/
noncomputable def combQI_T : PowerSeries 𝕄 := combI2_T fun j ↦ (MvPolynomial.X j : 𝕄)

/-- `T(0) = 0`. -/
theorem combQI_T_constantCoeff : constantCoeff combQI_T = 0 := combI2_T_constantCoeff _

/-- `T = (1 + v) R⁸ - 1` (characteristic two). -/
theorem combQI_T_eq :
    combQI_T = (1 + X) * (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) ^ 8 - 1 :=
  combI2_T_eq _ combI2_two_eq_zero

/-- The coefficients of `R = 1 + Σ_{j ≥ 1} B_j v^j`. -/
theorem combQI_coeff_R (m : ℕ) :
    coeff m (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) =
      if m = 0 then 1 else MvPolynomial.X m := by
  rw [combI2_R, map_add, coeff_one]
  rcases m with _ | m
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, combI2_Rt, coeff_mk]
    simp

/-- The coefficients of `R⁸ = 1 + Σ_{j ≥ 1} B_j⁸ v^{8j}` (Frobenius). -/
theorem combQI_coeff_R_pow (m : ℕ) :
    coeff m ((combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) ^ 8) =
      if 8 ∣ m then (if m / 8 = 0 then 1 else MvPolynomial.X (m / 8) ^ 8) else 0 := by
  have h := artTower_coeff_pow_two_pow (combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) 3 m
  rw [show (2 : ℕ) ^ 3 = 8 by norm_num] at h
  rw [h, combQI_coeff_R]
  split_ifs <;> simp

/-- `[v^{k+1}] T = [v^{k+1}] R⁸ + [v^k] R⁸`. -/
theorem combQI_T_coeff_succ (k : ℕ) :
    coeff (k + 1) combQI_T =
      coeff (k + 1) ((combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) ^ 8) +
        coeff k ((combI2_R fun j ↦ (MvPolynomial.X j : 𝕄)) ^ 8) := by
  rw [combQI_T_eq, map_sub, add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_one]
  simp

/-- `[v] T = 1`. -/
theorem combQI_T_coeff_one : coeff 1 combQI_T = 1 := by
  have h := combQI_T_coeff_succ 0
  rw [combQI_coeff_R_pow, combQI_coeff_R_pow] at h
  simpa using h

/-- `[v^{8j}] T = B_j⁸` for `j ≥ 1`. -/
theorem combQI_T_coeff_mul (j : ℕ) (hj : 1 ≤ j) :
    coeff (8 * j) combQI_T = MvPolynomial.X j ^ 8 := by
  obtain ⟨k, hk⟩ : ∃ k, 8 * j = k + 1 := ⟨8 * j - 1, by omega⟩
  rw [hk, combQI_T_coeff_succ, combQI_coeff_R_pow, combQI_coeff_R_pow, ← hk]
  have h1 : ¬ 8 ∣ k := by omega
  have h2 : 8 * j / 8 = j := by omega
  have h3 : j ≠ 0 := by omega
  simp [h1, h2, h3]

/-- `[v^{8j+1}] T = B_j⁸` for `j ≥ 1`. -/
theorem combQI_T_coeff_mul_add_one (j : ℕ) (hj : 1 ≤ j) :
    coeff (8 * j + 1) combQI_T = MvPolynomial.X j ^ 8 := by
  rw [combQI_T_coeff_succ, combQI_coeff_R_pow, combQI_coeff_R_pow]
  have h1 : ¬ 8 ∣ 8 * j + 1 := by omega
  have h2 : 8 * j / 8 = j := by omega
  have h3 : j ≠ 0 := by omega
  simp [h1, h2, h3]

/-- The other coefficients of `T` vanish: `[v^k] T = 0` unless `k = 1` or `k = 8j`, `8j + 1`
with `j ≥ 1`. -/
theorem combQI_T_coeff_eq_zero (k : ℕ) (h0 : k = 0 ∨ (k % 8 ≠ 0 ∧ k % 8 ≠ 1)) :
    coeff k combQI_T = 0 := by
  rcases h0 with rfl | ⟨h0, h1⟩
  · rw [coeff_zero_eq_constantCoeff_apply, combQI_T_constantCoeff]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [combQI_T_coeff_succ, combQI_coeff_R_pow, combQI_coeff_R_pow]
    have h2 : ¬ 8 ∣ i + 1 := by omega
    have h3 : ¬ 8 ∣ i := by omega
    simp [h2, h3]

/-! ## The inverse series `V` -/

/-- `[v] T` is a unit. -/
theorem combQI_T_isUnit : IsUnit (coeff 1 combQI_T) := by
  rw [combQI_T_coeff_one]
  exact isUnit_one

/-- `V = T⁻¹`, the compositional inverse of `T` (Mathlib's `substInvOfIsUnit`, with the unit
`[v] T = 1`). -/
noncomputable def combQI_V : PowerSeries 𝕄 := combQI_T.substInvOfIsUnit combQI_T_isUnit

/-- `V` is Mathlib's compositional inverse of `T`. -/
theorem combQI_V_eq : combQI_V = combQI_T.substInvOfIsUnit combQI_T_isUnit := rfl

/-- `V(0) = 0`. -/
theorem combQI_V_constantCoeff : constantCoeff combQI_V = 0 := by
  rw [combQI_V_eq]
  exact constantCoeff_substInvOfIsUnit _ _

/-- **`T(V(t)) = t`.** -/
theorem combQI_T_subst_V : (combQI_T.subst combQI_V : PowerSeries 𝕄) = X := by
  rw [combQI_V_eq]
  exact subst_substInvOfIsUnit_right combQI_T combQI_T_constantCoeff combQI_T_isUnit

/-- **`V(T(v)) = v`.** -/
theorem combQI_V_subst_T : (combQI_V.subst combQI_T : PowerSeries 𝕄) = X := by
  rw [combQI_V_eq]
  exact subst_substInvOfIsUnit_left combQI_T combQI_T_constantCoeff combQI_T_isUnit

/-- **`v_1 = 1`.** -/
theorem combQI_V_coeff_one : coeff 1 combQI_V = 1 := by
  have h := congrArg (coeff 1) combQI_T_subst_V
  rw [modTwo_coeff_subst _ _ combQI_V_constantCoeff, Finset.sum_range_succ,
    Finset.sum_range_one, coeff_zero_eq_constantCoeff_apply, combQI_T_constantCoeff, zero_mul,
    zero_add, combQI_T_coeff_one, one_mul, pow_one, coeff_one_X] at h
  exact h

/-! ## The recursion for the coefficients of `V` -/

/-- A sum over `k < 8M` in blocks of length eight. -/
theorem combQI_V_sum_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ k ∈ Finset.range (8 * M), f k =
      ∑ j ∈ Finset.range M, ∑ x ∈ Finset.range 8, f (8 * j + x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 8 * (M + 1) = 8 * M + 8 by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun j ↦ ∑ x ∈ Finset.range 8, f (8 * j + x)) M]

/-- A block `8j ≤ k < 8j + 8`, `j ≥ 1`, of the sum `Σ_k T_k g(k)`: only `k = 8j` and
`k = 8j + 1` contribute, with coefficient `B_j⁸`. -/
theorem combQI_T_block (g : ℕ → 𝕄) (j : ℕ) (hj : 1 ≤ j) :
    ∑ x ∈ Finset.range 8, coeff (8 * j + x) combQI_T * g (8 * j + x) =
      MvPolynomial.X j ^ 8 * (g (8 * j) + g (8 * j + 1)) := by
  have h2 : ∀ x, 2 ≤ x → x < 8 → coeff (8 * j + x) combQI_T = 0 := fun x h1 h2 ↦
    combQI_T_coeff_eq_zero _ (Or.inr ⟨by omega, by omega⟩)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  rw [combQI_T_coeff_mul j hj, combQI_T_coeff_mul_add_one j hj, h2 2 (by norm_num) (by norm_num),
    h2 3 (by norm_num) (by norm_num), h2 4 (by norm_num) (by norm_num),
    h2 5 (by norm_num) (by norm_num), h2 6 (by norm_num) (by norm_num),
    h2 7 (by norm_num) (by norm_num)]
  ring

/-- The block `k < 8` of the sum `Σ_k T_k g(k)`: only `k = 1` contributes. -/
theorem combQI_T_block_zero (g : ℕ → 𝕄) :
    ∑ x ∈ Finset.range 8, coeff (8 * 0 + x) combQI_T * g (8 * 0 + x) = g 1 := by
  have h2 : ∀ x, 2 ≤ x → x < 8 → coeff x combQI_T = 0 := fun x h1 h2 ↦
    combQI_T_coeff_eq_zero _ (Or.inr ⟨by omega, by omega⟩)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero]
  rw [combQI_T_coeff_eq_zero 0 (Or.inl rfl), combQI_T_coeff_one, h2 2 (by norm_num) (by norm_num),
    h2 3 (by norm_num) (by norm_num), h2 4 (by norm_num) (by norm_num),
    h2 5 (by norm_num) (by norm_num), h2 6 (by norm_num) (by norm_num),
    h2 7 (by norm_num) (by norm_num)]
  ring

/-- **The recursion for `V = T⁻¹`**: for `n ≥ 2`,
`v_n = Σ_{j ≥ 1} B_j⁸ [tⁿ](V^{8j} + V^{8j+1})`; only `1 ≤ j ≤ n/8` contribute. -/
theorem combQI_V_rec (n : ℕ) (hn : 2 ≤ n) :
    coeff n combQI_V = ∑ j ∈ Finset.Icc 1 (n / 8),
      MvPolynomial.X j ^ 8 *
        (coeff n (combQI_V ^ (8 * j)) + coeff n (combQI_V ^ (8 * j + 1))) := by
  have hchar : CharP 𝕄 2 := inferInstance
  -- the coefficient of `tⁿ` in `T(V)` as a sum over `k < 8 (n/8 + 1)`
  have hsub : coeff n (combQI_T.subst combQI_V : PowerSeries 𝕄) =
      ∑ k ∈ Finset.range (8 * (n / 8 + 1)), coeff k combQI_T * coeff n (combQI_V ^ k) := by
    rw [modTwo_coeff_subst _ _ combQI_V_constantCoeff]
    refine Finset.sum_subset (fun k hk ↦ ?_) (fun k _ hk ↦ ?_)
    · rw [Finset.mem_range] at hk ⊢
      omega
    · rw [Finset.mem_range, not_lt] at hk
      rw [modTwo_coeff_pow_of_lt _ combQI_V_constantCoeff (by omega), mul_zero]
  rw [combQI_T_subst_V, coeff_X, combQI_V_sum_blocks, Finset.sum_range_succ',
    combQI_T_block_zero (fun k ↦ coeff n (combQI_V ^ k)), pow_one] at hsub
  simp only [show n ≠ 1 by omega, ↓reduceIte] at hsub
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hsum : ∑ j ∈ Finset.range (n / 8), ∑ x ∈ Finset.range 8,
      coeff (8 * (j + 1) + x) combQI_T * coeff n (combQI_V ^ (8 * (j + 1) + x)) =
        ∑ j ∈ Finset.range (n / 8), MvPolynomial.X (1 + j) ^ 8 *
          (coeff n (combQI_V ^ (8 * (1 + j))) + coeff n (combQI_V ^ (8 * (1 + j) + 1))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [combQI_T_block (fun k ↦ coeff n (combQI_V ^ k)) (j + 1) (by omega), add_comm j 1]
  rw [hsum] at hsub
  exact (CharTwo.add_eq_zero.mp hsub.symm).symm

/-! ## The weight bound -/

/-- Weights of powers: `7 wt(p) ≤ c` gives `7 wt(p^k) ≤ k c`. -/
theorem combQI_Wt_pow {c : ℕ} {p : 𝕄} (hp : combI2_Wt c p) (k : ℕ) :
    combI2_Wt (k * c) (p ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact combI2_Wt_one _
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact combI2_Wt_mul ih hp

/-- Truncated slope bound for powers: if `7 wt(F_i) ≤ 8 i` for `i < N`, the same holds for
the coefficients of `F^k` of index `< N`. -/
theorem combQI_Wt_coeff_pow {F : PowerSeries 𝕄} {N : ℕ}
    (hF : ∀ i < N, combI2_Wt (8 * i) (coeff i F)) (k : ℕ) :
    ∀ i < N, combI2_Wt (8 * i) (coeff i (F ^ k)) := by
  induction k with
  | zero =>
    intro i _
    rw [pow_zero, coeff_one]
    split_ifs
    · exact combI2_Wt_one _
    · exact combI2_Wt_zero _
  | succ k ih =>
    intro i hi
    rw [pow_succ, coeff_mul]
    refine combI2_Wt_sum _ fun p hp ↦ ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have e : 8 * i = 8 * p.1 + 8 * p.2 := by rw [← h]; ring
    rw [e]
    exact combI2_Wt_mul (ih p.1 (by omega)) (hF p.2 (by omega))

/-- **The weight bound** `wt(v_n) ≤ (8/7)(n - 1)` for the coefficients of `V = T⁻¹`
(`n ≥ 1`), in the form `7 wt(v_n) ≤ 8 (n - 1)`. -/
theorem combQI_V_Wt (n : ℕ) (hn : 1 ≤ n) : combI2_Wt (8 * (n - 1)) (coeff n combQI_V) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [combQI_V_coeff_one]
      exact combI2_Wt_one _
    · -- `V = t Ṽ`, and `7 wt(ṽ_i) ≤ 8 i` for `i < n - 1` by induction
      obtain ⟨W, hW⟩ := PowerSeries.X_dvd_iff.mpr combQI_V_constantCoeff
      have hWi : ∀ i < n - 1, combI2_Wt (8 * i) (coeff i W) := by
        intro i hi
        have h := ih (i + 1) (by omega) (by omega)
        rwa [hW, coeff_succ_X_mul, Nat.add_sub_cancel] at h
      -- `7 wt([tⁿ] V^k) ≤ 8 (n - k)` for `2 ≤ k ≤ n`
      have hpow : ∀ k, 2 ≤ k → k ≤ n →
          combI2_Wt (8 * (n - k)) (coeff n (combQI_V ^ k)) := by
        intro k hk2 hkn
        rw [hW, mul_pow, coeff_X_pow_mul']
        simp only [hkn, ↓reduceIte]
        exact combQI_Wt_coeff_pow hWi k (n - k) (by omega)
      rw [combQI_V_rec n h2]
      refine combI2_Wt_sum _ fun j hj ↦ ?_
      obtain ⟨hj1, hj8⟩ := Finset.mem_Icc.mp hj
      have h8 : 8 * j ≤ n := by omega
      have hX : combI2_Wt (8 * (7 * j)) (MvPolynomial.X j ^ 8 : 𝕄) :=
        combQI_Wt_pow (combI2_Wt_X j) 8
      have hA : combI2_Wt (8 * (n - 8 * j)) (coeff n (combQI_V ^ (8 * j))) :=
        hpow _ (by omega) h8
      have hB : combI2_Wt (8 * (n - 8 * j)) (coeff n (combQI_V ^ (8 * j + 1))) := by
        rcases Nat.lt_or_ge n (8 * j + 1) with hlt | hge
        · rw [modTwo_coeff_pow_of_lt _ combQI_V_constantCoeff hlt]
          exact combI2_Wt_zero _
        · exact combI2_Wt_mono (by omega) (hpow _ (by omega) hge)
      exact combI2_Wt_mono (by omega) (combI2_Wt_mul hX (combI2_Wt_add hA hB))

/-- **`wt(v_n) ≤ (8/7)(n - 1)`** for the weighted total degree with `wt(B_i) = i`
(`n ≥ 1`). -/
theorem combQI_V_weight (n : ℕ) (hn : 1 ≤ n) :
    7 * (coeff n combQI_V).weightedTotalDegree (fun i : ℕ ↦ i) ≤ 8 * (n - 1) :=
  combI2_wdeg_le (combQI_V_Wt n hn)

end Ising3D
