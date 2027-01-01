import Ising.PaperII.ClosedForms.Onsager.Log

/-!
# Stage NoGoH, part 2: the coefficients of a series of Onsager's shape

A series of Onsager's shape (`noGoH_OnsagerShape`, `NoGoHDefs`) is

`F = c + α (log(1 + z²) - log(1 - z²)) + Σ_i w_i (⟨log P_i⟩ - 2 log(1 + z²))`,
`P_i = noGoH_sym (a i) = (1 + z²)² - 2z(1 - z²) a_i`,

where `⟨·⟩` is the torus mean (the constant term in the angles, `noGoH_ct`). This file
computes `j [z^j] F` for `1 ≤ j ≤ 12` in terms of the moments
`M_n = Σ_i w_i ⟨a_iⁿ⟩` (`noGoH_mom w a n`):

`j [z^j] F = α ℓ_j + Σ_{n = 1}^{j} T_{j,n} M_n` (`noGoH_coeff_shape`),

where `ℓ_j = j [z^j] log cosh 2K` is `4` for `j ≡ 2 (mod 4)` and `0` otherwise
(`noGoH_coeff_logCosh`), and `T_{j,n}` (`noGoH_tab j n`) is the coefficient of `aⁿ` in the
polynomial `λ_j` of `NoGoHLog` (`T_{j,n} = -(j/n) [z^j] Wⁿ` for `n ≥ 1`,
`W = 2z(1 - z²)/(1 + z²)²`). The constant terms `T_{j,0}` of the `λ_j` cancel against
`2 j [z^j] log(1 + z²)` (`noGoH_coeff_two_logPlus`), so that the total weight `Σ_i w_i` does
not occur.

No hypothesis on the weights or on the `a_i` is used in this file, and no coefficient of the
Ising model.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The series `log(1 ± z²)` -/

/-- The coefficients of `log(1 + s z²)`: `(-1)^{k+1} s^k / k` at `z^{2k}`, `k ≥ 1`, and `0`
at `z⁰` and at the odd powers. -/
theorem noGoH_coeff_log_sq (s : ℂ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n) ((PowerSeries.log ℂ).subst
      (MvPowerSeries.C s * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2)) =
      if n ≠ 0 ∧ Even n then (-1 : ℂ) ^ (n / 2 + 1) * s ^ (n / 2) / ((n / 2 : ℕ) : ℂ)
      else 0 := by
  classical
  have hU : MvPowerSeries.constantCoeff
      (MvPowerSeries.C s * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) = 0 := by
    simp
  rw [cubAA_coeff_log_subst hU, Finsupp.degree_single]
  have hpow : ∀ k : ℕ, MvPowerSeries.coeff (Finsupp.single 0 n)
      ((MvPowerSeries.C s * (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) ^ k) =
      if n = 2 * k then s ^ k else 0 := by
    intro k
    rw [mul_pow, ← map_pow, ← pow_mul, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
    simp only [(Finsupp.single_injective (0 : Fin 1)).eq_iff, mul_ite, mul_one, mul_zero]
  simp only [hpow]
  split_ifs with h
  · obtain ⟨h0, k, hk⟩ := h
    have hk2 : n / 2 = k := by omega
    rw [hk2, Finset.sum_eq_single k]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      push_cast
      ring
    · intro i _ hi
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
    · intro hk3
      exact absurd (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hk3
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_), mul_zero]
    intro h2
    exact h ⟨by omega, k, by omega⟩

/-- The coefficients of `log(1 + z²)`: `(-1)^{k+1} / k` at `z^{2k}`, `k ≥ 1`. -/
theorem noGoH_coeff_logPlus (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n) noGoH_logPlus =
      if n ≠ 0 ∧ Even n then (-1 : ℂ) ^ (n / 2 + 1) / ((n / 2 : ℕ) : ℂ) else 0 := by
  have h := noGoH_coeff_log_sq 1 n
  rw [map_one, one_mul] at h
  rw [noGoH_logPlus, h]
  simp only [one_pow, mul_one]

/-- The coefficients of `log(1 - z²)`: `-1 / k` at `z^{2k}`, `k ≥ 1`. -/
theorem noGoH_coeff_logMinus (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n) noGoH_logMinus =
      if n ≠ 0 ∧ Even n then -1 / ((n / 2 : ℕ) : ℂ) else 0 := by
  have h := noGoH_coeff_log_sq (-1) n
  rw [map_neg, map_one, neg_one_mul] at h
  rw [noGoH_logMinus, h]
  refine if_congr Iff.rfl ?_ rfl
  rw [← pow_add]
  have h2 : n / 2 + 1 + n / 2 = 2 * (n / 2) + 1 := by ring
  rw [h2, pow_succ, pow_mul]
  norm_num

/-- **The coefficients of `log cosh 2K = log(1 + z²) - log(1 - z²)`**, `z = tanh K`:
`j [z^j] log cosh 2K` is `4` for `j ≡ 2 (mod 4)` and `0` otherwise
(`log cosh 2K = 2 Σ_{k odd} z^{2k} / k`). -/
theorem noGoH_coeff_logCosh (j : ℕ) :
    (j : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j) (noGoH_logPlus - noGoH_logMinus) =
      if j % 4 = 2 then 4 else 0 := by
  rw [map_sub, noGoH_coeff_logPlus, noGoH_coeff_logMinus]
  by_cases h : j ≠ 0 ∧ Even j
  · obtain ⟨h0, k, hk⟩ := h
    have hk2 : j / 2 = k := by omega
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, k, hk⟩),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨h0, k, hk⟩), hk2, hk]
    rcases Nat.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
    · have h1 : (-1 : ℂ) ^ (k + 1) = -1 := by
        rw [hl, ← two_mul, pow_succ, pow_mul]
        norm_num
      rw [h1, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      push_cast
      field_simp
      ring
    · have h1 : (-1 : ℂ) ^ (k + 1) = 1 := by
        rw [hl, show 2 * l + 1 + 1 = 2 * (l + 1) by ring, pow_mul]
        norm_num
      rw [h1, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      push_cast
      field_simp
      ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h),
      sub_zero, mul_zero, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    intro h2
    exact h ⟨by omega, (Nat.even_iff).2 (by omega)⟩

/-! ### The constant term in the angles -/

/-- The constant term `⟨x⟩` of a Laurent polynomial in the angles (its torus mean), as a
`ℂ`-linear functional. -/
noncomputable def noGoH_ct (m : ℕ) : onsager_Angle m →ₗ[ℂ] ℂ where
  toFun x := x.coeff 0
  map_add' x y := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c x := by
    rw [AddMonoidAlgebra.coeff_smul_apply]
    rfl

/-- `noGoH_ct m x` is the coefficient of `z⁰` in `x`. -/
theorem noGoH_ct_apply {m : ℕ} (x : onsager_Angle m) : noGoH_ct m x = x.coeff 0 := rfl

/-- `⟨n x⟩ = n ⟨x⟩` for a natural number `n`. -/
theorem noGoH_ct_natCast_mul {m : ℕ} (n : ℕ) (x : onsager_Angle m) :
    noGoH_ct m ((n : onsager_Angle m) * x) = (n : ℂ) * noGoH_ct m x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- `⟨n x⟩ = n ⟨x⟩` for a numeral `n`. -/
theorem noGoH_ct_ofNat_mul {m : ℕ} (n : ℕ) [n.AtLeastTwo] (x : onsager_Angle m) :
    noGoH_ct m ((ofNat(n) : onsager_Angle m) * x) = (ofNat(n) : ℂ) * noGoH_ct m x := by
  rw [← Nat.cast_ofNat (R := onsager_Angle m), noGoH_ct_natCast_mul, Nat.cast_ofNat]

/-- `⟨1⟩ = 1`. -/
theorem noGoH_ct_one (m : ℕ) : noGoH_ct m 1 = 1 := AddMonoidAlgebra.coeff_one_zero

/-- `⟨n⟩ = n` for a numeral `n`. -/
theorem noGoH_ct_ofNat (m : ℕ) (n : ℕ) [n.AtLeastTwo] :
    noGoH_ct m (ofNat(n) : onsager_Angle m) = (ofNat(n) : ℂ) := by
  have h := noGoH_ct_ofNat_mul n (1 : onsager_Angle m)
  rwa [mul_one, noGoH_ct_one, mul_one] at h

/-! ### The table of coefficients -/

/-- The table `T_{j,n}`, `1 ≤ j ≤ 12`: the coefficient of `aⁿ` in the polynomial
`λ_j = [z^j] z d/dz log((1 + z²)² - 2z(1 - z²) a)` (`noGoH_lam_one`, …, `noGoH_lam_twelve`);
`0` outside the listed entries. For `n ≥ 1`, `T_{j,n} = -(j/n) [z^j] Wⁿ` with
`W = 2z(1 - z²)/(1 + z²)²`. -/
def noGoH_tab : ℕ → ℕ → ℤ
  | 1, 1 => -2
  | 2, 0 => 4
  | 2, 2 => -4
  | 3, 1 => 18
  | 3, 3 => -8
  | 4, 0 => -4
  | 4, 2 => 48
  | 4, 4 => -16
  | 5, 1 => -50
  | 5, 3 => 120
  | 5, 5 => -32
  | 6, 0 => 4
  | 6, 2 => -228
  | 6, 4 => 288
  | 6, 6 => -64
  | 7, 1 => 98
  | 7, 3 => -784
  | 7, 5 => 672
  | 7, 7 => -128
  | 8, 0 => -4
  | 8, 2 => 704
  | 8, 4 => -2368
  | 8, 6 => 1536
  | 8, 8 => -256
  | 9, 1 => -162
  | 9, 3 => 3312
  | 9, 5 => -6624
  | 9, 7 => 3456
  | 9, 9 => -512
  | 10, 0 => 4
  | 10, 2 => -1700
  | 10, 4 => 12640
  | 10, 6 => -17600
  | 10, 8 => 7680
  | 10, 10 => -1024
  | 11, 1 => 242
  | 11, 3 => -10648
  | 11, 5 => 42592
  | 11, 7 => -45056
  | 11, 9 => 16896
  | 11, 11 => -2048
  | 12, 0 => -4
  | 12, 2 => 3504
  | 12, 4 => -50832
  | 12, 6 => 132096
  | 12, 8 => -112128
  | 12, 10 => 36864
  | 12, 12 => -4096
  | _, _ => 0

/-- **The torus mean of the logarithm of Onsager's symbol**, coefficient by coefficient: for
`1 ≤ j ≤ 12`, `j [z^j] ⟨log P⟩ = Σ_{n ≤ j} T_{j,n} ⟨aⁿ⟩`. No hypothesis on `a`. -/
theorem noGoH_coeff_torusMean_log_sym {m : ℕ} (a : onsager_Angle m) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ 12) :
    (j : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j)
      (onsager_torusMean (onsager_log (noGoH_sym a))) =
      ∑ n ∈ Finset.range (j + 1), (noGoH_tab j n : ℂ) * noGoH_ct m (a ^ n) := by
  rw [onsager_lg_coeff_torusMean, ← noGoH_ct_apply, ← noGoH_ct_natCast_mul, ← noGoH_lam_eq]
  interval_cases j
  all_goals simp only [noGoH_lam_one, noGoH_lam_two, noGoH_lam_three, noGoH_lam_four,
    noGoH_lam_five, noGoH_lam_six, noGoH_lam_seven, noGoH_lam_eight, noGoH_lam_nine,
    noGoH_lam_ten, noGoH_lam_eleven, noGoH_lam_twelve]
  all_goals simp only [map_add, map_sub, map_neg, noGoH_ct_ofNat_mul, noGoH_ct_ofNat]
  all_goals simp only [Finset.sum_range_succ, Finset.sum_range_zero, noGoH_tab]
  all_goals simp only [pow_zero, pow_one, noGoH_ct_one]
  all_goals push_cast
  all_goals ring

/-- The constant terms of the table are the coefficients of `2 log(1 + z²)`:
`2 j [z^j] log(1 + z²) = T_{j,0}` for `1 ≤ j ≤ 12`. -/
theorem noGoH_coeff_two_logPlus {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 12) :
    (j : ℂ) * ((2 : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j) noGoH_logPlus) =
      (noGoH_tab j 0 : ℂ) := by
  rw [noGoH_coeff_logPlus]
  interval_cases j
  all_goals norm_num [noGoH_tab, Nat.even_iff]

/-- **One term of Onsager's shape**, coefficient by coefficient: for `1 ≤ j ≤ 12`,
`j [z^j] (⟨log P⟩ - 2 log(1 + z²)) = Σ_{n = 1}^{j} T_{j,n} ⟨aⁿ⟩`
(this is `j [z^j] ⟨log(1 - W a)⟩`). No hypothesis on `a`. -/
theorem noGoH_coeff_term {m : ℕ} (a : onsager_Angle m) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 12) :
    (j : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j)
      (onsager_torusMean (onsager_log (noGoH_sym a)) - (2 : ℂ) • noGoH_logPlus) =
      ∑ n ∈ Finset.range j, (noGoH_tab j (n + 1) : ℂ) * (a ^ (n + 1)).coeff 0 := by
  rw [map_sub, mul_sub, noGoH_coeff_torusMean_log_sym a hj1 hj, MvPowerSeries.coeff_smul,
    noGoH_coeff_two_logPlus hj1 hj, Finset.sum_range_succ', pow_zero,
    noGoH_ct_one, mul_one, add_sub_cancel_right]
  rfl

/-! ### The moments and the coefficients of the shape -/

/-- The moments `M_n = Σ_i w_i ⟨a_iⁿ⟩` of the data `(w, a)` of a series of Onsager's shape
(a complex number; it is real when the `a_i` are real on the torus). -/
noncomputable def noGoH_mom {m k : ℕ} (w : Fin k → ℝ) (a : Fin k → onsager_Angle m) (n : ℕ) :
    ℂ :=
  ∑ i, (w i : ℂ) * ((a i) ^ n).coeff 0

/-- **The coefficients of a series of Onsager's shape.** For `1 ≤ j ≤ 12`,
`j [z^j] F = α ℓ_j + Σ_{n = 1}^{j} T_{j,n} M_n` with `ℓ_j = 4` for `j ≡ 2 (mod 4)` and `0`
otherwise. No hypothesis on the weights or on the `a_i`. -/
theorem noGoH_coeff_shape {m k : ℕ} (c : ℂ) (α : ℝ) (w : Fin k → ℝ)
    (a : Fin k → onsager_Angle m) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ 12) :
    (j : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j)
      (MvPowerSeries.C c + (α : ℂ) • (noGoH_logPlus - noGoH_logMinus) +
        ∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoH_sym (a i))) - (2 : ℂ) • noGoH_logPlus)) =
      (α : ℂ) * (if j % 4 = 2 then 4 else 0) +
        ∑ n ∈ Finset.range j, (noGoH_tab j (n + 1) : ℂ) * noGoH_mom w a (n + 1) := by
  have hne : (Finsupp.single (0 : Fin 1) j) ≠ 0 := by
    intro h
    rw [Finsupp.single_eq_zero] at h
    omega
  have h1 : (j : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j)
      ((α : ℂ) • (noGoH_logPlus - noGoH_logMinus)) =
      (α : ℂ) * (if j % 4 = 2 then 4 else 0) := by
    rw [MvPowerSeries.coeff_smul, mul_left_comm, noGoH_coeff_logCosh]
  have h2 : (j : ℂ) * MvPowerSeries.coeff (Finsupp.single 0 j)
      (∑ i, ((w i : ℝ) : ℂ) •
          (onsager_torusMean (onsager_log (noGoH_sym (a i))) - (2 : ℂ) • noGoH_logPlus)) =
      ∑ n ∈ Finset.range j, (noGoH_tab j (n + 1) : ℂ) * noGoH_mom w a (n + 1) := by
    rw [map_sum, Finset.mul_sum]
    simp only [noGoH_mom, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPowerSeries.coeff_smul, mul_left_comm, noGoH_coeff_term (a i) hj1 hj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [map_add, map_add, MvPowerSeries.coeff_C, ite_eq_right_of_eq_false _ _ (eq_false hne),
    zero_add, mul_add, h1, h2]

end Ising3D
