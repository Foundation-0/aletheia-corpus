import Ising.PaperII.Moments.Recovery.Box
import Ising.PaperII.Moments.Recovery.Residue
import Ising.PaperII.Moments.Transforms.Binom

/-!
# Stage ExAF: coefficient heights of the moment polynomials `C_n` and `B_n`

Source: Theorem ons:height, clause (ons:height-bound) (tex 569-571, inventory entry J36 (c)),
Th. field:global, clause (field:height) for `B_n` (tex 728-731, J53 (h)), and their proofs in the
appendix "Moment polynomials, height bounds and the global product" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (tex 3923-3933 and
3939-3942, entries J102, J103, J105, J106).

* `exAF_ht_laurent`: "completing the nonnegative binomial sum to the Laurent expansion of
  `(2 + x + x⁻¹)^n`";
* `exAF_C_bound` (J102, (ons:C-bound)): `max_{|y|=1} |C_n(y)| ≤ (2 + 34 + 34⁻¹)^n < 37^n`, and
  every coefficient of `C_n` is less than `37^n` in absolute value (Cauchy);
* `exAF_B_coeff_chain` (J103): `|[y^k] B_n| < 37^n Σ_{j ≤ k} binom(n+j-1, j) = 37^n binom(n+k, k)
  ≤ 37^n binom(3n, n) ≤ (37 · 27/4)^n = (999/4)^n < 2^{8n}` for `0 ≤ k ≤ 2n`;
* `exAF_D_bound` (J105): `|C_n(y)| ≤ (2/11) 37^n` on the closed unit disc (maximum modulus) and
  `|B_n(y)| ≤ (2/11) 111^n` on the circle `|y| = 2/3`;
* `exAF_B_coeff_le`, `exAF_height` (J106, (field:B-height-proof); J36 (c); J53 (h) for `B_n`):
  `|[y^k] B_n| ≤ (2/11) (999/4)^n < 2^{8n-1} < 2^{8n} ≤ 2^{9n-1}`.

The moment polynomial `C_n` is the paper's `D_n` (their equality on tori is J75, stage ExAI);
the bound `(2/11) 37^n` is obtained here from `|q_m(y)| ≤ 34^m/11` and the binomial sum, the
paper obtaining it from Cauchy's estimate for `D_L` in the variable `ξ` on `|ξ| ≤ 1/37`.

Nothing is evaluated at numerals: all statements are for every `n ≥ 1`.
-/

set_option autoImplicit false

namespace Ising3D

open Polynomial

/-- "Completing the nonnegative binomial sum to the Laurent expansion of `(2 + x + x⁻¹)^n`"
(tex 3925): for `x > 0`,
`binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m) x^m ≤ (2 + x + x⁻¹)^n`. -/
theorem exAF_ht_laurent (n : ℕ) (x : ℝ) (hx : 0 < x) :
    (n.centralBinom : ℝ) + ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * x ^ m ≤
      (2 + x + x⁻¹) ^ n := by
  have hxn : 0 < x ^ n := pow_pos hx n
  have h1 : (x + 1) ^ (2 * n) = x ^ n * (2 + x + x⁻¹) ^ n := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
    ring
  have h2 : (x + 1) ^ (2 * n) =
      ∑ j ∈ Finset.range (n + (n + 1)), (Nat.choose (2 * n) j : ℝ) * x ^ j := by
    rw [add_pow, show n + (n + 1) = 2 * n + 1 by ring]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
  have h3 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h4 : x ^ n * ((n.centralBinom : ℝ) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * x ^ m) =
      ∑ m ∈ Finset.range (n + 1), (Nat.choose (2 * n) (n + m) : ℝ) * x ^ (n + m) := by
    rw [h3, Finset.sum_insert (by simp), mul_add, Finset.mul_sum, add_zero, Nat.centralBinom]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
  have h5 : ∑ m ∈ Finset.range (n + 1), (Nat.choose (2 * n) (n + m) : ℝ) * x ^ (n + m) ≤
      (x + 1) ^ (2 * n) := by
    rw [h2, Finset.sum_range_add (fun j ↦ (Nat.choose (2 * n) j : ℝ) * x ^ j) n (n + 1)]
    have h6 : 0 ≤ ∑ j ∈ Finset.range n, (Nat.choose (2 * n) j : ℝ) * x ^ j :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  rw [← h4, h1] at h5
  exact le_of_mul_le_mul_left h5 hxn

/-- The value of `C_n` at a complex point: `C_n(y) = ½ binom(2n, n) + Σ_m binom(2n, n+m) q_m(y)`
(ons:moment-poly). -/
theorem exAF_ht_C_aeval (n : ℕ) (y : ℂ) :
    aeval y (exAE_C n) = ((n.centralBinom / 2 : ℕ) : ℂ) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℂ) * aeval y (exAE_q m) := by
  have hc : ∀ k : ℕ, aeval y (C ((k : ℕ) : ℤ)) = (k : ℂ) := fun k ↦ by
    rw [aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast]
  rw [exAE_C, map_add, map_sum, hc]
  exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by rw [map_mul, hc])

/-- If `|q_m(y)| ≤ c · 34^m` for `1 ≤ m ≤ n`, with `0 ≤ c`, then
`|C_n(y)| ≤ ½ binom(2n, n) + c Σ_{m=1}^{n} binom(2n, n+m) 34^m`. -/
theorem exAF_ht_C_norm_le (n : ℕ) (y : ℂ) (c : ℝ)
    (hq : ∀ m ∈ Finset.Icc 1 n, ‖aeval y (exAE_q m)‖ ≤ c * 34 ^ m) :
    ‖aeval y (exAE_C n)‖ ≤ (n.centralBinom : ℝ) / 2 +
      c * ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * 34 ^ m := by
  rw [exAF_ht_C_aeval]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_natCast]
    exact Nat.cast_div_le
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [norm_mul, Complex.norm_natCast]
    calc (Nat.choose (2 * n) (n + m) : ℝ) * ‖aeval y (exAE_q m)‖
        ≤ (Nat.choose (2 * n) (n + m) : ℝ) * (c * 34 ^ m) :=
          mul_le_mul_of_nonneg_left (hq m hm) (Nat.cast_nonneg _)
      _ = c * ((Nat.choose (2 * n) (n + m) : ℝ) * 34 ^ m) := by ring

/-- **(ons:C-bound), first inequality** (tex 3923-3925): `|C_n(y)| ≤ (2 + 34 + 34⁻¹)^n` on the
unit circle. -/
theorem exAF_C_norm_le (n : ℕ) (y : ℂ) (hy : ‖y‖ = 1) :
    ‖aeval y (exAE_C n)‖ ≤ (2 + 34 + 1 / 34) ^ n := by
  have h1 := exAF_ht_C_norm_le n y 1 fun m _ ↦ by
    rw [one_mul]
    exact exAF_q_bound m y hy
  have h2 := exAF_ht_laurent n 34 (by norm_num)
  have h3 : (0 : ℝ) ≤ n.centralBinom := Nat.cast_nonneg _
  rw [one_mul] at h1
  rw [one_div]
  linarith

/-- **(ons:C-bound), second inequality:** `(2 + 34 + 34⁻¹)^n < 37^n` for `n ≥ 1`. -/
theorem exAF_C_const (n : ℕ) (hn : 1 ≤ n) : (2 + 34 + 1 / 34 : ℝ) ^ n < 37 ^ n :=
  pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- "Cauchy's estimate bounds each coefficient of `C_n` by `37^n`" (tex 3926), strictly. -/
theorem exAF_C_coeff_lt (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((exAE_C n).coeff k : ℤ) : ℝ)| < 37 ^ n := by
  have h := exAF_cauchy_int (exAE_C n) 1 ((2 + 34 + 1 / 34) ^ n) one_pos
    (fun y hy ↦ exAF_C_norm_le n y hy) k
  rw [one_pow, div_one] at h
  exact h.trans_lt (exAF_C_const n hn)

/-- **(ons:C-bound), tex 3923-3926 (J102).** For `n ≥ 1`:
`max_{|y|=1} |C_n(y)| ≤ (2 + 34 + 34⁻¹)^n < 37^n`, and every coefficient of `C_n` is less than
`37^n` in absolute value. -/
theorem exAF_C_bound (n : ℕ) (hn : 1 ≤ n) :
    (∀ y : ℂ, ‖y‖ = 1 → ‖aeval y (exAE_C n)‖ ≤ (2 + 34 + 1 / 34) ^ n) ∧
    (2 + 34 + 1 / 34 : ℝ) ^ n < 37 ^ n ∧
    ∀ k : ℕ, |(((exAE_C n).coeff k : ℤ) : ℝ)| < 37 ^ n :=
  ⟨fun y hy ↦ exAF_C_norm_le n y hy, exAF_C_const n hn, fun k ↦ exAF_C_coeff_lt n hn k⟩

/-- "Expanding `(1-y)^{-n}` at zero" (tex 3927):
`[y^k] B_n = Σ_{j=0}^{k} binom(n+j-1, j) [y^{k-j}] C_n` for `n ≥ 1`. -/
theorem exAF_B_coeff_eq (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    (exAE_B n).coeff k =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℤ) * (exAE_C n).coeff (k - j) :=
  exAF_coeff_div_one_sub_pow n (exAE_C n) (exAE_B n) (exAE_height_divisibility n hn).1 k

/-- The first inequality of the chain of tex 3927-3930:
`|[y^k] B_n| < 37^n Σ_{j=0}^{k} binom(n+j-1, j)`. -/
theorem exAF_B_coeff_lt_sum (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| <
      37 ^ n * ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℝ) := by
  rw [exAF_B_coeff_eq n hn k, Finset.mul_sum]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨0, ?_, ?_⟩)
  · rw [abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (exAF_C_coeff_lt n hn (k - j)).le (Nat.cast_nonneg _)
  · exact Finset.mem_range.2 (Nat.succ_pos k)
  · rw [abs_mul, Nat.abs_cast, mul_comm, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      mul_one]
    exact exAF_C_coeff_lt n hn (k - 0)

/-- **The chain of tex 3926-3933 (J103).** For `n ≥ 1` and `0 ≤ k ≤ 2n`:
`|[y^k] B_n| < 37^n Σ_{j=0}^{k} binom(n+j-1, j) = 37^n binom(n+k, k) ≤ 37^n binom(3n, n)
≤ (37 · 27/4)^n = (999/4)^n < 2^{8n}`. -/
theorem exAF_B_coeff_chain (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ 2 * n) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| <
      37 ^ n * ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℝ) ∧
    (37 : ℝ) ^ n * ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℝ) =
      37 ^ n * (Nat.choose (n + k) k : ℝ) ∧
    (37 : ℝ) ^ n * (Nat.choose (n + k) k : ℝ) ≤ 37 ^ n * (Nat.choose (3 * n) n : ℝ) ∧
    (37 : ℝ) ^ n * (Nat.choose (3 * n) n : ℝ) ≤ (37 * (27 / 4)) ^ n ∧
    ((37 : ℝ) * (27 / 4)) ^ n = (999 / 4) ^ n ∧ ((999 : ℝ) / 4) ^ n < 2 ^ (8 * n) := by
  have h37 : (0 : ℝ) ≤ 37 ^ n := by positivity
  refine ⟨exAF_B_coeff_lt_sum n hn k, ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [← exAA_hockey n k]
    push_cast
    rfl
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast exAA_choose_le_three n k hk) h37
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (exAA_choose_three_real n) h37
  · rw [pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

/-- `|[y^k] B_n| < 2^{8n}` for `n ≥ 1` and every `k`, by the chain of tex 3926-3933 (the first
proof of (ons:height-bound)). -/
theorem exAF_B_coeff_lt (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| < 2 ^ (8 * n) := by
  rcases le_or_gt k (2 * n) with hk | hk
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exAF_B_coeff_chain n hn k hk
    rw [h2] at h1
    rw [h5] at h4
    exact h1.trans_le (h3.trans (h4.trans h6.le))
  · rw [coeff_eq_zero_of_natDegree_lt ((exAE_height_divisibility n hn).2.trans_lt hk)]
    simp

/-- The sharp bound on the unit circle (tex 3939): `|C_n(y)| ≤ (2/11) 37^n` for `|y| = 1`,
`n ≥ 1`. -/
theorem exAF_ht_C_sharp_circle (n : ℕ) (hn : 1 ≤ n) (y : ℂ) (hy : ‖y‖ = 1) :
    ‖aeval y (exAE_C n)‖ ≤ 2 / 11 * 37 ^ n := by
  have h1 := exAF_ht_C_norm_le n y (1 / 11) fun m _ ↦ by
    have h := exAF_q_norm_le m y hy
    calc ‖aeval y (exAE_q m)‖ ≤ 34 ^ m / 11 := h
      _ = 1 / 11 * 34 ^ m := by ring
  have h2 := exAF_ht_laurent n 34 (by norm_num)
  have h3 : (0 : ℝ) ≤ n.centralBinom := Nat.cast_nonneg _
  have h4 : (n.centralBinom : ℝ) ≤ 4 ^ n := by exact_mod_cast Nat.centralBinom_le_four_pow n
  have h5 : (2 + 34 + (34 : ℝ)⁻¹) ^ n ≤ 37 ^ n :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h6 : (4 : ℝ) ^ n * (37 / 4) ≤ 37 ^ n := by
    have h7 : (37 / 4 : ℝ) ^ 1 ≤ (37 / 4) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h8 : (37 : ℝ) ^ n = 4 ^ n * (37 / 4) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [h8]
    rw [pow_one] at h7
    exact mul_le_mul_of_nonneg_left h7 (by positivity)
  have h9 : (0 : ℝ) ≤ 4 ^ n := by positivity
  nlinarith

/-- **`|C_n(y)| ≤ (2/11) 37^n` on the closed unit disc** (tex 3939: "on `|y| = 1` and, by the
maximum modulus principle for the polynomial, on `|y| ≤ 1`"), `n ≥ 1`. -/
theorem exAF_C_norm_le_sharp (n : ℕ) (hn : 1 ≤ n) (y : ℂ) (hy : ‖y‖ ≤ 1) :
    ‖aeval y (exAE_C n)‖ ≤ 2 / 11 * 37 ^ n := by
  have h := exAF_maxmod_poly ((exAE_C n).map (Int.castRingHom ℂ)) (2 / 11 * 37 ^ n)
    (fun z hz ↦ by
      have h1 := exAF_ht_C_sharp_circle n hn z hz
      rw [aeval_def, algebraMap_int_eq] at h1
      rwa [eval_map]) y hy
  rw [eval_map] at h
  rwa [aeval_def, algebraMap_int_eq]

/-- **`|B_n(y)| ≤ (2/11) 111^n` on the circle `|y| = 2/3`** (tex 3939: "dividing by `(1-y)^n` on
`|y| = 2/3`"), `n ≥ 1`. -/
theorem exAF_B_norm_le (n : ℕ) (hn : 1 ≤ n) (y : ℂ) (hy : ‖y‖ = 2 / 3) :
    ‖aeval y (exAE_B n)‖ ≤ 2 / 11 * 111 ^ n := by
  have h1 := exAF_C_norm_le_sharp n hn y (by rw [hy]; norm_num)
  have h2 := congrArg (aeval y) (exAE_height_divisibility n hn).1
  rw [map_mul, map_pow, map_sub, map_one, aeval_X] at h2
  rw [h2, norm_mul, norm_pow] at h1
  have h3 : (1 / 3 : ℝ) ≤ ‖1 - y‖ := by
    have h4 := norm_sub_norm_le (1 : ℂ) y
    rw [norm_one, hy] at h4
    linarith
  have h5 : (1 / 3 : ℝ) ^ n ≤ ‖1 - y‖ ^ n := pow_le_pow_left₀ (by norm_num) h3 n
  have h6 : (1 / 3 : ℝ) ^ n * ‖aeval y (exAE_B n)‖ ≤ 2 / 11 * 37 ^ n :=
    (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans h1
  have h7 : (111 : ℝ) ^ n = 3 ^ n * 37 ^ n := by
    rw [← mul_pow]
    norm_num
  have h8 : (0 : ℝ) < 3 ^ n := by positivity
  have h9 : (3 : ℝ) ^ n * (1 / 3) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc ‖aeval y (exAE_B n)‖ = 3 ^ n * ((1 / 3) ^ n * ‖aeval y (exAE_B n)‖) := by
        rw [← mul_assoc, h9, one_mul]
    _ ≤ 3 ^ n * (2 / 11 * 37 ^ n) := mul_le_mul_of_nonneg_left h6 h8.le
    _ = 2 / 11 * 111 ^ n := by rw [h7]; ring

/-- **The sharper bounds of tex 3939 (J105).** For `n ≥ 1`: `|C_n(y)| ≤ (2/11) 37^n` for all
complex `|y| ≤ 1`, and `|B_n(y)| ≤ (2/11) 111^n` on the circle `|y| = 2/3`. (`C_n` is the paper's
`D_n`.) -/
theorem exAF_D_bound (n : ℕ) (hn : 1 ≤ n) :
    (∀ y : ℂ, ‖y‖ ≤ 1 → ‖aeval y (exAE_C n)‖ ≤ 2 / 11 * 37 ^ n) ∧
    ∀ y : ℂ, ‖y‖ = 2 / 3 → ‖aeval y (exAE_B n)‖ ≤ 2 / 11 * 111 ^ n :=
  ⟨fun y hy ↦ exAF_C_norm_le_sharp n hn y hy, fun y hy ↦ exAF_B_norm_le n hn y hy⟩

/-- Cauchy's estimate on the circle `|y| = 2/3` for an integer polynomial of degree at most
`2n`: if `|P(y)| ≤ M · 111^n` there, then `|[y^k] P| ≤ M (999/4)^n` for every `k`. -/
theorem exAF_ht_cauchy_two_thirds (P : ℤ[X]) (n : ℕ) (hdeg : P.natDegree ≤ 2 * n) (M : ℝ)
    (hM : 0 ≤ M) (hP : ∀ y : ℂ, ‖y‖ = 2 / 3 → ‖aeval y P‖ ≤ M * 111 ^ n) (k : ℕ) :
    |((P.coeff k : ℤ) : ℝ)| ≤ M * (999 / 4) ^ n := by
  rcases le_or_gt k (2 * n) with hk | hk
  · have h := exAF_cauchy_int P (2 / 3) (M * 111 ^ n) (by norm_num) hP k
    have h1 : (2 / 3 : ℝ) ^ (2 * n) ≤ (2 / 3) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h2 : (0 : ℝ) < (2 / 3) ^ (2 * n) := by positivity
    have h3 : M * 111 ^ n / (2 / 3 : ℝ) ^ k ≤ M * 111 ^ n / (2 / 3) ^ (2 * n) :=
      div_le_div_of_nonneg_left (by positivity) h2 h1
    have h4 : M * 111 ^ n / (2 / 3 : ℝ) ^ (2 * n) = M * (999 / 4) ^ n := by
      rw [pow_mul, div_eq_iff (by positivity), mul_assoc, ← mul_pow]
      norm_num
    exact h.trans (h3.trans h4.le)
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)]
    simp only [Int.cast_zero, abs_zero]
    positivity

/-- **(field:B-height-proof), first inequality** (tex 3940-3942, J106):
`|[y^k] B_n| ≤ (2/11) (999/4)^n` for `n ≥ 1` and every `k` ("a second Cauchy estimate, using the
polynomial degree at most `2n`"). -/
theorem exAF_B_coeff_le (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| ≤ 2 / 11 * (999 / 4) ^ n :=
  exAF_ht_cauchy_two_thirds (exAE_B n) n (exAE_height_divisibility n hn).2 (2 / 11)
    (by norm_num) (fun y hy ↦ exAF_B_norm_le n hn y hy) k

/-- `M (999/4)^n < 2^{8n-1}` for `n ≥ 1` and `0 ≤ M ≤ 1/3`; with `M = 2/11` this is the second
inequality of (field:B-height-proof). -/
theorem exAF_ht_const (n : ℕ) (hn : 1 ≤ n) (M : ℝ) (hM : M ≤ 1 / 3) :
    M * (999 / 4) ^ n < 2 ^ (8 * n - 1) := by
  have h1 : ((999 : ℝ) / 4) ^ n < 2 ^ (8 * n) := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (8 * n) = 2 * 2 ^ (8 * n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : (0 : ℝ) < (999 / 4) ^ n := by positivity
  nlinarith

/-- **Polynomial heights** (Theorem ons:height, (ons:height-bound), tex 569-571, J36 (c); and
also Theorem field:global, (field:height) for `B_n`, tex 728-731, J53 (h); (field:B-height-proof),
J106). For `n ≥ 1` and every `k`:
`|[y^k] B_n| < 2^{8n}`, `2^{8n} ≤ 2^{9n-1}`, and `|[y^k] B_n| < 2^{8n-1}`. -/
theorem exAF_height (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(exAE_B n).coeff k| < 2 ^ (8 * n) ∧ (2 : ℤ) ^ (8 * n) ≤ 2 ^ (9 * n - 1) ∧
    |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) := by
  have h1 : |(((exAE_B n).coeff k : ℤ) : ℝ)| < 2 ^ (8 * n - 1) :=
    (exAF_B_coeff_le n hn k).trans_lt (exAF_ht_const n hn (2 / 11) (by norm_num))
  have h2 : |(exAE_B n).coeff k| < 2 ^ (8 * n - 1) := by
    have h3 : ((|(exAE_B n).coeff k| : ℤ) : ℝ) < ((2 ^ (8 * n - 1) : ℤ) : ℝ) := by
      push_cast
      exact h1
    exact_mod_cast h3
  refine ⟨h2.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)),
    pow_le_pow_right₀ (by norm_num) (by omega), h2⟩

end Ising3D
