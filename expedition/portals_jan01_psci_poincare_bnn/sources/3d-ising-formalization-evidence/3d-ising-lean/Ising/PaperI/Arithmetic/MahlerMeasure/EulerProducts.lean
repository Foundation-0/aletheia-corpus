import Ising.PaperI.Arithmetic.MahlerMeasure.Evaluation
import Ising.Shared.ModularForms.LevelSix.Euler
import Ising.PaperI.Arithmetic.MahlerMeasure.MahlerEval

/-!
# Euler products at small real numbers

For an exponent sequence `e` let `P_e = ∏_{k ≥ 1} (1 - X^k)^{e k}` be the formal Euler product
(`bridgeEulerProd ℚ e`) and `u_m = Σ_{k ∣ m} k e(k)` (`combRB_euler_u`), so that
`θ P_e = -(Σ_m u_m X^m) P_e` (`bridge_eulerProd_theta`).

* `combRB_euler_eval`: for `e(k) ≤ k²` and `|x| < 1/6` the formal product converges absolutely
  at `x`, with sum `exp(-Σ_{m ≥ 1} u_m x^m / m)` (the recursion lemma
  `combR_mahler_hasSum_of_rec`, with `u_m ≤ m⁴ ≤ 6^m`).
* `combRB_euler_log`, `combRB_euler_tprod`: for `|y| < 1` the real infinite product
  `∏_k (1 - y^k)^{e k}` is positive and
  `log ∏_k (1 - y^k)^{e k} = Σ_k e(k) log(1 - y^k) = -Σ_{n ≥ 1} u_n y^n / n`
  (the logarithm series and a rearrangement of the double series over `k ∣ n`).
* Hence (`combRB_eval_eta`, `combRB_eval_Dq`) the formal products `E = ∏ (1 - q^k)` and
  `D = ∏ (1 - q^k)^{k²}` evaluate at `|x| < 1/6` to the real infinite products `combRB_E x` and
  `combRB_D x`, and (`combRB_log_D`, manuscript l.2901-2902)
  `log D(x) = Σ_k k² log(1 - x^k) = -Σ_{n ≥ 1} σ₃(n) x^n / n` for `|x| < 1`.
-/

open Filter Topology
open scoped PowerSeries
open PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The divisor sums -/

/-- The divisor sums `u_m = Σ_{k ∣ m} k e(k)`: the coefficients of minus the logarithmic
derivative of the Euler product `∏ (1 - X^k)^{e k}` (`u_0 = 0`). -/
def combRB_euler_u (e : ℕ → ℕ) (m : ℕ) : ℝ := ∑ k ∈ m.divisors, (k : ℝ) * (e k : ℝ)

/-- The divisor sums are nonnegative. -/
theorem combRB_euler_u_nonneg (e : ℕ → ℕ) (m : ℕ) : 0 ≤ combRB_euler_u e m :=
  Finset.sum_nonneg fun k _ ↦ by positivity

/-- `n⁴ ≤ 6ⁿ` for every natural number `n`. -/
theorem combRB_pow_four_le : ∀ n : ℕ, n ^ 4 ≤ 6 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
    have ih := combRB_pow_four_le (n + 2)
    have h1 : 2 * (n + 3) ≤ 3 * (n + 2) := by omega
    have h2 : (2 * (n + 3)) ^ 4 ≤ (3 * (n + 2)) ^ 4 := Nat.pow_le_pow_left h1 4
    rw [mul_pow, mul_pow] at h2
    have h3 : (6 : ℕ) ^ (n + 3) = 6 * 6 ^ (n + 2) := by ring
    rw [h3]
    generalize (n + 3) ^ 4 = a at h2 ⊢
    generalize (n + 2) ^ 4 = b at h2 ih
    generalize 6 ^ (n + 2) = c at ih ⊢
    omega

/-- For `e(k) ≤ k²` the divisor sums satisfy `u_m ≤ m⁴ ≤ 6^m`. -/
theorem combRB_euler_u_le (e : ℕ → ℕ) (he : ∀ k, k ≠ 0 → e k ≤ k ^ 2) (m : ℕ) :
    combRB_euler_u e m ≤ 6 ^ m := by
  have h1 : ∑ k ∈ m.divisors, k * e k ≤ 6 ^ m := by
    calc ∑ k ∈ m.divisors, k * e k ≤ ∑ _k ∈ m.divisors, m ^ 3 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
          have hkm : k ≤ m := Nat.divisor_le hk
          calc k * e k ≤ k * k ^ 2 := Nat.mul_le_mul_left k (he k hk0)
            _ = k ^ 3 := by ring
            _ ≤ m ^ 3 := Nat.pow_le_pow_left hkm 3
      _ = m.divisors.card * m ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * m ^ 3 := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self m)
      _ = m ^ 4 := by ring
      _ ≤ 6 ^ m := combRB_pow_four_le m
  have h2 : combRB_euler_u e m = ((∑ k ∈ m.divisors, k * e k : ℕ) : ℝ) := by
    rw [combRB_euler_u]
    push_cast
    rfl
  rw [h2]
  exact_mod_cast h1

/-- For `e(k) = k²` the divisor sums are `σ₃`. -/
theorem combRB_euler_u_sq (m : ℕ) :
    combRB_euler_u (fun k ↦ k ^ 2) m = (ArithmeticFunction.sigma 3 m : ℝ) := by
  rw [combRB_euler_u, ArithmeticFunction.sigma_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For `e(k) = 1` the divisor sums are `σ₁`. -/
theorem combRB_euler_u_one (m : ℕ) :
    combRB_euler_u (fun _ ↦ 1) m = (ArithmeticFunction.sigma 1 m : ℝ) := by
  rw [combRB_euler_u, ArithmeticFunction.sigma_apply]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### The formal Euler products at a small real number -/

/-- A sequence with `c_0 = 1` and `(n + 1) c_{n+1} = -Σ_{i+j=n} u_{i+1} c_j`, where
`|u_m| ≤ 6^m`, satisfies `|c_n| ≤ 6^n`. -/
theorem combRB_rec_abs_le (c u : ℕ → ℝ) (hu : ∀ m, |u m| ≤ 6 ^ m) (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u (p.1 + 1) * c p.2) (n : ℕ) :
    |c n| ≤ 6 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [hc0]
    | succ n =>
      have h := hrec n
      have hb : |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u (p.1 + 1) * c p.2| ≤
          ((n : ℝ) + 1) * 6 ^ (n + 1) := by
        calc _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |u (p.1 + 1) * c p.2| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, (6 : ℝ) ^ (n + 1) :=
              Finset.sum_le_sum fun p hp ↦ by
                have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
                rw [abs_mul]
                calc |u (p.1 + 1)| * |c p.2| ≤ 6 ^ (p.1 + 1) * 6 ^ p.2 :=
                      mul_le_mul (hu _) (ih p.2 (by omega)) (abs_nonneg _) (by positivity)
                  _ = 6 ^ (n + 1) := by
                      rw [← pow_add]
                      congr 1
                      omega
          _ = ((n : ℝ) + 1) * 6 ^ (n + 1) := by
              rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
              push_cast
              ring
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : ((n : ℝ) + 1) * |c (n + 1)| ≤ ((n : ℝ) + 1) * 6 ^ (n + 1) := by
        rw [← abs_of_pos hn, ← abs_mul, h, abs_neg, abs_of_pos hn]
        exact hb
      exact le_of_mul_le_mul_left h2 hn

/-- The coefficient recursion of an Euler product over `ℝ`:
`(n + 1) c_{n+1} = -Σ_{i+j=n} u_{i+1} c_j`, from `θ P = -(Σ u_m X^m) P`. -/
theorem combRB_euler_rec (e : ℕ → ℕ) (n : ℕ) :
    ((n : ℝ) + 1) * ((coeff (n + 1) (bridgeEulerProd ℚ e) : ℚ) : ℝ) =
      -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        combRB_euler_u e (p.1 + 1) * ((coeff p.2 (bridgeEulerProd ℚ e) : ℚ) : ℝ) := by
  have h := congrArg (coeff (n + 1)) (bridge_eulerProd_theta e)
  rw [bridge_coeff_theta, neg_mul, map_neg, coeff_mul, Finset.Nat.sum_antidiagonal_succ] at h
  simp only [coeff_mk, Nat.divisors_zero, Finset.sum_empty, zero_mul, zero_add] at h
  have h2 := congrArg (fun q : ℚ ↦ (q : ℝ)) h
  push_cast at h2
  simp only [combRB_euler_u]
  exact h2

/-- **The formal Euler product at a small real number**: for `e(k) ≤ k²` and `|x| < 1/6` the
series `∏ (1 - X^k)^{e k}` converges absolutely at `x`, with sum
`exp(-Σ_{m ≥ 1} u_m x^m / m)`, `u_m = Σ_{k ∣ m} k e(k)`. -/
theorem combRB_euler_eval (e : ℕ → ℕ) (he : ∀ k, k ≠ 0 → e k ≤ k ^ 2) {x : ℝ}
    (hx : |x| < 1 / 6) :
    combRB_eval (bridgeEulerProd ℚ e) x
      (Real.exp (-∑' m : ℕ, combRB_euler_u e (m + 1) * x ^ (m + 1) / ((m : ℝ) + 1))) := by
  have hu : ∀ m, |combRB_euler_u e m| ≤ 6 ^ m := fun m ↦ by
    rw [abs_of_nonneg (combRB_euler_u_nonneg e m)]
    exact combRB_euler_u_le e he m
  have hc0 : ((coeff 0 (bridgeEulerProd ℚ e) : ℚ) : ℝ) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, bridge_eulerProd_constantCoeff, Rat.cast_one]
  have hc := combRB_rec_abs_le (fun n ↦ ((coeff n (bridgeEulerProd ℚ e) : ℚ) : ℝ))
    (combRB_euler_u e) hu hc0 (combRB_euler_rec e)
  refine ⟨?_, combR_mahler_hasSum_of_rec _ _ hc hu hc0 (combRB_euler_rec e) hx⟩
  have h6 : 6 * |x| < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) h6)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

/-! ### The Lambert-type double series -/

/-- The double family `(k, n) ↦ [k + 1 ∣ n, n ≠ 0] (k + 1) e(k + 1) yⁿ / n`: its row sums are
`-e(k + 1) log(1 - y^{k+1})` and its column sums are `u_n yⁿ / n`. -/
def combRB_lambert (e : ℕ → ℕ) (y : ℝ) (k n : ℕ) : ℝ :=
  if (k + 1) ∣ n ∧ n ≠ 0 then ((k + 1 : ℕ) : ℝ) * (e (k + 1) : ℝ) * y ^ n / (n : ℝ) else 0

/-- The row sums of the double family: `Σ_n [k + 1 ∣ n] (k + 1) e(k + 1) yⁿ / n
= -e(k + 1) log(1 - y^{k+1})` for `|y| < 1`. -/
theorem combRB_lambert_row (e : ℕ → ℕ) {y : ℝ} (hy : |y| < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ combRB_lambert e y k n)
      ((e (k + 1) : ℝ) * -Real.log (1 - y ^ (k + 1))) := by
  have hyk : |y ^ (k + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg y) hy (Nat.succ_ne_zero k)
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hyk).mul_left (e (k + 1) : ℝ)
  have hinj : Function.Injective fun m : ℕ ↦ (k + 1) * (m + 1) := fun a b hab ↦ by
    have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hab
    omega
  refine (hinj.hasSum_iff fun n hn ↦ ?_).1 ?_
  · have hnot : ¬ ((k + 1) ∣ n ∧ n ≠ 0) := by
      rintro ⟨⟨j, rfl⟩, h0⟩
      apply hn
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h0)
      exact ⟨m, rfl⟩
    simp only [combRB_lambert, hnot, ↓reduceIte]
  · refine hlog.congr_fun fun m ↦ ?_
    have h1 : (k + 1) ∣ (k + 1) * (m + 1) ∧ (k + 1) * (m + 1) ≠ 0 :=
      ⟨Dvd.intro _ rfl, by positivity⟩
    have h2 : combRB_lambert e y k ((k + 1) * (m + 1)) =
        ((k + 1 : ℕ) : ℝ) * (e (k + 1) : ℝ) * y ^ ((k + 1) * (m + 1)) /
          (((k + 1) * (m + 1) : ℕ) : ℝ) :=
      ite_eq_left_of_eq_true _ _ (eq_true h1)
    simp only [Function.comp_apply]
    rw [h2, pow_mul]
    push_cast
    field_simp

/-- The column sums of the double family: `Σ_k [k + 1 ∣ n] (k + 1) e(k + 1) yⁿ / n = u_n yⁿ / n`
(a finite sum over the divisors of `n`). -/
theorem combRB_lambert_col (e : ℕ → ℕ) (y : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ combRB_lambert e y k n) (combRB_euler_u e n * y ^ n / (n : ℝ)) := by
  have hsupp : ∀ k ∉ Finset.range n, combRB_lambert e y k n = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hnot : ¬ ((k + 1) ∣ n ∧ n ≠ 0) := fun ⟨hd, h0⟩ ↦ by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
      omega
    simp only [combRB_lambert, hnot, ↓reduceIte]
  have h : HasSum (fun k : ℕ ↦ combRB_lambert e y k n)
      (∑ k ∈ Finset.range n, combRB_lambert e y k n) :=
    hasSum_sum_of_ne_finset_zero hsupp
  convert h using 1
  simp only [combRB_lambert]
  rw [combRB_euler_u, Finset.sum_mul, Finset.sum_div, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun d : ℕ ↦ if d ∣ n ∧ n ≠ 0 then
      (d : ℝ) * (e d : ℝ) * y ^ n / (n : ℝ) else 0) 0 n 1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext d
  rw [Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, h0⟩
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
    have h2 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h0)
    exact ⟨⟨by omega, by omega⟩, hd, h0⟩
  · rintro ⟨-, hd⟩
    exact hd

/-- The double family is absolutely summable for `|y| < 1` when `Σ_k e(k) |y|^k < ∞`. -/
theorem combRB_lambert_summable (e : ℕ → ℕ) {y : ℝ} (hy : |y| < 1)
    (he : Summable fun k : ℕ ↦ (e (k + 1) : ℝ) * |y| ^ (k + 1)) :
    Summable fun p : ℕ × ℕ ↦ combRB_lambert e y p.1 p.2 := by
  have habs : ∀ p : ℕ × ℕ, ‖combRB_lambert e y p.1 p.2‖ = combRB_lambert e |y| p.1 p.2 := by
    intro p
    rw [combRB_lambert, combRB_lambert]
    split_ifs with h
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast,
        Nat.abs_cast]
    · simp
  refine Summable.of_norm ?_
  simp only [habs]
  have h0 : (0 : ℕ × ℕ → ℝ) ≤ fun p ↦ combRB_lambert e |y| p.1 p.2 := fun p ↦
    (norm_nonneg _).trans_eq (habs p)
  have hy' : |(|y|)| < 1 := by rwa [abs_abs]
  refine (summable_prod_of_nonneg h0).2
    ⟨fun k ↦ (combRB_lambert_row e hy' k).summable, ?_⟩
  have hrow : ∀ k, ∑' n, combRB_lambert e |y| k n =
      (e (k + 1) : ℝ) * -Real.log (1 - |y| ^ (k + 1)) := fun k ↦
    (combRB_lambert_row e hy' k).tsum_eq
  simp only [hrow]
  have h1y : 0 < 1 - |y| := by linarith
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (he.div_const (1 - |y|))
  · have ht0 : 0 ≤ |y| ^ (k + 1) := by positivity
    have ht1 : |y| ^ (k + 1) < 1 := pow_lt_one₀ (abs_nonneg y) hy (Nat.succ_ne_zero k)
    have hlog : Real.log (1 - |y| ^ (k + 1)) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · have ht0 : 0 ≤ |y| ^ (k + 1) := by positivity
    have ht1 : |y| ^ (k + 1) ≤ |y| :=
      pow_le_of_le_one (abs_nonneg y) hy.le (Nat.succ_ne_zero k)
    have hpos : 0 < 1 - |y| ^ (k + 1) := by linarith
    have h2 := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : (1 - |y| ^ (k + 1))⁻¹ - 1 ≤ |y| ^ (k + 1) / (1 - |y|) := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_div_iff₀ hpos h1y]
      nlinarith
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- **The logarithm of an Euler product as a Lambert-type series**: for `|y| < 1` and
`Σ_k e(k) |y|^k < ∞`, `Σ_k e(k) log(1 - y^k) = -Σ_{n ≥ 1} u_n yⁿ / n`, with
`u_n = Σ_{k ∣ n} k e(k)`; both series converge. -/
theorem combRB_euler_log (e : ℕ → ℕ) {y : ℝ} (hy : |y| < 1)
    (he : Summable fun k : ℕ ↦ (e (k + 1) : ℝ) * |y| ^ (k + 1)) :
    ∃ S : ℝ, HasSum (fun k : ℕ ↦ (e (k + 1) : ℝ) * Real.log (1 - y ^ (k + 1))) (-S) ∧
      HasSum (fun n : ℕ ↦ combRB_euler_u e (n + 1) * y ^ (n + 1) / ((n : ℝ) + 1)) S := by
  have hS := (combRB_lambert_summable e hy he).hasSum
  refine ⟨∑' p : ℕ × ℕ, combRB_lambert e y p.1 p.2, ?_, ?_⟩
  · have h1 := (hS.prod_fiberwise fun k ↦ combRB_lambert_row e hy k).neg
    refine h1.congr_fun fun k ↦ ?_
    ring
  · have hS' : HasSum (fun p : ℕ × ℕ ↦ combRB_lambert e y p.2 p.1)
        (∑' p : ℕ × ℕ, combRB_lambert e y p.1 p.2) :=
      (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hS
    have h2 := hS'.prod_fiberwise fun n ↦ combRB_lambert_col e y n
    have h3 := (hasSum_nat_add_iff' 1).2 h2
    rw [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at h3
    refine h3.congr_fun fun n ↦ ?_
    rw [Nat.cast_add_one]

/-- **The real Euler product**: for `|y| < 1` and `Σ_k e(k) |y|^k < ∞` the infinite product
`∏_k (1 - y^k)^{e k}` is positive, `-log` of it is the sum of the series `Σ_{n ≥ 1} u_n yⁿ / n`
and `log` of it is the sum of `Σ_k e(k) log(1 - y^k)`. -/
theorem combRB_euler_tprod (e : ℕ → ℕ) {y : ℝ} (hy : |y| < 1)
    (he : Summable fun k : ℕ ↦ (e (k + 1) : ℝ) * |y| ^ (k + 1)) :
    0 < ∏' k : ℕ, (1 - y ^ (k + 1)) ^ e (k + 1) ∧
      HasSum (fun n : ℕ ↦ combRB_euler_u e (n + 1) * y ^ (n + 1) / ((n : ℝ) + 1))
        (-Real.log (∏' k : ℕ, (1 - y ^ (k + 1)) ^ e (k + 1))) ∧
      HasSum (fun k : ℕ ↦ (e (k + 1) : ℝ) * Real.log (1 - y ^ (k + 1)))
        (Real.log (∏' k : ℕ, (1 - y ^ (k + 1)) ^ e (k + 1))) := by
  obtain ⟨S, h1, h2⟩ := combRB_euler_log e hy he
  have hpos : ∀ k : ℕ, 0 < (1 - y ^ (k + 1)) ^ e (k + 1) := fun k ↦ by
    have h3 : |y ^ (k + 1)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg y) hy (Nat.succ_ne_zero k)
    have h4 := (abs_lt.1 h3).2
    exact pow_pos (by linarith) _
  have hlog : (fun k : ℕ ↦ Real.log ((1 - y ^ (k + 1)) ^ e (k + 1))) =
      fun k ↦ (e (k + 1) : ℝ) * Real.log (1 - y ^ (k + 1)) := by
    funext k
    rw [Real.log_pow]
  have h3 := Real.rexp_tsum_eq_tprod hpos (by rw [hlog]; exact h1.summable)
  rw [hlog, h1.tsum_eq] at h3
  rw [← h3, Real.log_exp, neg_neg]
  exact ⟨Real.exp_pos _, h2, h1⟩

/-- For `e(k) ≤ k²` and `|y| < 1` the series `Σ_k e(k) |y|^k` converges. -/
theorem combRB_euler_summable (e : ℕ → ℕ) (he : ∀ k, k ≠ 0 → e k ≤ k ^ 2) {y : ℝ}
    (hy : |y| < 1) : Summable fun k : ℕ ↦ (e (k + 1) : ℝ) * |y| ^ (k + 1) := by
  have h1 : ‖|y|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  have h2 : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2 * |y| ^ (k + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ 2 * |y| ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one 2 h1)
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) h2
  have h3 : (e (k + 1) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have h4 := he (k + 1) (Nat.succ_ne_zero k)
    exact_mod_cast h4
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Formal and real Euler products agree**: for `e(k) ≤ k²` and `|x| < 1/6` the formal product
`∏ (1 - X^k)^{e k}` converges absolutely at `x`, and its sum is the real infinite product
`∏_k (1 - x^k)^{e k}`. -/
theorem combRB_euler_eval_tprod (e : ℕ → ℕ) (he : ∀ k, k ≠ 0 → e k ≤ k ^ 2) {x : ℝ}
    (hx : |x| < 1 / 6) :
    combRB_eval (bridgeEulerProd ℚ e) x (∏' k : ℕ, (1 - x ^ (k + 1)) ^ e (k + 1)) := by
  have hx1 : |x| < 1 := by linarith
  obtain ⟨h1, h2, -⟩ := combRB_euler_tprod e hx1 (combRB_euler_summable e he hx1)
  have h3 := combRB_euler_eval e he hx
  rwa [h2.tsum_eq, neg_neg, Real.exp_log h1] at h3

/-! ### The products `E` and `D` -/

/-- Euler's product `E(x) = ∏_{k ≥ 1} (1 - x^k)` as a real infinite product. -/
def combRB_E (x : ℝ) : ℝ := ∏' k : ℕ, (1 - x ^ (k + 1))

/-- The product `D(x) = ∏_{k ≥ 1} (1 - x^k)^{k²}` as a real infinite product. -/
def combRB_D (x : ℝ) : ℝ := ∏' k : ℕ, (1 - x ^ (k + 1)) ^ ((k + 1) ^ 2)

/-- `E` is the Euler product with exponents `e(k) = 1`. -/
theorem combRB_E_eq (x : ℝ) :
    combRB_E x = ∏' k : ℕ, (1 - x ^ (k + 1)) ^ (fun _ : ℕ ↦ 1) (k + 1) := by
  simp only [combRB_E, pow_one]

/-- The formal product `E = ∏ (1 - q^k)` converges absolutely at `|x| < 1/6`, with sum the real
infinite product `E(x)`. -/
theorem combRB_eval_eta {x : ℝ} (hx : |x| < 1 / 6) :
    combRB_eval (bridgeEta ℚ) x (combRB_E x) := by
  rw [combRB_E_eq]
  exact combRB_euler_eval_tprod (fun _ ↦ 1) (fun k hk ↦ Nat.one_le_pow _ _
    (Nat.pos_of_ne_zero hk)) hx

/-- The formal product `D = ∏ (1 - q^k)^{k²}` converges absolutely at `|x| < 1/6`, with sum the
real infinite product `D(x)`. -/
theorem combRB_eval_Dq {x : ℝ} (hx : |x| < 1 / 6) :
    combRB_eval (bridgeDq ℚ) x (combRB_D x) :=
  combRB_euler_eval_tprod (fun k ↦ k ^ 2) (fun _ _ ↦ le_rfl) hx

/-- The germ of the formal product `E` at `0` is the real infinite product. -/
theorem combRB_germ_eta : combRB_germ (bridgeEta ℚ) combRB_E := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact combRB_eval_eta hx

/-- The germ of the formal product `D` at `0` is the real infinite product. -/
theorem combRB_germ_Dq : combRB_germ (bridgeDq ℚ) combRB_D := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 6)] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  exact combRB_eval_Dq hx

/-- `E(x) > 0` for `|x| < 1`. -/
theorem combRB_E_pos {x : ℝ} (hx : |x| < 1) : 0 < combRB_E x := by
  rw [combRB_E_eq]
  exact (combRB_euler_tprod (fun _ ↦ 1) hx (combRB_euler_summable _ (fun k hk ↦
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hk)) hx)).1

/-- The factors `1 - x^k` of `E(x)` are multipliable for `|x| < 1`. -/
theorem combRB_E_multipliable {x : ℝ} (hx : |x| < 1) :
    Multipliable fun k : ℕ ↦ 1 - x ^ (k + 1) := by
  have h := (combRB_euler_tprod (fun _ ↦ 1) hx (combRB_euler_summable _ (fun k hk ↦
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hk)) hx)).2.2.summable
  refine Real.multipliable_of_summable_log (fun k ↦ ?_) (h.congr fun k ↦ by simp)
  have h3 : |x ^ (k + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (Nat.succ_ne_zero k)
  linarith [(abs_lt.1 h3).2]

/-- `D(x) > 0` for `|x| < 1`. -/
theorem combRB_D_pos {x : ℝ} (hx : |x| < 1) : 0 < combRB_D x :=
  (combRB_euler_tprod (fun k ↦ k ^ 2) hx (combRB_euler_summable _ (fun _ _ ↦ le_rfl) hx)).1

/-- **Manuscript l.2901-2902, the Lambert series**: for `|x| < 1`,
`log D(x) = -Σ_{n ≥ 1} (σ₃(n)/n) xⁿ`, the series being convergent. -/
theorem combRB_log_D {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (ArithmeticFunction.sigma 3 (n + 1) : ℝ) / ((n : ℝ) + 1) * x ^ (n + 1))
      (-Real.log (combRB_D x)) := by
  have h := (combRB_euler_tprod (fun k ↦ k ^ 2) hx
    (combRB_euler_summable _ (fun _ _ ↦ le_rfl) hx)).2.1
  refine h.congr_fun fun n ↦ ?_
  rw [combRB_euler_u_sq]
  ring

/-- **Manuscript l.2901, the factors**: for `|x| < 1`, `log D(x) = Σ_{k ≥ 1} k² log(1 - x^k)`,
the series being convergent. -/
theorem combRB_log_D_factors {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (((k + 1) ^ 2 : ℕ) : ℝ) * Real.log (1 - x ^ (k + 1)))
      (Real.log (combRB_D x)) :=
  (combRB_euler_tprod (fun k ↦ k ^ 2) hx (combRB_euler_summable _ (fun _ _ ↦ le_rfl) hx)).2.2

/-- For `|x| < 1`, `log E(x) = -Σ_{n ≥ 1} (σ₁(n)/n) xⁿ`, the series being convergent. -/
theorem combRB_log_E {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (ArithmeticFunction.sigma 1 (n + 1) : ℝ) / ((n : ℝ) + 1) * x ^ (n + 1))
      (-Real.log (combRB_E x)) := by
  have h := (combRB_euler_tprod (fun _ ↦ 1) hx (combRB_euler_summable _ (fun k hk ↦
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hk)) hx)).2.1
  rw [← combRB_E_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [combRB_euler_u_one]
  ring

end

end Ising3D
