import Ising.PaperII.Pressure.TreeExpansion.Occ
import Ising.PaperII.Moments.Recovery.Height

/-!
# Paper II, stage P2K: the height bound `|[y^k] B_n| < 227^n (2/3)^k`

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.3
(`appendices/B-integer-reconstruction.tex`, l.257-315): Theorem `thm:height` and its proof (audit
B.29, B.30, B.31), the bounds in the proof of Corollary `cor:germs` (audit B.34), and the estimate
of appendix I (`appendices/I-differential-transcendence.tex`, l.309-313, audit I.37, first clause).

* `p2K_bilateral`: the bilateral binomial sum `Σ_{m=-n}^{n} binom(2n, n+m) x^m = (x + 2 + x⁻¹)^n`;
* `p2K_moment_norm_le`: if `|G_m| ≤ A^m` for `1 ≤ m ≤ n` and `|1 - y| ≥ δ > 0`, a number `B` with
  `(1 - y)^n B = ½ binom(2n, n) + Σ_m binom(2n, n+m) G_m` satisfies `|B| ≤ ((A + 2 + A⁻¹)/δ)^n`
  (general constants; used for `B_n` and for `B_{V,n}`);
* `p2K_B_norm_circle`: `|B_n(y)| ≤ [2(108 + 2 + 1/108)]^n` on `|y| = 3/2`, `< 227^n` for `n ≥ 1`;
* `p2K_B_coeff`: Cauchy's estimate `|a_{n,k}| ≤ (2/3)^k max_{|y|=3/2} |B_n(y)|`;
* `p2K_height`: Theorem `thm:height`;
* `p2K_B_norm_disk`, `p2K_B_monomials`: on `|y| ≤ 3/2`, `|B_n(y)| ≤ 227^n` (maximum modulus) and
  the sum of the absolute values of the monomials of `B_n` is at most `(2n + 1) 227^n`;
* `p2K_B_norm_all`: `|B_n(y₀)| ≤ (2n + 1) 227^n max(1, 2|y₀|/3)^{2n}` for every complex `y₀`.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### The binomial majorant -/

/-- "Extending the positive majorant to a bilateral binomial sum" (App. B l.279-287): for
`x ≠ 0`, `Σ_{m=-n}^{n} binom(2n, n+m) x^m = x^{-n} (1 + x)^{2n} = (x + 2 + x⁻¹)^n`; the index is
`j = n + m`, `0 ≤ j ≤ 2n`. -/
theorem p2K_bilateral (n : ℕ) (x : ℝ) (hx : x ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n) j : ℝ) * x ^ ((j : ℤ) - n) =
        (x ^ n)⁻¹ * (1 + x) ^ (2 * n) ∧
      (x ^ n)⁻¹ * (1 + x) ^ (2 * n) = (x + 2 + x⁻¹) ^ n := by
  constructor
  · rw [add_comm 1 x, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast, one_pow]
    field_simp
  · rw [pow_mul, ← inv_pow, ← mul_pow]
    congr 1
    field_simp
    ring

/-- The constants of the proof of `thm:height` (App. B l.283-287, l.296):
`2 (108 + 2 + 1/108) = 220 + 1/54 < 227 < 2^8`. -/
theorem p2K_height_const :
    (2 * (108 + 2 + 1 / 108) : ℝ) = 220 + 1 / 54 ∧ (2 * (108 + 2 + 1 / 108) : ℝ) < 227 ∧
      (227 : ℝ) < 2 ^ 8 := by
  norm_num

/-- "On the same circle `|1 - y| ≥ 1/2`" (App. B l.278). -/
theorem p2K_one_sub_norm_ge (y : ℂ) (hy : ‖y‖ = 3 / 2) : 1 / 2 ≤ ‖1 - y‖ := by
  have h := norm_sub_norm_le y 1
  rw [norm_one, hy, norm_sub_rev] at h
  linarith

/-- **The majorant of the proof of `thm:height`, general constants** (App. B l.273-287, audit
B.30). Let `A > 0`, `δ > 0`, `|G_m| ≤ A^m` for `1 ≤ m ≤ n`, and `|1 - y| ≥ δ`. If
`(1 - y)^n B = ½ binom(2n, n) + Σ_{m=1}^n binom(2n, n+m) G_m` (eq:moment), then
`|B| ≤ δ^{-n} Σ_{m=-n}^n binom(2n, n+m) A^m = ((A + 2 + A⁻¹)/δ)^n`. -/
theorem p2K_moment_norm_le (n : ℕ) (y B : ℂ) (G : ℕ → ℂ) (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ)
    (hy : δ ≤ ‖1 - y‖) (hG : ∀ m ∈ Finset.Icc 1 n, ‖G m‖ ≤ A ^ m)
    (hB : (1 - y) ^ n * B = (Nat.centralBinom n : ℂ) / 2 +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℂ) * G m) :
    ‖B‖ ≤ ((A + 2 + A⁻¹) / δ) ^ n := by
  have h1 : ‖(1 - y) ^ n * B‖ ≤ (n.centralBinom : ℝ) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℝ) * A ^ m := by
    rw [hB]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, Complex.norm_natCast, Complex.norm_two]
      exact div_le_self (Nat.cast_nonneg _) (by norm_num)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hG m hm) (Nat.cast_nonneg _)
  have h2 := h1.trans (exAF_ht_laurent n A hA)
  rw [norm_mul, norm_pow] at h2
  have h3 : δ ^ n * ‖B‖ ≤ (A + 2 + A⁻¹) ^ n := by
    rw [add_comm A 2]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hy n) (norm_nonneg _)).trans h2
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact h3

/-! ### The polynomials `B_n` -/

/-- (eq:moment) at a complex point: `(1 - y)^n B_n(y) = ½ binom(2n, n) + Σ_m binom(2n, n+m)
G_m(y)` for `n ≥ 1`. -/
theorem p2K_B_moment (n : ℕ) (hn : 1 ≤ n) (y : ℂ) :
    (1 - y) ^ n * aeval y (exAE_B n) = (Nat.centralBinom n : ℂ) / 2 +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℂ) * aeval y (exAE_q m) := by
  have h := congrArg (aeval y) (exAE_height_divisibility n hn).1
  rw [map_mul, map_pow, map_sub, map_one, aeval_X, exAF_ht_C_aeval] at h
  rw [← h]
  congr 1
  obtain ⟨k, hk⟩ := Nat.two_dvd_centralBinom_of_one_le hn
  rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
  push_cast
  ring

/-- `B_0 = 0` in the library's convention (the paper uses `n ≥ 1`). -/
theorem p2K_B_zero : exAE_B 0 = 0 := by
  simp [exAE_B, exAE_C]

/-- **The bound on the circle `|y| = 3/2`** (App. B l.273-287, audit B.30): for every `n ≥ 1`,
`|B_n(y)| ≤ [2 (108 + 2 + 1/108)]^n < 227^n` if `|y| = 3/2`. -/
theorem p2K_B_norm_circle (n : ℕ) (hn : 1 ≤ n) (y : ℂ) (hy : ‖y‖ = 3 / 2) :
    ‖aeval y (exAE_B n)‖ ≤ (2 * (108 + 2 + 1 / 108)) ^ n ∧
      ((2 * (108 + 2 + 1 / 108) : ℝ)) ^ n < 227 ^ n := by
  constructor
  · refine (p2K_moment_norm_le n y _ (fun m ↦ aeval y (exAE_q m)) 108 (1 / 2) (by norm_num)
      (by norm_num) (p2K_one_sub_norm_ge y hy) (fun m hm ↦ ?_) (p2K_B_moment n hn y)).trans_eq ?_
    · exact (p2K_ratioheight m (Finset.mem_Icc.mp hm).1 y hy).trans
        (div_le_self (by positivity) (by norm_num))
    · norm_num
  · exact pow_lt_pow_left₀ p2K_height_const.2.1 (by norm_num) (by omega)

/-- **Cauchy's coefficient estimate on `|y| = 3/2` for the polynomial `B_n`** (App. B l.287-295,
audit B.31). The quotient in (eq:moment) is the polynomial `B_n` (`exAE_height_divisibility`), so
it is holomorphic in the whole disk although the circle encloses the zero `y = 1` of the
denominator: if `|B_n(y)| ≤ M` on `|y| = 3/2`, then `|a_{n,k}| ≤ (2/3)^k M` for every `k`. -/
theorem p2K_B_coeff (n k : ℕ) (M : ℝ) (hM : ∀ y : ℂ, ‖y‖ = 3 / 2 → ‖aeval y (exAE_B n)‖ ≤ M) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| ≤ (2 / 3) ^ k * M := by
  refine (exAF_cauchy_int (exAE_B n) (3 / 2) M (by norm_num) hM k).trans_eq ?_
  rw [div_eq_mul_inv, ← inv_pow, mul_comm]
  norm_num

/-- **Theorem `thm:height`, all-order height bound, (eq:height)** (App. B l.266-297, audit B.29).
For all `n ≥ 1` and `0 ≤ k ≤ 2n` (for `k > 2n` the coefficient is zero, and the statement holds
for every `k`): `|[y^k] B_n(y)| < 227^n (2/3)^k ≤ 227^n < 2^{8n}`. -/
theorem p2K_height (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    |(((exAE_B n).coeff k : ℤ) : ℝ)| < 227 ^ n * (2 / 3) ^ k ∧
      (227 : ℝ) ^ n * (2 / 3) ^ k ≤ 227 ^ n ∧ (227 : ℝ) ^ n < 2 ^ (8 * n) := by
  have hk : (0 : ℝ) < (2 / 3) ^ k := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h := p2K_B_coeff n k _ fun y hy ↦ (p2K_B_norm_circle n hn y hy).1
    refine h.trans_lt ?_
    rw [mul_comm]
    refine mul_lt_mul_of_pos_right ?_ hk
    exact pow_lt_pow_left₀ p2K_height_const.2.1 (by norm_num) (by omega)
  · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  · rw [pow_mul]
    exact pow_lt_pow_left₀ p2K_height_const.2.2 (by norm_num) (by omega)

/-! ### General lemmas on polynomials in a disk -/

/-- **Maximum modulus for a polynomial on a disk of radius `s`**: if `|P(z)| ≤ C` on the circle
`|z| = s`, `s > 0`, then `|P(z)| ≤ C` for `|z| ≤ s`. -/
theorem p2K_maxmod (P : ℂ[X]) (s C : ℝ) (hs : 0 < s) (hC : ∀ z : ℂ, ‖z‖ = s → ‖P.eval z‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ s) : ‖P.eval z‖ ≤ C := by
  have hd : DiffContOnCl ℂ (fun w : ℂ ↦ P.eval w) (Metric.ball (0 : ℂ) s) :=
    P.differentiable.diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ ?_
  · intro w hw
    rw [frontier_ball _ hs.ne'] at hw
    exact hC w (by simpa using hw)
  · rw [closure_ball _ hs.ne']
    simpa using hz

/-- **The sum of the absolute values of the monomials.** If `deg P ≤ D` and
`|[y^k] P| ≤ M s^{-k}` for every `k`, with `s > 0`, then for every `y`
`Σ_{k ≤ D} |[y^k] P| |y|^k ≤ (D + 1) M max(1, |y|/s)^D`; in particular it is at most `(D + 1) M`
for `|y| ≤ s`. -/
theorem p2K_monomials_le (P : ℂ[X]) (D : ℕ) (M s : ℝ) (hs : 0 < s)
    (hP : ∀ k, ‖P.coeff k‖ ≤ M * (s⁻¹) ^ k) (y : ℂ) :
    ∑ k ∈ Finset.range (D + 1), ‖P.coeff k * y ^ k‖ ≤ (D + 1) * M * max 1 (‖y‖ / s) ^ D := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (hP 0)
  have hterm : ∀ k ∈ Finset.range (D + 1),
      ‖P.coeff k * y ^ k‖ ≤ M * max 1 (‖y‖ / s) ^ D := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [norm_mul, norm_pow]
    calc ‖P.coeff k‖ * ‖y‖ ^ k ≤ M * (s⁻¹) ^ k * ‖y‖ ^ k := by gcongr; exact hP k
      _ = M * (‖y‖ / s) ^ k := by rw [mul_assoc, ← mul_pow, mul_comm s⁻¹, div_eq_mul_inv]
      _ ≤ M * max 1 (‖y‖ / s) ^ k := by gcongr; exact le_max_right _ _
      _ ≤ M * max 1 (‖y‖ / s) ^ D := by
          gcongr
          exact le_max_left _ _
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ### The disk `|y| ≤ 3/2` and arbitrary `y` -/

/-- The complex polynomial `B_n`. -/
theorem p2K_B_map_eval (n : ℕ) (y : ℂ) :
    ((exAE_B n).map (Int.castRingHom ℂ)).eval y = aeval y (exAE_B n) := by
  rw [eval_map, aeval_def, algebraMap_int_eq]

/-- "The maximum modulus principle gives `|B_n(y)| ≤ 227^n` on the closed disk" `|y| ≤ 3/2`
(App. B l.311-312, audit B.34), for every `n`. -/
theorem p2K_B_norm_disk (n : ℕ) (y : ℂ) (hy : ‖y‖ ≤ 3 / 2) :
    ‖aeval y (exAE_B n)‖ ≤ 227 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p2K_B_zero, map_zero, norm_zero]
    norm_num
  · have h := p2K_maxmod ((exAE_B n).map (Int.castRingHom ℂ)) (3 / 2) (227 ^ n) (by norm_num)
      (fun z hz ↦ by
        rw [p2K_B_map_eval]
        have h1 := p2K_B_norm_circle n hn z hz
        exact h1.1.trans h1.2.le) y hy
    rwa [p2K_B_map_eval] at h

/-- The coefficients of `B_n` over `ℂ`: `|[y^k] B_n| ≤ 227^n (3/2)^{-k}` for every `n`, `k`. -/
theorem p2K_B_coeff_complex (n k : ℕ) :
    ‖((exAE_B n).map (Int.castRingHom ℂ)).coeff k‖ ≤ 227 ^ n * ((3 / 2 : ℝ)⁻¹) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p2K_B_zero, Polynomial.map_zero, coeff_zero, norm_zero]
    positivity
  · have h := (p2K_height n hn k).1.le
    rw [coeff_map, eq_intCast, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    refine h.trans_eq ?_
    norm_num

/-- `deg B_n ≤ 2n` for every `n`. -/
theorem p2K_B_natDegree (n : ℕ) : (exAE_B n).natDegree ≤ 2 * n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p2K_B_zero, natDegree_zero]
  · exact (exAE_height_divisibility n hn).2

/-- `B_n(y) = Σ_{k=0}^{2n} a_{n,k} y^k`, `a_{n,k} = [y^k] B_n`. -/
theorem p2K_B_eval_sum (n : ℕ) (y : ℂ) : aeval y (exAE_B n) =
    ∑ k ∈ Finset.range (2 * n + 1), ((exAE_B n).coeff k : ℂ) * y ^ k := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (p2K_B_natDegree n))]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [zsmul_eq_mul]

/-- "(eq:height) bounds the sum of the absolute values of the monomials of `B_n` by
`(2n + 1) 227^n` there" (App. B l.312-313, audit B.34): for `|y| ≤ 3/2`,
`Σ_{k=0}^{2n} |a_{n,k} y^k| ≤ (2n + 1) 227^n`, and `B_n(y)` is the sum of these monomials. -/
theorem p2K_B_monomials (n : ℕ) (y : ℂ) (hy : ‖y‖ ≤ 3 / 2) :
    ∑ k ∈ Finset.range (2 * n + 1), ‖((exAE_B n).coeff k : ℂ) * y ^ k‖ ≤ (2 * n + 1) * 227 ^ n ∧
      aeval y (exAE_B n) =
        ∑ k ∈ Finset.range (2 * n + 1), ((exAE_B n).coeff k : ℂ) * y ^ k := by
  constructor
  · have h := p2K_monomials_le ((exAE_B n).map (Int.castRingHom ℂ)) (2 * n) (227 ^ n) (3 / 2)
      (by norm_num) (p2K_B_coeff_complex n) y
    have h1 : max 1 (‖y‖ / (3 / 2)) = 1 := max_eq_left (by linarith)
    rw [h1, one_pow, mul_one] at h
    simpa [coeff_map] using h
  · exact p2K_B_eval_sum n y

/-- **The bound at an arbitrary complex point** (App. I l.309-313, audit I.37, first clause), "by
summing (eq:height)": for every complex `y₀` and every `n`,
`|B_n(y₀)| ≤ (2n + 1) 227^n max(1, 2|y₀|/3)^{2n}`. -/
theorem p2K_B_norm_all (n : ℕ) (y₀ : ℂ) :
    ‖aeval y₀ (exAE_B n)‖ ≤ (2 * n + 1) * 227 ^ n * max 1 (2 * ‖y₀‖ / 3) ^ (2 * n) := by
  have h := p2K_monomials_le ((exAE_B n).map (Int.castRingHom ℂ)) (2 * n) (227 ^ n) (3 / 2)
    (by norm_num) (p2K_B_coeff_complex n) y₀
  have h1 : ‖y₀‖ / (3 / 2) = 2 * ‖y₀‖ / 3 := by ring
  rw [h1] at h
  rw [p2K_B_eval_sum]
  refine (norm_sum_le _ _).trans ?_
  simpa [coeff_map] using h

end Ising3D
