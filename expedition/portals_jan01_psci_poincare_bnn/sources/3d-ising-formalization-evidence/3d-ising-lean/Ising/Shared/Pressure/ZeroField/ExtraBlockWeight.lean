import Ising.Shared.Pressure.ZeroField.Second

/-!
# Zero-field reductions, complements to stage Z5: exact forms of the block weight (RG-SECOND-v1)

Further exact simplifications of the second-stage block weight
`W_K(H₁, …, H₆) = Π_i 2cosh(K(H_i + 1)) + Π_i 2cosh(K(H_i - 1))` (`zeroField_Wsecond`); the
message form `W_K = 2 Π A_K(H_i) cosh(Σ b_K(H_i))` is `zeroField_Wsecond_eq`.

* `zeroFieldExtra_Wsecond_perm`, `zeroFieldExtra_Wsecond_neg`: `W_K` is invariant under all
  permutations of its six arguments and under the simultaneous sign reversal `H_i → -H_i`.
* `zeroFieldExtra_Wsecond_poly`: the polynomial form
  `W_K = 2 (2cosh K)⁶ [Π_i cosh(K H_i)] [1 + t² e₂(z) + t⁴ e₄(z) + t⁶ e₆(z)]`, `t = tanh K`,
  `z_i = tanh(K H_i)`, `e_j` the elementary symmetric polynomials (`zeroField_E`).
* `zeroFieldExtra_Wsecond_hist`: the histogram form. With `n_h` the number of fields equal to
  `h ∈ {-5, -3, -1, 1, 3, 5}` (`zeroFieldExtra_hist`), `u = cosh 2K`, `d = cosh 4K`,
  `e = cosh 6K`:
  `W_K = 64 [u^{n₁+n₋₃} d^{n₃+n₋₅} e^{n₅} + u^{n₋₁+n₃} d^{n₋₃+n₅} e^{n₋₅}]`;
  `zeroFieldExtra_cosh_four`, `zeroFieldExtra_cosh_six`: `d = 2u² - 1`, `e = 4u³ - 3u`.
-/

open Filter Topology MeasureTheory
open scoped Polynomial

namespace Ising3D

noncomputable section

open Classical

/-! ### Symmetries -/

/-- The block weight is invariant under all permutations of its six field arguments. -/
theorem zeroFieldExtra_Wsecond_perm (K : ℝ) (H : Fin 6 → ℝ) (σ : Equiv.Perm (Fin 6)) :
    zeroField_Wsecond K (fun i ↦ H (σ i)) = zeroField_Wsecond K H := by
  unfold zeroField_Wsecond
  rw [Equiv.prod_comp σ (fun i ↦ 2 * Real.cosh (K * (H i + 1))),
    Equiv.prod_comp σ (fun i ↦ 2 * Real.cosh (K * (H i - 1)))]

/-- The block weight is invariant under the simultaneous sign reversal `H_i → -H_i`. -/
theorem zeroFieldExtra_Wsecond_neg (K : ℝ) (H : Fin 6 → ℝ) :
    zeroField_Wsecond K (fun i ↦ -H i) = zeroField_Wsecond K H := by
  have h1 : ∀ i, 2 * Real.cosh (K * (-H i + 1)) = 2 * Real.cosh (K * (H i - 1)) := fun i ↦ by
    rw [← Real.cosh_neg, show -(K * (-H i + 1)) = K * (H i - 1) by ring]
  have h2 : ∀ i, 2 * Real.cosh (K * (-H i - 1)) = 2 * Real.cosh (K * (H i + 1)) := fun i ↦ by
    rw [← Real.cosh_neg, show -(K * (-H i - 1)) = K * (H i + 1) by ring]
  unfold zeroField_Wsecond
  rw [Finset.prod_congr rfl fun i _ ↦ h1 i, Finset.prod_congr rfl fun i _ ↦ h2 i, add_comm]

/-! ### The polynomial form -/

/-- `e₀ = 1`. -/
theorem zeroFieldExtra_E_zero (z : Fin 6 → ℝ) : zeroField_E 0 z = 1 := by
  simp [zeroField_E]

/-- The generating function of the elementary symmetric polynomials of six variables:
`Π_i (1 + a z_i) = Σ_{j ≤ 6} a^j e_j(z)`. -/
theorem zeroFieldExtra_prod_one_add (a : ℝ) (z : Fin 6 → ℝ) :
    ∏ i, (1 + a * z i) = ∑ j ∈ Finset.range 7, a ^ j * zeroField_E j z := by
  rw [Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroField_E, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hT).2]

/-- A single first-stage factor: `2cosh(K(h ± 1)) = 2cosh K cosh(Kh) (1 ± tanh K tanh(Kh))`. -/
theorem zeroFieldExtra_factor_poly (K h : ℝ) :
    2 * Real.cosh (K * (h + 1)) =
        2 * Real.cosh K * Real.cosh (K * h) * (1 + Real.tanh K * Real.tanh (K * h)) ∧
      2 * Real.cosh (K * (h - 1)) =
        2 * Real.cosh K * Real.cosh (K * h) * (1 + -Real.tanh K * Real.tanh (K * h)) := by
  have hc1 : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have hc2 : Real.cosh (K * h) ≠ 0 := (Real.cosh_pos _).ne'
  constructor
  · rw [mul_add, mul_one, Real.cosh_add, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp
  · rw [mul_sub, mul_one, Real.cosh_sub, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    field_simp
    ring

/-- **(polynomial form)** `W_K = 2 (2cosh K)⁶ [Π_i cosh(K H_i)] [1 + t² e₂(z) + t⁴ e₄(z) +
t⁶ e₆(z)]` with `t = tanh K`, `z_i = tanh(K H_i)`: expanding `Π_i (1 + s t z_i)` and summing
over `s = ±1`, only the even subsets survive. -/
theorem zeroFieldExtra_Wsecond_poly (K : ℝ) (H : Fin 6 → ℝ) :
    zeroField_Wsecond K H = 2 * (2 * Real.cosh K) ^ 6 * (∏ i, Real.cosh (K * H i)) *
      (1 + Real.tanh K ^ 2 * zeroField_E 2 (fun i ↦ Real.tanh (K * H i)) +
        Real.tanh K ^ 4 * zeroField_E 4 (fun i ↦ Real.tanh (K * H i)) +
        Real.tanh K ^ 6 * zeroField_E 6 (fun i ↦ Real.tanh (K * H i))) := by
  have hp : ∏ i, 2 * Real.cosh (K * (H i + 1)) = ∏ i, (2 * Real.cosh K * Real.cosh (K * H i) *
      (1 + Real.tanh K * Real.tanh (K * H i))) :=
    Finset.prod_congr rfl fun i _ ↦ (zeroFieldExtra_factor_poly K (H i)).1
  have hm : ∏ i, 2 * Real.cosh (K * (H i - 1)) = ∏ i, (2 * Real.cosh K * Real.cosh (K * H i) *
      (1 + -Real.tanh K * Real.tanh (K * H i))) :=
    Finset.prod_congr rfl fun i _ ↦ (zeroFieldExtra_factor_poly K (H i)).2
  rw [zeroField_Wsecond, hp, hm]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zeroFieldExtra_prod_one_add, Finset.sum_range_succ, Finset.sum_range_zero,
    zeroFieldExtra_E_zero]
  ring

/-! ### The histogram form -/

/-- The field histogram `n_h`: the number of the six fields equal to `h`. -/
def zeroFieldExtra_hist (H : Fin 6 → ℝ) (h : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ H i = h).card

/-- `cosh 4K = 2 cosh² 2K - 1`. -/
theorem zeroFieldExtra_cosh_four (K : ℝ) :
    Real.cosh (4 * K) = 2 * Real.cosh (2 * K) ^ 2 - 1 := by
  rw [show 4 * K = 2 * (2 * K) by ring, Real.cosh_two_mul (2 * K), Real.cosh_sq (2 * K)]
  ring

/-- `cosh 6K = 4 cosh³ 2K - 3 cosh 2K`. -/
theorem zeroFieldExtra_cosh_six (K : ℝ) :
    Real.cosh (6 * K) = 4 * Real.cosh (2 * K) ^ 3 - 3 * Real.cosh (2 * K) := by
  rw [show 6 * K = 3 * (2 * K) by ring, Real.cosh_three_mul]

/-- **(histogram form)** if all six fields are in `{-5, -3, -1, 1, 3, 5}`, then with `n_h` the
number of fields equal to `h`, `u = cosh 2K`, `d = cosh 4K`, `e = cosh 6K`:
`W_K = 64 [u^{n₁+n₋₃} d^{n₃+n₋₅} e^{n₅} + u^{n₋₁+n₃} d^{n₋₃+n₅} e^{n₋₅}]`. -/
theorem zeroFieldExtra_Wsecond_hist (K : ℝ) (H : Fin 6 → ℝ)
    (hH : ∀ i, H i = -5 ∨ H i = -3 ∨ H i = -1 ∨ H i = 1 ∨ H i = 3 ∨ H i = 5) :
    zeroField_Wsecond K H = 64 *
      (Real.cosh (2 * K) ^ (zeroFieldExtra_hist H 1 + zeroFieldExtra_hist H (-3)) *
          Real.cosh (4 * K) ^ (zeroFieldExtra_hist H 3 + zeroFieldExtra_hist H (-5)) *
          Real.cosh (6 * K) ^ zeroFieldExtra_hist H 5 +
        Real.cosh (2 * K) ^ (zeroFieldExtra_hist H (-1) + zeroFieldExtra_hist H 3) *
          Real.cosh (4 * K) ^ (zeroFieldExtra_hist H (-3) + zeroFieldExtra_hist H 5) *
          Real.cosh (6 * K) ^ zeroFieldExtra_hist H (-5)) := by
  have cneg : ∀ a b : ℝ, a = -b → Real.cosh a = Real.cosh b := fun a b h ↦ by
    rw [h, Real.cosh_neg]
  have key1 : ∀ i, 2 * Real.cosh (K * (H i + 1)) = 2 *
      (Real.cosh (2 * K) ^ ((if H i = 1 then 1 else 0) + (if H i = -3 then 1 else 0)) *
        Real.cosh (4 * K) ^ ((if H i = 3 then 1 else 0) + (if H i = -5 then 1 else 0)) *
        Real.cosh (6 * K) ^ (if H i = 5 then 1 else 0)) := by
    intro i
    rcases hH i with h | h | h | h | h | h <;> rw [h]
    · rw [cneg (K * (-5 + 1)) (4 * K) (by ring)]
      norm_num
    · rw [cneg (K * (-3 + 1)) (2 * K) (by ring)]
      norm_num
    · rw [show K * (-1 + 1) = 0 by ring, Real.cosh_zero]
      norm_num
    · rw [show K * (1 + 1) = 2 * K by ring]
      norm_num
    · rw [show K * (3 + 1) = 4 * K by ring]
      norm_num
    · rw [show K * (5 + 1) = 6 * K by ring]
      norm_num
  have key2 : ∀ i, 2 * Real.cosh (K * (H i - 1)) = 2 *
      (Real.cosh (2 * K) ^ ((if H i = -1 then 1 else 0) + (if H i = 3 then 1 else 0)) *
        Real.cosh (4 * K) ^ ((if H i = -3 then 1 else 0) + (if H i = 5 then 1 else 0)) *
        Real.cosh (6 * K) ^ (if H i = -5 then 1 else 0)) := by
    intro i
    rcases hH i with h | h | h | h | h | h <;> rw [h]
    · rw [cneg (K * (-5 - 1)) (6 * K) (by ring)]
      norm_num
    · rw [cneg (K * (-3 - 1)) (4 * K) (by ring)]
      norm_num
    · rw [cneg (K * (-1 - 1)) (2 * K) (by ring)]
      norm_num
    · rw [show K * (1 - 1) = 0 by ring, Real.cosh_zero]
      norm_num
    · rw [show K * (3 - 1) = 2 * K by ring]
      norm_num
    · rw [show K * (5 - 1) = 4 * K by ring]
      norm_num
  rw [zeroField_Wsecond, Finset.prod_congr rfl fun i _ ↦ key1 i,
    Finset.prod_congr rfl fun i _ ↦ key2 i]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, ← Finset.card_filter,
    zeroFieldExtra_hist]
  ring

end

end Ising3D
