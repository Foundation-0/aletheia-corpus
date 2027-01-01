import Ising.PaperII.Moments.Transforms.Catalan

/-!
# Stage ExAF: the Catalan inverse on the disc `|ξ| ≤ 1/37` and the pointwise bound on `D`

Appendix "Sharper coefficient heights and exact modular recovery" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 3939 (inventory
entry J105, second and third claims): "The nonnegative coefficients of the Catalan inverse
`ζ(ξ)` imply that `|ξ| ≤ 1/37` gives `|ζ| ≤ 1/34` (indeed `34/1225 > 1/37`). Equation
(field:D-transform) therefore gives `|D_L(y, ξ)| ≤ 1/33 + 35/(33·11) < 2/11` on this domain."

Here `ζ(ξ) = Σ_{n ≥ 1} Cat_n ξ^n` is the Catalan series `exAA_cat` of stage ExAA, the formal
inverse of `ξ = ζ/(1+ζ)²`, and (field:D-transform) is
`D = ζ/(1-ζ) - (1+ζ)/(1-ζ) · ρ(y, ζ)` with `|ρ| ≤ 1/11` for `|ζ| ≤ 1/34`.

* `exAF_cb_partial`: for `0 ≤ r ≤ 1/37` the partial sums of `Σ_{n ≥ 0} Cat_n r^n = 1 + ζ(r)` are
  at most `35/34` (induction with the Catalan recursion and `(1/37)(35/34)² ≤ 1/34`);
* `exAF_cb_summable`, `exAF_cb_norm_le`, `exAF_cb_eq`: for complex `|ξ| ≤ 1/37` the series
  `ζ(ξ)` converges absolutely, `|ζ(ξ)| ≤ 1/34`, and `ζ(ξ) = ξ (1 + ζ(ξ))²`;
* `exAF_cb_const`: `1/37 < 34/1225 = (1/34)/(1 + 1/34)²`;
* `exAF_cb_D_pointwise`: `|ζ/(1-ζ) - (1+ζ)/(1-ζ) ρ| ≤ 1/33 + 35/(33·11) < 2/11` whenever
  `|ζ| ≤ 1/34` and `|ρ| ≤ 1/11`.

Everything here is generic.
-/

set_option autoImplicit false

namespace Ising3D

/-- For a nonnegative real sequence `a`, the truncated Cauchy square is at most the square of
the truncated sum: `Σ_{n ≤ N} Σ_{i+j=n} a_i a_j ≤ (Σ_{i ≤ N} a_i)²`. -/
theorem exAF_cb_antidiagonal_le (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * a p.2 ≤
      (∑ i ∈ Finset.range (N + 1), a i) ^ 2 := by
  have h1 : ∀ n ∈ Finset.range (N + 1), Finset.HasAntidiagonal.antidiagonal n =
      ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 + p.2 = n) := by
    intro n hn
    ext ⟨i, j⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hn ⊢
    omega
  have h2 : ∑ n ∈ Finset.range (N + 1),
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * a p.2 =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        if p.1 + p.2 ∈ Finset.range (N + 1) then a p.1 * a p.2 else 0 := by
    rw [Finset.sum_congr rfl fun n hn ↦ by rw [h1 n hn, Finset.sum_filter], Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_ite_eq]
  rw [h2, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_le_sum fun p _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (ha _) (ha _)

/-- For `0 ≤ r ≤ 1/37` the partial sums of `Σ_{n ≥ 0} Cat_n r^n` are at most `35/34`. -/
theorem exAF_cb_partial (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 37) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * r ^ n ≤ 35 / 34 := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, catalan_zero]
    norm_num
  | succ N ih =>
    have hG0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * r ^ n :=
      Finset.sum_nonneg fun n _ ↦ by positivity
    have e : ∀ k : ℕ, (catalan (k + 1) : ℝ) * r ^ (k + 1) =
        r * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          ((catalan p.1 : ℝ) * r ^ p.1) * ((catalan p.2 : ℝ) * r ^ p.2) := by
      intro k
      rw [catalan_succ', Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
      push_cast
      ring
    have key : ∑ k ∈ Finset.range (N + 1), (catalan (k + 1) : ℝ) * r ^ (k + 1) ≤
        r * (∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * r ^ n) ^ 2 := by
      rw [Finset.sum_congr rfl fun k _ ↦ e k, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (exAF_cb_antidiagonal_le (fun n ↦ (catalan n : ℝ) * r ^ n) (fun n ↦ by positivity) N) hr0
    have hsq : (∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * r ^ n) ^ 2 ≤ (35 / 34) ^ 2 :=
      pow_le_pow_left₀ hG0 ih 2
    have hmul : r * (∑ n ∈ Finset.range (N + 1), (catalan n : ℝ) * r ^ n) ^ 2 ≤
        1 / 37 * (35 / 34) ^ 2 :=
      mul_le_mul hr hsq (sq_nonneg _) (by norm_num)
    rw [Finset.sum_range_succ', catalan_zero]
    norm_num at hmul ⊢
    linarith

/-- The modulus of the `n`-th term of the Catalan series at a complex `ξ`: it is `0` for `n = 0`
and `Cat_n |ξ|^n` for `n ≥ 1`. -/
theorem exAF_cb_norm_term (ξ : ℂ) (n : ℕ) :
    ‖((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n‖ =
      if n = 0 then 0 else (catalan n : ℝ) * ‖ξ‖ ^ n := by
  rw [exAA_cat_coeff]
  split_ifs with h
  · simp
  · rw [norm_mul, norm_pow, Int.cast_natCast, Complex.norm_natCast]

/-- For complex `|ξ| ≤ 1/37` every partial sum of the moduli of the terms of the Catalan series
`ζ(ξ)` is at most `1/34` (it equals the partial sum of `Σ_n Cat_n |ξ|^n` minus `1`). -/
theorem exAF_cb_norm_sum_le (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1 / 37) (M : ℕ) :
    ∑ n ∈ Finset.range M, ‖((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n‖ ≤ 1 / 34 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [Finset.sum_range_zero]
    norm_num
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    have h := exAF_cb_partial ‖ξ‖ (norm_nonneg ξ) hξ N
    rw [Finset.sum_range_succ', catalan_zero] at h
    rw [Finset.sum_range_succ', exAF_cb_norm_term ξ 0,
      Finset.sum_congr rfl fun k _ ↦ exAF_cb_norm_term ξ (k + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
    norm_num at h
    linarith

/-- For complex `|ξ| ≤ 1/37` the Catalan series `ζ(ξ)` is absolutely summable. -/
theorem exAF_cb_norm_summable (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1 / 37) :
    Summable fun n : ℕ ↦ ‖((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n‖ :=
  summable_of_sum_range_le (fun _ ↦ norm_nonneg _) (exAF_cb_norm_sum_le ξ hξ)

/-- For complex `|ξ| ≤ 1/37` the full Catalan generating series `Σ_{n ≥ 0} Cat_n ξ^n = 1 + ζ(ξ)`
is absolutely summable. -/
theorem exAF_cb_catalan_norm_summable (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1 / 37) :
    Summable fun n : ℕ ↦ ‖(catalan n : ℂ) * ξ ^ n‖ := by
  refine summable_of_sum_range_le (c := 35 / 34) (fun _ ↦ norm_nonneg _) fun M ↦ ?_
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [Finset.sum_range_zero]
    norm_num
  · obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
    have h := exAF_cb_partial ‖ξ‖ (norm_nonneg ξ) hξ N
    rw [Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_pow, Complex.norm_natCast]]
    exact h

/-- For complex `|ξ| ≤ 1/37` the Catalan series `ζ(ξ) = Σ_n [ξ^n] ζ · ξ^n` is summable. -/
theorem exAF_cb_summable (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1 / 37) :
    Summable fun n : ℕ ↦ ((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n :=
  (exAF_cb_norm_summable ξ hξ).of_norm

/-- "`|ξ| ≤ 1/37` gives `|ζ| ≤ 1/34`" (tex 3939): the sum of the Catalan series at a complex
`ξ` with `|ξ| ≤ 1/37` has modulus at most `1/34`. -/
theorem exAF_cb_norm_le (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1 / 37) :
    ‖∑' n : ℕ, ((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n‖ ≤ 1 / 34 :=
  (norm_tsum_le_tsum_norm (exAF_cb_norm_summable ξ hξ)).trans
    (Real.tsum_le_of_sum_range_le (fun _ ↦ norm_nonneg _) (exAF_cb_norm_sum_le ξ hξ))

/-- On the disc `|ξ| ≤ 1/37` the sum of the Catalan series satisfies `ζ = ξ (1 + ζ)²`: it is the
inverse of `ξ = ζ/(1+ζ)²`. -/
theorem exAF_cb_eq (ξ : ℂ) (hξ : ‖ξ‖ ≤ 1 / 37) :
    (∑' n : ℕ, ((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n) =
      ξ * (1 + ∑' n : ℕ, ((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n) ^ 2 := by
  have hfn := exAF_cb_catalan_norm_summable ξ hξ
  have hf : Summable fun n : ℕ ↦ (catalan n : ℂ) * ξ ^ n := hfn.of_norm
  have hz : (∑' n : ℕ, ((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n) =
      ∑' n : ℕ, (catalan (n + 1) : ℂ) * ξ ^ (n + 1) := by
    rw [(exAF_cb_summable ξ hξ).tsum_eq_zero_add, exAA_cat_coeff]
    simp [exAA_cat_coeff]
  have h1 : (1 + ∑' n : ℕ, ((PowerSeries.coeff n exAA_cat : ℤ) : ℂ) * ξ ^ n) =
      ∑' n : ℕ, (catalan n : ℂ) * ξ ^ n := by
    rw [hz, hf.tsum_eq_zero_add, catalan_zero]
    simp
  have h2 : (∑' n : ℕ, (catalan n : ℂ) * ξ ^ n) ^ 2 =
      ∑' n : ℕ, (catalan (n + 1) : ℂ) * ξ ^ n := by
    rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hfn]
    refine tsum_congr fun n ↦ ?_
    rw [catalan_succ', Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    push_cast
    ring
  rw [h1, h2, hz, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  ring

/-- "Indeed `34/1225 > 1/37`" (tex 3939), where `34/1225 = ξ(1/34) = (1/34)/(1 + 1/34)²`. -/
theorem exAF_cb_const :
    (1 / 37 : ℝ) < 34 / 1225 ∧ (34 / 1225 : ℝ) = (1 / 34) / (1 + 1 / 34) ^ 2 := by
  norm_num

/-- "Equation (field:D-transform) therefore gives `|D| ≤ 1/33 + 35/(33·11) < 2/11`" (tex 3939):
for `|ζ| ≤ 1/34` and `|ρ| ≤ 1/11`, the value `D = ζ/(1-ζ) - (1+ζ)/(1-ζ) ρ` of
(field:D-transform) has modulus at most `1/33 + 35/(33·11)`, which is less than `2/11`. -/
theorem exAF_cb_D_pointwise (ζ ρ : ℂ) (hζ : ‖ζ‖ ≤ 1 / 34) (hρ : ‖ρ‖ ≤ 1 / 11) :
    ‖ζ / (1 - ζ) - (1 + ζ) / (1 - ζ) * ρ‖ ≤ 1 / 33 + 35 / (33 * 11) ∧
      (1 / 33 + 35 / (33 * 11) : ℝ) < 2 / 11 := by
  refine ⟨?_, by norm_num⟩
  have h1 : 33 / 34 ≤ ‖1 - ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one] at h
    linarith
  have h2 : ‖1 + ζ‖ ≤ 35 / 34 := by
    have h := norm_add_le (1 : ℂ) ζ
    rw [norm_one] at h
    linarith
  have hpos : 0 < ‖1 - ζ‖ := by linarith
  have h3 : ‖ζ / (1 - ζ)‖ ≤ 1 / 33 := by
    rw [norm_div, div_le_iff₀ hpos]
    linarith
  have h5 : ‖1 + ζ‖ / ‖1 - ζ‖ ≤ 35 / 33 := by
    rw [div_le_iff₀ hpos]
    linarith
  have h4 : ‖(1 + ζ) / (1 - ζ) * ρ‖ ≤ 35 / (33 * 11) := by
    rw [norm_mul, norm_div]
    calc ‖1 + ζ‖ / ‖1 - ζ‖ * ‖ρ‖ ≤ 35 / 33 * (1 / 11) :=
          mul_le_mul h5 hρ (norm_nonneg _) (by norm_num)
      _ = 35 / (33 * 11) := by norm_num
  exact (norm_sub_le _ _).trans (add_le_add h3 h4)

end Ising3D
