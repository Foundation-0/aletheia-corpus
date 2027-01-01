import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAB: infinite products `∏ (1 - c_n x^n)` with nonnegative `c_n` (tex 3976-3977)

Generic real analysis for a sequence `c_n ≥ 0` and a point `x ≥ 0` with `c_n x^n < 1`. Write
`b_N = ∑_{n ∣ N} n c_n^{N/n}` (`exAB_divSum`) and assume `∑_N b_N x^N / N < ∞`. Then

* `exAB_hasSum_neg_log`: `∑_n -log(1 - c_n x^n) = ∑_N b_N x^N / N` ("expanding the negative
  logarithms with nonnegative terms shows that their sum is exactly the moment series");
* `exAB_tendsto_prod`: the partial products `∏_{n ≤ R} (1 - c_n x^n)` converge to
  `exp(-∑_N b_N x^N / N)`;
* `exAB_prod_truncation`: omitting the factors with `n > R` changes the logarithm by an amount
  between `0` and `∑_{N > R} b_N x^N / N` ("omitting the factors with `n > R` omits only powers
  of `x` of degree greater than `R`, with coefficients bounded by the corresponding full moment
  coefficients");
* `exAB_abs_log_le`: `|log(1 - t)| ≤ 2t` for `0 ≤ t ≤ 1/2`.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- The divisor sum `b_N = ∑_{n ∣ N} n c_n^{N/n}` of a sequence `c` (the right side of the
divisor relation `field:moments`, tex 716-718, in scaled form). -/
noncomputable def exAB_divSum (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ N.divisors, (n : ℝ) * c n ^ (N / n)

/-- The divisor sum of a nonnegative sequence is nonnegative. -/
theorem exAB_divSum_nonneg (c : ℕ → ℝ) (hc : ∀ n : ℕ, 0 ≤ c n) (N : ℕ) :
    0 ≤ exAB_divSum c N :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hc n) _)

/-- Collecting the terms `(c_n x^n)^k / k` with `n k = N`:
`∑_{n k = N} (c_n x^n)^k / k = b_N x^N / N`. -/
theorem exAB_fiber_sum (c : ℕ → ℝ) (x : ℝ) (N : ℕ) :
    ∑ d ∈ N.divisorsAntidiagonal, (c d.1 * x ^ d.1) ^ d.2 / (d.2 : ℝ) =
      exAB_divSum c N * x ^ N / N := by
  rw [exAB_divSum, Finset.sum_mul, Finset.sum_div]
  refine (Finset.sum_congr rfl fun d hd ↦ ?_).trans
    (Nat.sum_divisorsAntidiagonal fun a b ↦ (a : ℝ) * c a ^ b * x ^ N / N)
  obtain ⟨hmul, hN⟩ := Nat.mem_divisorsAntidiagonal.1 hd
  have ha : (d.1 : ℝ) ≠ 0 := by
    intro h
    apply hN
    rw [← hmul, Nat.cast_eq_zero.1 h, zero_mul]
  have hb : (d.2 : ℝ) ≠ 0 := by
    intro h
    apply hN
    rw [← hmul, Nat.cast_eq_zero.1 h, mul_zero]
  rw [← hmul, mul_pow, ← pow_mul]
  push_cast
  field_simp

/-- `-log(1 - t) ≥ 0` for `0 ≤ t < 1`. -/
theorem exAB_neg_log_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : 0 ≤ -Real.log (1 - t) :=
  neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))

/-- **Bound for the logarithm of a factor (tex 3976).** `|log(1 - t)| ≤ 2t` for
`0 ≤ t ≤ 1/2`. -/
theorem exAB_abs_log_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : |Real.log (1 - t)| ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith)), ← Real.log_inv]
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  have h2 : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

/-- **The logarithms of the factors sum to the moment series (tex 3976).** Let `c_n ≥ 0`,
`x ≥ 0`, `c_n x^n < 1` for `n ≥ 1`, and assume that `∑_{N ≥ 1} b_N x^N / N` converges, where
`b_N = ∑_{n ∣ N} n c_n^{N/n}`. Then `∑_{n ≥ 1} -log(1 - c_n x^n) = ∑_{N ≥ 1} b_N x^N / N`. -/
theorem exAB_hasSum_neg_log (c : ℕ → ℝ) (x : ℝ) (hc : ∀ n : ℕ, 0 ≤ c n) (hx : 0 ≤ x)
    (hlt : ∀ n : ℕ, 1 ≤ n → c n * x ^ n < 1)
    (hS : Summable fun N : ℕ ↦ exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) :
    HasSum (fun n : ℕ ↦ -Real.log (1 - c (n + 1) * x ^ (n + 1)))
      (∑' N : ℕ, exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
  let G : ℕ → ℝ := fun N ↦ exAB_divSum c N * x ^ N / (N : ℝ)
  let F : ℕ+ × ℕ+ → ℝ := fun p ↦ (c p.1 * x ^ (p.1 : ℕ)) ^ (p.2 : ℕ) / ((p.2 : ℕ) : ℝ)
  have hFnn : ∀ p, 0 ≤ F p := fun p ↦
    div_nonneg (pow_nonneg (mul_nonneg (hc _) (pow_nonneg hx _)) _) (Nat.cast_nonneg _)
  have hfib : ∀ N : ℕ+, ∑ d : Nat.divisorsAntidiagonal (N : ℕ),
      F (sigmaAntidiagonalEquivProd ⟨N, d⟩) = G N := by
    intro N
    show _ = exAB_divSum c N * x ^ (N : ℕ) / ((N : ℕ) : ℝ)
    rw [← exAB_fiber_sum c x N]
    exact Finset.sum_coe_sort (Nat.divisorsAntidiagonal (N : ℕ))
      (fun d ↦ (c d.1 * x ^ d.1) ^ d.2 / (d.2 : ℝ))
  have hSp : Summable fun N : ℕ+ ↦ G N := summable_pnat_iff_summable_succ.2 hS
  have hsig : Summable (F ∘ sigmaAntidiagonalEquivProd) := by
    refine (summable_sigma_of_nonneg (f := F ∘ sigmaAntidiagonalEquivProd)
      fun p ↦ hFnn _).2 ⟨fun N ↦ (hasSum_fintype _).summable, ?_⟩
    have hrw : (fun N : ℕ+ ↦ ∑' d : Nat.divisorsAntidiagonal (N : ℕ),
        (F ∘ sigmaAntidiagonalEquivProd) ⟨N, d⟩) = fun N : ℕ+ ↦ G N := by
      funext N
      rw [tsum_fintype]
      exact hfib N
    rw [hrw]
    exact hSp
  have hT : HasSum (fun N : ℕ+ ↦ G N) (∑' p, (F ∘ sigmaAntidiagonalEquivProd) p) := by
    have h := hsig.hasSum.sigma fun N ↦ hasSum_fintype
      (fun d : Nat.divisorsAntidiagonal (N : ℕ) ↦ (F ∘ sigmaAntidiagonalEquivProd) ⟨N, d⟩)
    have hrw : (fun N : ℕ+ ↦ ∑ d : Nat.divisorsAntidiagonal (N : ℕ),
        (F ∘ sigmaAntidiagonalEquivProd) ⟨N, d⟩) = fun N : ℕ+ ↦ G N := funext hfib
    rw [hrw] at h
    exact h
  have hT2 : HasSum (fun N : ℕ ↦ G (N + 1)) (∑' p, (F ∘ sigmaAntidiagonalEquivProd) p) :=
    hasSum_pnat_iff_hasSum_succ.1 hT
  have hFsum : HasSum F (∑' p, (F ∘ sigmaAntidiagonalEquivProd) p) :=
    (Equiv.hasSum_iff sigmaAntidiagonalEquivProd).1 hsig.hasSum
  have hrow : ∀ n : ℕ+, HasSum (fun k : ℕ+ ↦ F (n, k))
      (-Real.log (1 - c n * x ^ (n : ℕ))) := by
    intro n
    have h0 : 0 ≤ c n * x ^ (n : ℕ) := mul_nonneg (hc _) (pow_nonneg hx _)
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := c n * x ^ (n : ℕ))
      (by rw [abs_of_nonneg h0]; exact hlt n n.pos)
    refine (hasSum_pnat_iff_hasSum_succ
      (f := fun k : ℕ ↦ (c n * x ^ (n : ℕ)) ^ k / (k : ℝ))).2 ?_
    simpa using h
  have hcol := hFsum.prod_fiberwise hrow
  have hfin := (hasSum_pnat_iff_hasSum_succ
    (f := fun n : ℕ ↦ -Real.log (1 - c n * x ^ n))).1 hcol
  have key : ∑' N : ℕ, G (N + 1) = ∑' p, (F ∘ sigmaAntidiagonalEquivProd) p := hT2.tsum_eq
  show HasSum _ (∑' N : ℕ, G (N + 1))
  rw [key]
  exact hfin

/-- **Convergence of the partial products (tex 3976-3977).** Under the hypotheses of
`exAB_hasSum_neg_log`, the partial products `∏_{n=1}^{R} (1 - c_n x^n)` converge to
`exp(-∑_{N ≥ 1} b_N x^N / N)` as `R → ∞`. -/
theorem exAB_tendsto_prod (c : ℕ → ℝ) (x : ℝ) (hc : ∀ n : ℕ, 0 ≤ c n) (hx : 0 ≤ x)
    (hlt : ∀ n : ℕ, 1 ≤ n → c n * x ^ n < 1)
    (hS : Summable fun N : ℕ ↦ exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) :
    Tendsto (fun R : ℕ ↦ ∏ n ∈ Finset.range R, (1 - c (n + 1) * x ^ (n + 1))) atTop
      (𝓝 (Real.exp (-∑' N : ℕ, exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ)))) := by
  have h := (exAB_hasSum_neg_log c x hc hx hlt hS).tendsto_sum_nat
  have h2 := (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h
  refine h2.congr fun R ↦ ?_
  simp only [Function.comp, Finset.sum_neg_distrib, neg_neg]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  exact Real.exp_log (by linarith [hlt (n + 1) (Nat.succ_pos n)])

/-- **Truncation of the product (tex 3977).** Under the hypotheses of `exAB_hasSum_neg_log`,
for every `R` the sum of the logarithms of the first `R` factors exceeds its limit
`-∑_{N ≥ 1} b_N x^N / N` by an amount between `0` and the tail `∑_{N > R} b_N x^N / N`. -/
theorem exAB_prod_truncation (c : ℕ → ℝ) (x : ℝ) (hc : ∀ n : ℕ, 0 ≤ c n) (hx : 0 ≤ x)
    (hlt : ∀ n : ℕ, 1 ≤ n → c n * x ^ n < 1)
    (hS : Summable fun N : ℕ ↦ exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ))
    (R : ℕ) :
    0 ≤ ∑ n ∈ Finset.range R, Real.log (1 - c (n + 1) * x ^ (n + 1)) +
        ∑' N : ℕ, exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ∧
      ∑ n ∈ Finset.range R, Real.log (1 - c (n + 1) * x ^ (n + 1)) +
        ∑' N : ℕ, exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ≤
        ∑' N : ℕ, exAB_divSum c (N + R + 1) * x ^ (N + R + 1) / ((N + R + 1 : ℕ) : ℝ) := by
  have hL := exAB_hasSum_neg_log c x hc hx hlt hS
  have hLnn : ∀ n : ℕ, 0 ≤ -Real.log (1 - c (n + 1) * x ^ (n + 1)) := fun n ↦
    exAB_neg_log_nonneg _ (mul_nonneg (hc _) (pow_nonneg hx _)) (hlt (n + 1) (Nat.succ_pos n))
  have hsumneg : ∑ n ∈ Finset.range R, Real.log (1 - c (n + 1) * x ^ (n + 1)) =
      -∑ n ∈ Finset.range R, -Real.log (1 - c (n + 1) * x ^ (n + 1)) := by
    rw [Finset.sum_neg_distrib, neg_neg]
  refine ⟨?_, ?_⟩
  · have h := sum_le_hasSum (Finset.range R) (fun n _ ↦ hLnn n) hL
    rw [hsumneg]
    linarith
  -- the truncated sequence `c'`, which vanishes up to `R`
  obtain ⟨c', hdef⟩ : ∃ c' : ℕ → ℝ, ∀ n, c' n = if R < n then c n else 0 := ⟨_, fun _ ↦ rfl⟩
  have hc' : ∀ n : ℕ, 0 ≤ c' n := fun n ↦ by
    rw [hdef]
    split_ifs
    · exact hc n
    · exact le_rfl
  have hc'le : ∀ n : ℕ, c' n ≤ c n := fun n ↦ by
    rw [hdef]
    split_ifs
    · exact le_rfl
    · exact hc n
  have hlt' : ∀ n : ℕ, 1 ≤ n → c' n * x ^ n < 1 := fun n hn ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hc'le n) (pow_nonneg hx n)) (hlt n hn)
  have hdiv_le : ∀ N : ℕ, exAB_divSum c' N ≤ exAB_divSum c N := fun N ↦
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hc' n) (hc'le n) _) (Nat.cast_nonneg n)
  have hdiv_zero : ∀ N : ℕ, N ≤ R → exAB_divSum c' N = 0 := by
    intro N hN
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hdvd := Nat.mem_divisors.1 hn
    have hnN : n ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hdvd.2) hdvd.1
    have hc0 : c' n = 0 := by
      have hRn : ¬R < n := by omega
      rw [hdef]
      simp only [hRn, ↓reduceIte]
    have hq : N / n ≠ 0 := by
      have hnpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hdvd.2 (by
        rw [h] at hdvd
        exact Nat.eq_zero_of_zero_dvd hdvd.1)
      exact (Nat.div_pos hnN hnpos).ne'
    rw [hc0, zero_pow hq, mul_zero]
  have hterm_nn : ∀ (e : ℕ → ℝ), (∀ n, 0 ≤ e n) → ∀ N : ℕ,
      0 ≤ exAB_divSum e (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := fun e he N ↦
    div_nonneg (mul_nonneg (exAB_divSum_nonneg e he _) (pow_nonneg hx _)) (Nat.cast_nonneg _)
  have hterm_le : ∀ N : ℕ, exAB_divSum c' (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ≤
      exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) := fun N ↦
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hdiv_le _) (pow_nonneg hx _)) (Nat.cast_nonneg _)
  have hS' : Summable fun N : ℕ ↦
      exAB_divSum c' (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) :=
    Summable.of_nonneg_of_le (hterm_nn c' hc') hterm_le hS
  have hL' := exAB_hasSum_neg_log c' x hc' hx hlt' hS'
  -- the left side: the logarithms for `c'` are those for `c` beyond `R`
  have hLc' : ∀ n : ℕ, -Real.log (1 - c' (n + 1) * x ^ (n + 1)) =
      -Real.log (1 - c (n + 1) * x ^ (n + 1)) -
        if n ∈ Finset.range R then -Real.log (1 - c (n + 1) * x ^ (n + 1)) else 0 := by
    intro n
    rw [hdef]
    by_cases hn : n < R
    · have h1 : ¬R < n + 1 := by omega
      have h2 : n ∈ Finset.range R := Finset.mem_range.2 hn
      simp only [h1, h2, ↓reduceIte]
      simp
    · have h1 : R < n + 1 := by omega
      have h2 : n ∉ Finset.range R := by simpa using hn
      simp only [h1, h2, ↓reduceIte]
      simp
  have hfinite : HasSum (fun n : ℕ ↦ if n ∈ Finset.range R then
      -Real.log (1 - c (n + 1) * x ^ (n + 1)) else 0)
      (∑ n ∈ Finset.range R, -Real.log (1 - c (n + 1) * x ^ (n + 1))) := by
    have h : HasSum (fun n : ℕ ↦ if n ∈ Finset.range R then
        -Real.log (1 - c (n + 1) * x ^ (n + 1)) else 0)
        (∑ n ∈ Finset.range R, if n ∈ Finset.range R then
          -Real.log (1 - c (n + 1) * x ^ (n + 1)) else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp only [hn, ↓reduceIte]
    have hcongr : ∑ n ∈ Finset.range R, (if n ∈ Finset.range R then
        -Real.log (1 - c (n + 1) * x ^ (n + 1)) else 0) =
        ∑ n ∈ Finset.range R, -Real.log (1 - c (n + 1) * x ^ (n + 1)) :=
      Finset.sum_congr rfl fun n hn ↦ by simp only [hn, ↓reduceIte]
    rwa [hcongr] at h
  have hdiff := hL.sub hfinite
  simp_rw [← hLc'] at hdiff
  have heq := hL'.unique hdiff
  -- the right side: the tail of the moment series
  have htail : ∑' N : ℕ, exAB_divSum c' (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ≤
      ∑' N : ℕ, exAB_divSum c (N + R + 1) * x ^ (N + R + 1) / ((N + R + 1 : ℕ) : ℝ) := by
    have hsplit := hS'.sum_add_tsum_nat_add R
    have hz : ∑ N ∈ Finset.range R,
        exAB_divSum c' (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun N hN ↦ ?_
      have := Finset.mem_range.1 hN
      rw [hdiv_zero (N + 1) (by omega), zero_mul, zero_div]
    rw [hz, zero_add] at hsplit
    rw [← hsplit]
    exact Summable.tsum_le_tsum (fun N ↦ hterm_le (N + R))
      ((summable_nat_add_iff (f := fun N : ℕ ↦
        exAB_divSum c' (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) R).2 hS')
      ((summable_nat_add_iff (f := fun N : ℕ ↦
        exAB_divSum c (N + 1) * x ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) R).2 hS)
  rw [hsumneg]
  linarith

end Ising3D
