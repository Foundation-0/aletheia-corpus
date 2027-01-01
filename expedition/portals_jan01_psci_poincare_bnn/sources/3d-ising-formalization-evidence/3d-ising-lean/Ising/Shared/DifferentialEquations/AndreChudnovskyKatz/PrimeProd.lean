import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FieldDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage E: Euler products over the primes outside a thin set

`ack_exists_prod_one_add_ge`: if `Σ_{p ∈ B} 1 / p < ∞`, then the partial products
`∏_{p < X, p ∉ B} (1 + p ^ (-s))` are, for `s` close to `1⁺` and `X` large, at least
`c / (s - 1)` for a constant `c > 0` (a pole of order one at `s = 1`). No number fields are
involved: only the Euler product and the residue of the Riemann zeta function.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- Pointwise bound behind `ack_exists_prod_one_add_ge`: for `n ≥ 2` and `s ≥ 1`, the Euler
factor `(1 - n ^ (-s))⁻¹` is at most the factor `1 + n ^ (-s)` (kept only for `n ∉ B`) times
`exp (𝟙_B(n) / n + 2 / n ^ 2)`. It rests on `(1 - x)⁻¹ ≤ (1 + x) (1 + 2 x ^ 2)` for
`0 ≤ x ≤ 1 / 2` and `1 + y ≤ exp y`. -/
theorem ack_primeProd_factor_le (B : Set ℕ) {s : ℝ} (hs : 1 ≤ s) {n : ℕ} (hn : 2 ≤ n) :
    (1 - (n : ℝ) ^ (-s))⁻¹ ≤ (Bᶜ).mulIndicator (fun q : ℕ ↦ 1 + (q : ℝ) ^ (-s)) n *
      Real.exp (B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) n + 2 / (n : ℝ) ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
  have hx1 : (n : ℝ) ^ (-s) ≤ 1 / n := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  set x := (n : ℝ) ^ (-s) with hx
  have hx2 : x ≤ 1 / 2 := hx1.trans (by gcongr)
  have hsq : 2 * x ^ 2 ≤ 2 / (n : ℝ) ^ 2 := by
    have : x ^ 2 ≤ (1 / n) ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
    rw [div_pow, one_pow] at this
    rw [← mul_one_div]
    linarith
  have hkey : (1 - x)⁻¹ ≤ (1 + x) * (1 + 2 * x ^ 2) := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    have h2 : 0 ≤ 1 - 2 * x ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) h2]
  have hexp2 : 1 + 2 * x ^ 2 ≤ Real.exp (2 / (n : ℝ) ^ 2) := by
    have := Real.add_one_le_exp (2 * x ^ 2)
    have := Real.exp_le_exp.mpr hsq
    linarith
  by_cases hB : n ∈ B
  · rw [Set.mulIndicator_of_notMem (Set.notMem_compl_iff.mpr hB), Set.indicator_of_mem hB,
      one_mul, Real.exp_add]
    have hexp1 : 1 + x ≤ Real.exp (1 / n) := by
      have := Real.add_one_le_exp x
      have := Real.exp_le_exp.mpr hx1
      linarith
    exact hkey.trans (mul_le_mul hexp1 hexp2 (by positivity) (Real.exp_pos _).le)
  · rw [Set.mulIndicator_of_mem (Set.mem_compl hB), Set.indicator_of_notMem hB, zero_add]
    exact hkey.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity))

/-- Partial Euler products of `ζ` at real `s ≥ 1` against the partial products of
`1 + p ^ (-s)` over the primes outside `B`, with the correction factor
`exp (Σ_{p < X} (𝟙_B(p) / p + 2 / p ^ 2))`. -/
theorem ack_primeProd_euler_le (B : Set ℕ) {s : ℝ} (hs : 1 ≤ s) (X : ℕ) :
    ∏ p ∈ Nat.primesBelow X, (1 - (p : ℝ) ^ (-s))⁻¹ ≤
      (∏ p ∈ Nat.primesBelow X, (Bᶜ).mulIndicator (fun q : ℕ ↦ 1 + (q : ℝ) ^ (-s)) p) *
        Real.exp (∑ p ∈ Nat.primesBelow X,
          (B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) p + 2 / (p : ℝ) ^ 2)) := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)))
  · exact ack_primeProd_factor_le B hs (Nat.prime_of_mem_primesBelow hp).two_le

/-- **L-E1, prime-product half.** Let `B` be a set of natural numbers with
`Σ_{p ∈ B prime} 1 / p < ∞`. There are `c > 0` and `ε > 0` such that for every real `s` with
`1 < s < 1 + ε` some partial product over the primes `p < X` outside `B` satisfies
`c / (s - 1) ≤ ∏_{p < X, p ∉ B} (1 + p ^ (-s))`.

Proof (referee report, section 5, log-free form). Let `c_B = exp (Σ_{p ∈ B} 1 / p)`. For `s > 1`
and every `X`:
`∏_{p < X, p ∈ B} (1 + p ^ (-s)) ≤ ∏ (1 + 1 / p) ≤ c_B` (`Real.add_one_le_exp`), and
`∏_{p < X} (1 + p ^ (-s)) = ∏ (1 - p ^ (-2 s)) · ∏ (1 - p ^ (-s))⁻¹ ≥ (1 / 2) ∏_{p < X}
(1 - p ^ (-s))⁻¹`, because `∏_{p < X} (1 - p ^ (-2 s)) ≥ ∏_{2 ≤ n < X} (1 - 1 / n ^ 2) ≥ 1 / 2`
(telescoping). As `X → ∞` the last product tends to `ζ(s)` (`riemannZeta_eulerProduct`), and
`(s - 1) ζ(s) → 1` as `s → 1⁺` (`riemannZeta_residue_one`), so `ζ(s) ≥ 1 / (2 (s - 1))` for
`1 < s < 1 + ε`. Hence the partial products over `p ∉ B` have limit inferior at least
`1 / (4 c_B (s - 1))`, and `c = 1 / (8 c_B)` works. -/
theorem ack_exists_prod_one_add_ge (B : Set ℕ)
    (hB : Summable (fun p : Nat.Primes ↦ B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ))) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 1 < s → s < 1 + ε → ∃ X : ℕ,
      c / (s - 1) ≤
        ∏ p ∈ Nat.primesBelow X, (Bᶜ).mulIndicator (fun q : ℕ ↦ 1 + (q : ℝ) ^ (-s)) p := by
  set T := ∑' p : Nat.Primes, B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ)
  set S := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have hS2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  -- the correction exponent is bounded uniformly in `X`
  have hsum : ∀ X : ℕ, ∑ p ∈ Nat.primesBelow X,
      (B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) p + 2 / (p : ℝ) ^ 2) ≤ T + 2 * S := by
    intro X
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p ∈ Nat.primesBelow X, B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) p ≤ T := by
      have h := hB.sum_le_tsum (ι := Nat.Primes) ((Nat.primesBelow X).subtype Nat.Prime)
        (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      have e : ∑ p ∈ (Nat.primesBelow X).subtype Nat.Prime,
          B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ) =
          ∑ p ∈ Nat.primesBelow X, B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) p := by
        rw [Finset.sum_subtype_eq_sum_filter,
          Finset.filter_true_of_mem (fun p hp ↦ Nat.prime_of_mem_primesBelow hp)]
      exact e.symm.le.trans h
    have h2 := hS2.sum_le_tsum (Nat.primesBelow X) (fun _ _ ↦ by positivity)
    have h3 : ∑ p ∈ Nat.primesBelow X, 2 / (p : ℝ) ^ 2 =
        2 * ∑ p ∈ Nat.primesBelow X, 1 / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ (mul_one_div 2 _).symm
    rw [h3]
    linarith
  -- the residue of `ζ` at `1`, along real `s → 1⁺`
  have hres : Tendsto (fun s : ℝ ↦ (s - 1) * (riemannZeta (s : ℂ)).re) (𝓝[>] 1) (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with a ha
        rw [Set.mem_compl_singleton_iff, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]
        exact ne_of_gt ha
    have h1 := (Complex.continuous_re.tendsto _).comp (riemannZeta_residue_one.comp h0)
    rw [Complex.one_re] at h1
    refine h1.congr fun s ↦ ?_
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 / 2 < (s - 1) * (riemannZeta (s : ℂ)).re :=
    hres.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨u, hu1, hu⟩ := (nhdsGT_basis (1 : ℝ)).eventually_iff.mp hev
  refine ⟨Real.exp (-(T + 2 * S)) / 4, by positivity, u - 1, by linarith, fun s hs1 hs2 ↦ ?_⟩
  have hsu : 1 / 2 < (s - 1) * (riemannZeta (s : ℂ)).re := hu ⟨hs1, by linarith⟩
  have hs0 : 0 < s - 1 := by linarith
  -- the Euler product, in real form
  have hE : Tendsto (fun X : ℕ ↦ ∏ p ∈ Nat.primesBelow X, (1 - (p : ℝ) ^ (-s))⁻¹) atTop
      (𝓝 (riemannZeta (s : ℂ)).re) := by
    have h0 := (Complex.continuous_re.tendsto _).comp
      (riemannZeta_eulerProduct (s := (s : ℂ)) (by simpa using hs1))
    refine h0.congr fun X ↦ ?_
    have hc : ∏ p ∈ Nat.primesBelow X, (1 - (p : ℂ) ^ (-(s : ℂ)))⁻¹ =
        ((∏ p ∈ Nat.primesBelow X, (1 - (p : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hc, Complex.ofReal_re]
  have hζ : 1 / (4 * (s - 1)) < (riemannZeta (s : ℂ)).re := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨X, hX⟩ := (hE.eventually (lt_mem_nhds hζ)).exists
  refine ⟨X, ?_⟩
  set P := ∏ p ∈ Nat.primesBelow X, (Bᶜ).mulIndicator (fun q : ℕ ↦ 1 + (q : ℝ) ^ (-s)) p
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun p _ ↦ zero_le_one.trans
    (Set.one_le_mulIndicator (fun q _ ↦ le_add_of_nonneg_right
      (Real.rpow_nonneg (Nat.cast_nonneg q) _)) p)
  have h3 : 1 / (4 * (s - 1)) < P * Real.exp (T + 2 * S) :=
    hX.trans_le ((ack_primeProd_euler_le B hs1.le X).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hsum X)) hP0))
  have h4 : Real.exp (-(T + 2 * S)) / 4 / (s - 1) = 1 / (4 * (s - 1)) / Real.exp (T + 2 * S) := by
    rw [Real.exp_neg]
    field_simp
  rw [h4, div_le_iff₀ (Real.exp_pos _)]
  exact h3.le

end Ising3D
