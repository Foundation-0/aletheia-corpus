import Ising.Shared.Foundations.Prelude

/-!
# Hermite's theorem: `e` is transcendental

Helpers for the combined manuscript (Corollary `aniso:slice`, the point `q₀ = tanh²(1/10)`).

The pinned Mathlib contains only the analytic part of the Lindemann–Weierstrass theorem
(`LindemannWeierstrass.exp_polynomial_approx`): for `f ∈ ℤ[X]` with `f(0) ≠ 0` there is a
constant `c` such that for every prime `p > |f(0)|` there are `nₚ ∈ ℤ` with `p ∤ nₚ` and
`gₚ ∈ ℤ[X]` with `|nₚ e^r - p gₚ(r)| ≤ c^p / (p - 1)!` at every complex root `r` of `f`. (These
are Hermite's integrals `I(r) = ∫₀^r e^{r - x} X^{p-1} f(x)^p dx` after integration by parts.)

Hermite's argument on top of it: if `Σ_{k ≤ n} a_k e^k = 0` with `a_k ∈ ℤ`, `a_0 ≠ 0`, apply the
approximation to `f = ∏_{k=1}^n (X - k)`. The integer
`N = a_0 nₚ + p Σ_{k ≥ 1} a_k gₚ(k)` equals `-Σ_{k ≥ 1} a_k (nₚ e^k - p gₚ(k))`, so
`|N| ≤ (Σ |a_k|) c^p / (p - 1)! < 1` for large `p`, hence `N = 0`; but `p ∤ a_0 nₚ` for
`p > |a_0|`, so `p ∤ N`.

Consequences: `e^a` is transcendental for every nonzero rational `a`
(`combH_exp_rat_transcendental`), and `tanh²(1/10)` is transcendental, because
`(1 + tanh(1/10)) / (1 - tanh(1/10)) = e^{1/5}`.
-/

open Polynomial
open scoped Nat

namespace Ising3D

/-- A nonzero complex number algebraic over `ℤ` is a root of an integer polynomial with nonzero
constant coefficient (divide a defining polynomial by the largest power of `X`). -/
theorem combH_exists_poly_coeff_zero_ne {x : ℂ} (hx : IsAlgebraic ℤ x) (h0 : x ≠ 0) :
    ∃ q : ℤ[X], q.coeff 0 ≠ 0 ∧ aeval x q = 0 := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hpq, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  refine ⟨q, ?_, ?_⟩
  · rwa [map_zero, sub_zero, X_dvd_iff] at hq
  · rw [hpq, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_zero, sub_zero] at hpx
    exact (mul_eq_zero.mp hpx).resolve_left (pow_ne_zero _ h0)

/-- Hermite's auxiliary polynomial `f = ∏_{k=1}^n (X - k) ∈ ℤ[X]`. -/
noncomputable def combH_rootPoly (n : ℕ) : ℤ[X] :=
  ∏ k ∈ Finset.range n, (X - C ((k : ℤ) + 1))

/-- `f(0) = ∏_{k=1}^n (-k)` is nonzero. -/
theorem combH_rootPoly_eval_zero (n : ℕ) : (combH_rootPoly n).eval 0 ≠ 0 := by
  rw [combH_rootPoly, eval_prod, Finset.prod_ne_zero_iff]
  intro k _
  simp only [eval_sub, eval_X, eval_C]
  omega

/-- Each `k + 1` with `k < n` is a complex root of `f = ∏_{k=1}^n (X - k)`. -/
theorem combH_mem_aroots (n k : ℕ) (hk : k < n) :
    ((k : ℂ) + 1) ∈ (combH_rootPoly n).aroots ℂ := by
  have hmonic : (combH_rootPoly n).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  rw [mem_aroots']
  refine ⟨(hmonic.map _).ne_zero, ?_⟩
  rw [combH_rootPoly, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hk) ?_
  simp

/-- An integer polynomial evaluated at an integer, computed in `ℂ`, is the cast of its integer
value. -/
theorem combH_aeval_int (g : ℤ[X]) (m : ℤ) : aeval (m : ℂ) g = ((g.eval m : ℤ) : ℂ) := by
  rw [aeval_def, eval₂_at_intCast]
  simp

/-- **Hermite's theorem, integral form.** The number `e = exp 1 ∈ ℂ` is not algebraic over `ℤ`. -/
theorem combH_not_isAlgebraic_int_exp_one : ¬ IsAlgebraic ℤ (Complex.exp 1) := by
  intro halg
  obtain ⟨q, hq0, hqe⟩ := combH_exists_poly_coeff_zero_ne halg (Complex.exp_ne_zero 1)
  set n := q.natDegree with hn
  set f := combH_rootPoly n with hf
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f (combH_rootPoly_eval_zero n)
  set A : ℝ := ∑ k ∈ Finset.range n, |((q.coeff (k + 1) : ℤ) : ℝ)| with hA
  have hlim := FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop A c 1
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (zero_lt_one' ℝ)))
  obtain ⟨p, hpge, hp⟩ :=
    Nat.exists_infinite_primes (M + (f.eval 0).natAbs + (q.coeff 0).natAbs + 1)
  obtain ⟨np, hnp, gp, -, hbound⟩ := hc p (by omega) hp
  set N : ℤ := q.coeff 0 * np +
    p * ∑ k ∈ Finset.range n, q.coeff (k + 1) * gp.eval ((k : ℤ) + 1) with hN
  have hterm : ∀ k : ℕ, Complex.exp ((k : ℂ) + 1) = Complex.exp 1 ^ (k + 1) := fun k ↦ by
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have hag : ∀ k : ℕ, aeval ((k : ℂ) + 1) gp = ((gp.eval ((k : ℤ) + 1) : ℤ) : ℂ) := fun k ↦ by
    rw [← combH_aeval_int]
    push_cast
    rfl
  have hcast : (N : ℂ) = -∑ k ∈ Finset.range n, ((q.coeff (k + 1) : ℤ) : ℂ) *
      (np • Complex.exp ((k : ℂ) + 1) - p • aeval ((k : ℂ) + 1) gp) := by
    have h0 : (np : ℂ) * aeval (Complex.exp 1) q = 0 := by rw [hqe, mul_zero]
    rw [aeval_eq_sum_range, Finset.sum_range_succ', mul_add, Finset.mul_sum] at h0
    simp only [zsmul_eq_mul] at h0
    rw [← sub_eq_zero, ← h0, hN, sub_neg_eq_add]
    push_cast
    rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hterm, hag, zsmul_eq_mul, nsmul_eq_mul]
      ring
    · ring
  have hNle : ‖(N : ℂ)‖ < 1 := by
    rw [hcast, norm_neg]
    calc ‖∑ k ∈ Finset.range n, ((q.coeff (k + 1) : ℤ) : ℂ) *
          (np • Complex.exp ((k : ℂ) + 1) - p • aeval ((k : ℂ) + 1) gp)‖
        ≤ ∑ k ∈ Finset.range n, |((q.coeff (k + 1) : ℤ) : ℝ)| * (c ^ p / (p - 1)!) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
          rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_left
            (hbound (combH_mem_aroots n k (Finset.mem_range.mp hk))) (abs_nonneg _)
      _ = A * c ^ p / (p - 1)! := by rw [hA, mul_div_assoc, Finset.sum_mul]
      _ < 1 := hM p (by omega)
  have hN0 : N = 0 := by
    rw [Complex.norm_intCast] at hNle
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hNle)
  have hdvd : (p : ℤ) ∣ q.coeff 0 * np := by
    have hpN : (p : ℤ) ∣ N := hN0 ▸ dvd_zero _
    rw [hN] at hpN
    exact (dvd_add_left (dvd_mul_right _ _)).mp hpN
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h | h
  · have := Nat.le_of_dvd (Int.natAbs_pos.mpr hq0) (Int.natCast_dvd.mp h)
    omega
  · exact hnp h

/-- **Hermite's theorem.** The real number `e` is transcendental over `ℚ`. -/
theorem combH_exp_one_transcendental : Transcendental ℚ (Real.exp 1) := by
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  rw [← transcendental_algebraMap_iff hinj, Complex.coe_algebraMap, Complex.ofReal_exp,
    Complex.ofReal_one, Transcendental, ← IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ]
  exact combH_not_isAlgebraic_int_exp_one

/-- For every nonzero rational `a` the real number `e^a` is transcendental over `ℚ`: otherwise
`(e^a)^{den a} = e^{num a}`, hence `e^{|num a|}` and finally `e` would be algebraic. -/
theorem combH_exp_rat_transcendental (a : ℚ) (ha : a ≠ 0) :
    Transcendental ℚ (Real.exp a) := by
  intro h
  apply combH_exp_one_transcendental
  have h1 : IsAlgebraic ℚ (Real.exp (a.num : ℝ)) := by
    have hpow := h.pow a.den
    rwa [← Real.exp_natCast_mul, show (a.den : ℝ) * (a : ℝ) = (a.num : ℝ) by
      exact_mod_cast Rat.den_mul_eq_num a] at hpow
  have hnum : 0 < a.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ha)
  refine IsAlgebraic.of_pow hnum ?_
  rw [Real.exp_one_pow]
  rcases Int.natAbs_eq a.num with h2 | h2
  · rwa [h2, Int.cast_natCast] at h1
  · rw [h2, Int.cast_neg, Int.cast_natCast, Real.exp_neg] at h1
    exact IsAlgebraic.inv_iff.mp h1

/-- `e^{1/5} = (e^{1/10})²`. -/
theorem combH_exp_fifth_eq : Real.exp (1 / 5) = Real.exp (1 / 10) ^ 2 := by
  rw [← Real.exp_natCast_mul]
  norm_num

/-- The Cayley transform of `tanh(1/10)`: `(1 + tanh(1/10)) / (1 - tanh(1/10)) = e^{1/5}`. -/
theorem combH_tanh_identity :
    (1 + Real.tanh (1 / 10)) / (1 - Real.tanh (1 / 10)) = Real.exp (1 / 5) := by
  rw [Real.tanh_eq, Real.exp_neg, combH_exp_fifth_eq]
  have ha := Real.exp_pos (1 / 10)
  field_simp
  ring

/-- `tanh²(1/10) < 1/100`, from `0 ≤ tanh(1/10)` and `e^{1/5} < 11/9` (third Taylor bound). -/
theorem combH_tanh_sq_lt : Real.tanh (1 / 10) ^ 2 < 1 / 100 := by
  have hw : Real.exp (1 / 5) < 11 / 9 := by
    have := Real.exp_bound' (x := 1 / 5) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  rw [combH_exp_fifth_eq] at hw
  rw [Real.tanh_eq, Real.exp_neg]
  set a := Real.exp (1 / 10) with ha_def
  have ha : 1 < a := Real.one_lt_exp_iff.mpr (by norm_num)
  have hapos : 0 < a := by linarith
  have hinv : a * a⁻¹ = 1 := mul_inv_cancel₀ hapos.ne'
  have hinvle : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have hden : 0 < a + a⁻¹ := by positivity
  have ht0 : 0 ≤ (a - a⁻¹) / (a + a⁻¹) := div_nonneg (by linarith) hden.le
  have ht1 : (a - a⁻¹) / (a + a⁻¹) < 1 / 10 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  nlinarith

/-- `tanh²(1/10)`, viewed in `ℂ`, is transcendental over `ℚ`: otherwise `tanh(1/10)`, hence
`e^{1/5} = (1 + tanh(1/10)) / (1 - tanh(1/10))`, would be algebraic. -/
theorem combH_tanh_sq_transcendental :
    Transcendental ℚ ((Real.tanh (1 / 10) ^ 2 : ℝ) : ℂ) := by
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  intro h
  have h' : IsAlgebraic ℚ (Real.tanh (1 / 10) ^ 2) := (isAlgebraic_algebraMap_iff hinj).mp h
  have ht : IsAlgebraic ℚ (Real.tanh (1 / 10)) := IsAlgebraic.of_pow two_pos h'
  have hw : IsAlgebraic ℚ ((1 + Real.tanh (1 / 10)) / (1 - Real.tanh (1 / 10))) := by
    rw [div_eq_mul_inv]
    exact (isAlgebraic_one.add ht).mul (isAlgebraic_one.sub ht).inv
  rw [combH_tanh_identity] at hw
  exact combH_exp_rat_transcendental (1 / 5) (by norm_num) (by push_cast; exact hw)

end Ising3D
