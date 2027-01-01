import Ising.PaperII.Arithmetic.LowOrders.Moment
import Ising.PaperII.Supplements.Connections.HighTemperature
import Ising.PaperII.Pressure.Analyticity.Row
import Ising.Shared.Pressure.Convergence.IsoPressureSeries
import Ising.Shared.Pressure.Convergence.IsoCoeffBound
import Ising.Shared.Lattice.Series.LowOrder

set_option autoImplicit false

/-!
# Paper II, stage P2V: the first terms of the high-temperature expansions

Source: `appendices/C-series-expansions.tex`, l.43-49 (C.10, C.11) of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

* `p2V_tsum_tail`: the sum of a sequence with geometric bounds, after its first two terms;
* `p2V_ht_germ_two`, `p2V_ht_germ_four`: with `ξ = τ/(1+τ)²`, `y = 1 - 4ξ = (1-τ)²/(1+τ)²`,
  `Σ_n ξⁿ B_n(y) = 3τ + 15τ² + O(τ³)` and `Σ_n (3n+1) ξⁿ B_n(y) = 12τ + 159τ² + O(τ³)`, from `B_1`
  and `B_2` alone;
* `p2V_ht_chi_complex`, `p2V_ht_chi` (C.10): `χ_2 = 1 + 6 tanh K + 30 tanh² K + O(tanh³ K)` and
  `χ_4 = -2 - 48 tanh K - 636 tanh² K + O(tanh³ K)`, for complex `K → 0` and for real `K ↓ 0`;
* `p2V_power_tail`: the remainder of a power series after `N` terms is `O(t^N)`;
* `p2V_ht_pressure` (C.11, (eq:ht-pressure)):
  `ψ_{3D}(y, 0) = log 2 + 3 log cosh K + 3 tanh⁴ K + O(tanh⁶ K)`.
-/

open Filter Topology Asymptotics

open Polynomial (aeval)

namespace Ising3D

/-! ### Tails of series -/

/-- If `|a_n| ≤ Q^{n+1}` with `Q ≤ 1/2`, the sum of `a` differs from `a_0 + a_1` by at most
`2Q³`. -/
theorem p2V_tsum_tail {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (a : ℕ → E) (Q : ℝ)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 2) (ha : ∀ n, ‖a n‖ ≤ Q ^ (n + 1)) :
    ‖∑' n, a n - (a 0 + a 1)‖ ≤ 2 * Q ^ 3 := by
  have hgeo : HasSum (fun n : ℕ ↦ Q ^ 3 * Q ^ n) (Q ^ 3 * (1 - Q)⁻¹) :=
    (hasSum_geometric_of_lt_one hQ0 (by linarith)).mul_left _
  have hb : ∀ n, ‖a (n + 2)‖ ≤ Q ^ 3 * Q ^ n := fun n ↦
    (ha (n + 2)).trans (le_of_eq (by ring))
  have hs : Summable a := (summable_nat_add_iff 2).1 (Summable.of_norm_bounded hgeo.summable hb)
  have h1 : ∑' n, a n - (a 0 + a 1) = ∑' n, a (n + 2) := by
    rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      add_sub_cancel_left]
  rw [h1]
  refine (tsum_of_norm_bounded hgeo hb).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- A function `τ³ g(τ)` with `g` continuous at `0` is `O(τ³)`. -/
theorem p2V_isBigO_cube (g : ℂ → ℂ) (hg : ContinuousAt g 0) :
    (fun τ : ℂ ↦ τ ^ 3 * g τ) =O[𝓝 0] fun τ : ℂ ↦ τ ^ 3 := by
  have h := (isBigO_refl (fun τ : ℂ ↦ τ ^ 3) (𝓝 0)).mul (hg.isBigO_one ℂ)
  simpa using h

/-! ### The susceptibilities (C.10) -/

/-- Every `τ ∈ ℂ` near `0` satisfies `|τ| ≤ 1/7264`. -/
theorem p2V_ht_small : ∀ᶠ τ : ℂ in 𝓝 0, ‖τ‖ ≤ 1 / 7264 := by
  have h : Metric.closedBall (0 : ℂ) (1 / 7264) ∈ 𝓝 0 :=
    Metric.closedBall_mem_nhds _ (by norm_num)
  filter_upwards [h] with t ht
  rwa [mem_closedBall_zero_iff] at ht

/-- For `|τ| ≤ 1/7264`, `ξ = τ/(1+τ)²` and `y = 1 - 4ξ`: `1 + τ ≠ 0` and
`|ξⁿ B_n(y)| ≤ (227 · 4|τ|)ⁿ` (the height bound on the disk `|y| ≤ 3/2`). -/
theorem p2V_ht_term_bound (τ : ℂ) (hτ : ‖τ‖ ≤ 1 / 7264) : 1 + τ ≠ 0 ∧
    ∀ n : ℕ, ‖(τ / (1 + τ) ^ 2) ^ (n + 1) *
      aeval (1 - 4 * (τ / (1 + τ) ^ 2)) (exAE_B (n + 1))‖ ≤ (227 * (4 * ‖τ‖)) ^ (n + 1) := by
  have h1 : 1 / 2 ≤ ‖1 + τ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-τ)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have h2 : 1 + τ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at h1
    linarith
  have h3 : ‖τ / (1 + τ) ^ 2‖ ≤ 4 * ‖τ‖ := by
    rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have h4 : 1 / 4 ≤ ‖1 + τ‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg τ]
  refine ⟨h2, fun n ↦ ?_⟩
  have h5 : ‖1 - 4 * (τ / (1 + τ) ^ 2)‖ ≤ 3 / 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]
    linarith
  have h6 := p2K_B_norm_disk (n + 1) _ h5
  rw [norm_mul, norm_pow, mul_comm, mul_pow]
  exact mul_le_mul h6 (pow_le_pow_left₀ (norm_nonneg _) h3 _) (by positivity) (by positivity)

/-- A series `Σ_n a_n(τ)` with `|a_n(τ)| ≤ (908 · 4|τ|)^{n+1}` near `τ = 0` whose first two terms
are `p(τ) + τ³ g(τ)`, `g` continuous at `0`, is `p(τ) + O(τ³)`. -/
theorem p2V_germ_of_bound (a : ℂ → ℕ → ℂ) (g p : ℂ → ℂ) (hg : ContinuousAt g 0)
    (ha : ∀ τ : ℂ, ‖τ‖ ≤ 1 / 7264 → ∀ n, ‖a τ n‖ ≤ (908 * (4 * ‖τ‖)) ^ (n + 1))
    (hp : ∀ τ : ℂ, 1 + τ ≠ 0 → a τ 0 + a τ 1 = p τ + τ ^ 3 * g τ) :
    (fun τ ↦ ∑' n, a τ n - p τ) =O[𝓝 0] fun τ : ℂ ↦ τ ^ 3 := by
  have hO1 : (fun τ ↦ ∑' n, a τ n - (a τ 0 + a τ 1)) =O[𝓝 0] fun τ : ℂ ↦ τ ^ 3 := by
    refine IsBigO.of_bound (2 * (908 * 4) ^ 3) ?_
    filter_upwards [p2V_ht_small] with τ hτ
    refine (p2V_tsum_tail (a τ) (908 * (4 * ‖τ‖)) (by positivity) (by linarith)
      (ha τ hτ)).trans (le_of_eq ?_)
    rw [norm_pow]
    ring
  refine (hO1.add (p2V_isBigO_cube g hg)).congr' ?_ EventuallyEq.rfl
  filter_upwards [p2V_ht_small] with τ hτ
  rw [hp τ (p2V_ht_term_bound τ hτ).1]
  ring

/-- The first two terms in the variable `ξ`: `ξ B_1(1 - 4ξ) = 3ξ - 12ξ² + 16ξ³` and
`ξ² B_2(1 - 4ξ) = 33ξ² + O(ξ³)`; note `B_1(1) = 3` and `B_2(1) = 33`. -/
theorem p2V_ht_first_terms (ξ : ℂ) :
    ξ * aeval (1 - 4 * ξ) (exAE_B 1) = 3 * ξ - 12 * ξ ^ 2 + 16 * ξ ^ 3 ∧
      ξ ^ 2 * aeval (1 - 4 * ξ) (exAE_B 2) =
        33 * ξ ^ 2 + ξ ^ 3 * (-304 + 1200 * ξ - 2304 * ξ ^ 2 + 1792 * ξ ^ 3) := by
  obtain ⟨b1, b2, -⟩ := p2V_B_values
  constructor
  · rw [b1]
    simp only [map_add, map_one, map_pow, Polynomial.aeval_X]
    ring
  · rw [b2]
    simp only [map_add, map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
    ring

/-- `ξ = τ/(1+τ)²` through third order: `ξ = τ - 2τ² + O(τ³)`, `ξ² = τ² + O(τ³)`, with the
remainders in closed form. -/
theorem p2V_ht_xi (τ : ℂ) (hτ : 1 + τ ≠ 0) :
    τ / (1 + τ) ^ 2 = τ - 2 * τ ^ 2 + τ ^ 3 * ((3 + 2 * τ) * ((1 + τ) ^ 2)⁻¹) ∧
      (τ / (1 + τ) ^ 2) ^ 2 =
        τ ^ 2 - τ ^ 3 * ((4 + 6 * τ + 4 * τ ^ 2 + τ ^ 3) * ((1 + τ) ^ 4)⁻¹) ∧
      (τ / (1 + τ) ^ 2) ^ 3 = τ ^ 3 * ((1 + τ) ^ 6)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · rw [div_pow, ← pow_mul, div_eq_mul_inv]

/-- For constants `a, b, c` and a polynomial expression, the remainder
`a (3+2τ)/(1+τ)² - b (4+6τ+4τ²+τ³)/(1+τ)⁴ + (c + d(…))/(1+τ)⁶` is continuous at `τ = 0`. -/
theorem p2V_ht_remainder_cont (a b c d : ℂ) : ContinuousAt (fun τ : ℂ ↦
    a * ((3 + 2 * τ) * ((1 + τ) ^ 2)⁻¹) -
      b * ((4 + 6 * τ + 4 * τ ^ 2 + τ ^ 3) * ((1 + τ) ^ 4)⁻¹) +
      ((1 + τ) ^ 6)⁻¹ * (c + d * (-304 + 1200 * (τ / (1 + τ) ^ 2) -
        2304 * (τ / (1 + τ) ^ 2) ^ 2 + 1792 * (τ / (1 + τ) ^ 2) ^ 3))) 0 := by
  have hid : ContinuousAt (fun τ : ℂ ↦ τ) 0 := continuousAt_id
  have h10 : (1 + (0 : ℂ)) ≠ 0 := by norm_num
  have hinv : ∀ j : ℕ, ContinuousAt (fun τ : ℂ ↦ ((1 + τ) ^ j)⁻¹) 0 := fun j ↦
    ContinuousAt.inv₀ ((continuousAt_const.add hid).pow j) (pow_ne_zero j h10)
  have hcξ : ContinuousAt (fun τ : ℂ ↦ τ / (1 + τ) ^ 2) 0 := by
    simp only [div_eq_mul_inv]
    exact hid.mul (hinv 2)
  have key : ∀ u v w x : ℂ → ℂ, ContinuousAt u 0 → ContinuousAt v 0 → ContinuousAt w 0 →
      ContinuousAt x 0 → ContinuousAt (fun τ : ℂ ↦ a * ((3 + 2 * τ) * u τ) -
        b * ((4 + 6 * τ + 4 * τ ^ 2 + τ ^ 3) * v τ) +
        w τ * (c + d * (-304 + 1200 * x τ - 2304 * x τ ^ 2 + 1792 * x τ ^ 3))) 0 := by
    intro u v w x hu hv hw hx
    fun_prop
  exact key _ _ _ _ (hinv 2) (hinv 4) (hinv 6) hcξ

/-- **The computation of C.10** ("Inserting the first two polynomials from appendix A"), in the
variable `τ = tanh K`: with `ξ = τ/(1+τ)²` and `y = 1 - 4ξ`, as `τ → 0` in `ℂ`,
`Σ_{n ≥ 1} ξⁿ B_n(y) = 3τ + 15τ² + O(τ³)`. The terms `n ≥ 3` are `O(τ³)` by the height bound
`|B_n(y)| ≤ 227ⁿ`. -/
theorem p2V_ht_germ_two :
    (fun τ : ℂ ↦ ∑' n : ℕ, (τ / (1 + τ) ^ 2) ^ (n + 1) *
        aeval (1 - 4 * (τ / (1 + τ) ^ 2)) (exAE_B (n + 1)) - (3 * τ + 15 * τ ^ 2))
      =O[𝓝 0] fun τ : ℂ ↦ τ ^ 3 := by
  refine p2V_germ_of_bound (fun τ n ↦ (τ / (1 + τ) ^ 2) ^ (n + 1) *
    aeval (1 - 4 * (τ / (1 + τ) ^ 2)) (exAE_B (n + 1))) _ (fun τ ↦ 3 * τ + 15 * τ ^ 2)
    (p2V_ht_remainder_cont 3 21 16 1) ?_ ?_
  · intro τ hτ n
    refine ((p2V_ht_term_bound τ hτ).2 n).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    nlinarith [norm_nonneg τ]
  · intro τ hτ
    obtain ⟨z1, z2⟩ := p2V_ht_first_terms (τ / (1 + τ) ^ 2)
    obtain ⟨x1, x2, x3⟩ := p2V_ht_xi τ hτ
    simp only [zero_add, pow_one, Nat.reduceAdd]
    linear_combination z1 + z2 + 3 * x1 + 21 * x2 + (16 + (-304 + 1200 * (τ / (1 + τ) ^ 2) -
      2304 * (τ / (1 + τ) ^ 2) ^ 2 + 1792 * (τ / (1 + τ) ^ 2) ^ 3)) * x3

/-- **The computation of C.10**, second series: with `ξ = τ/(1+τ)²` and `y = 1 - 4ξ`, as `τ → 0` in
`ℂ`, `Σ_{n ≥ 1} (3n+1) ξⁿ B_n(y) = 12τ + 159τ² + O(τ³)`. -/
theorem p2V_ht_germ_four :
    (fun τ : ℂ ↦ ∑' n : ℕ, (3 * ((n : ℂ) + 1) + 1) * ((τ / (1 + τ) ^ 2) ^ (n + 1) *
        aeval (1 - 4 * (τ / (1 + τ) ^ 2)) (exAE_B (n + 1))) - (12 * τ + 159 * τ ^ 2))
      =O[𝓝 0] fun τ : ℂ ↦ τ ^ 3 := by
  refine p2V_germ_of_bound (fun τ n ↦ (3 * ((n : ℂ) + 1) + 1) * ((τ / (1 + τ) ^ 2) ^ (n + 1) *
    aeval (1 - 4 * (τ / (1 + τ) ^ 2)) (exAE_B (n + 1)))) _ (fun τ ↦ 12 * τ + 159 * τ ^ 2)
    (p2V_ht_remainder_cont 12 183 64 7) ?_ ?_
  · intro τ hτ n
    have h1 : ‖(3 * ((n : ℂ) + 1) + 1)‖ ≤ 4 ^ (n + 1) := by
      have h2 : (3 * ((n : ℂ) + 1) + 1) = ((3 * (n + 1) + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h2, Complex.norm_natCast]
      have h3 : 3 * (n + 1) + 1 ≤ 4 ^ (n + 1) := by
        induction n with
        | zero => norm_num
        | succ n ih =>
          have h4 := ih (by push_cast; ring)
          rw [pow_succ]
          omega
      exact_mod_cast h3
    rw [norm_mul]
    refine (mul_le_mul h1 ((p2V_ht_term_bound τ hτ).2 n) (norm_nonneg _) (by positivity)).trans
      (le_of_eq ?_)
    rw [← mul_pow]
    ring
  · intro τ hτ
    obtain ⟨z1, z2⟩ := p2V_ht_first_terms (τ / (1 + τ) ^ 2)
    obtain ⟨x1, x2, x3⟩ := p2V_ht_xi τ hτ
    simp only [zero_add, pow_one, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one]
    linear_combination 4 * z1 + 7 * z2 + 12 * x1 + 183 * x2 +
      (64 + 7 * (-304 + 1200 * (τ / (1 + τ) ^ 2) -
        2304 * (τ / (1 + τ) ^ 2) ^ 2 + 1792 * (τ / (1 + τ) ^ 2) ^ 3)) * x3

/-- For complex `K` near `0`, with `τ = tanh K`: `χ_2 = 1 + 2 Σ_n ξⁿ B_n(y)` and
`χ_4 = -2 - 4 Σ_n (3n+1) ξⁿ B_n(y)` at `ξ = τ/(1+τ)²`, `y = 1 - 4ξ = e^{-4K}`
((eq:ht-cumulants), (eq:chi4-moments), stage Z). -/
theorem p2V_ht_chi_tau : ∀ᶠ K : ℂ in 𝓝 0,
    iteratedDeriv 2 (p2M_PsiC K) 0 = 1 + 2 * ∑' n : ℕ,
        (Complex.tanh K / (1 + Complex.tanh K) ^ 2) ^ (n + 1) *
          aeval (1 - 4 * (Complex.tanh K / (1 + Complex.tanh K) ^ 2)) (exAE_B (n + 1)) ∧
      iteratedDeriv 4 (p2M_PsiC K) 0 = -2 - 4 * ∑' n : ℕ, (3 * ((n : ℂ) + 1) + 1) *
        ((Complex.tanh K / (1 + Complex.tanh K) ^ 2) ^ (n + 1) *
          aeval (1 - 4 * (Complex.tanh K / (1 + Complex.tanh K) ^ 2)) (exAE_B (n + 1))) := by
  have hc : ∀ᶠ K : ℂ in 𝓝 0, Complex.cosh K ≠ 0 :=
    Complex.continuous_cosh.continuousAt.eventually_ne (by simp)
  filter_upwards [p2Z_ht_cumulants_complex.1, hc] with K hK hcK
  obtain ⟨h1, h2⟩ := p2M_tanh_complex K hcK
  have hξ : (1 - Complex.exp (-4 * K)) / 4 = Complex.tanh K / (1 + Complex.tanh K) ^ 2 := by
    rw [← h2]
    field_simp
    ring
  have hy : Complex.exp (-4 * K) = 1 - 4 * (Complex.tanh K / (1 + Complex.tanh K) ^ 2) := by
    rw [← hξ]
    ring
  obtain ⟨-, ⟨e2, -⟩, e4, -⟩ := p2Z_ht_cumulants_complex.2 K _ _ rfl rfl hK.1 hK.2
  rw [e2, e4, hξ, ← hy]
  exact ⟨rfl, rfl⟩

/-- `tanh K → 0` as `K → 0` in `ℂ`. -/
theorem p2V_tanh_tendsto : Tendsto Complex.tanh (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt Complex.tanh 0 := by
    have h1 : Complex.tanh = fun x ↦ Complex.sinh x / Complex.cosh x := by
      funext x
      exact Complex.tanh_eq_sinh_div_cosh x
    rw [h1]
    exact Complex.continuous_sinh.continuousAt.div Complex.continuous_cosh.continuousAt (by simp)
  simpa using h.tendsto

/-- **C.10** (l.43-45), complex couplings: as `K → 0` in `ℂ`,
`χ_2 = 1 + 6 tanh K + 30 tanh² K + O(tanh³ K)` and
`χ_4 = -2 - 48 tanh K - 636 tanh² K + O(tanh³ K)`, where `χ_j` is the `j`-th derivative in `h` at
`h = 0` of the function (eq:field). -/
theorem p2V_ht_chi_complex :
    ((fun K : ℂ ↦ iteratedDeriv 2 (p2M_PsiC K) 0 -
        (1 + 6 * Complex.tanh K + 30 * Complex.tanh K ^ 2))
      =O[𝓝 0] fun K : ℂ ↦ Complex.tanh K ^ 3) ∧
    (fun K : ℂ ↦ iteratedDeriv 4 (p2M_PsiC K) 0 -
        (-2 - 48 * Complex.tanh K - 636 * Complex.tanh K ^ 2))
      =O[𝓝 0] fun K : ℂ ↦ Complex.tanh K ^ 3 := by
  constructor
  · refine ((p2V_ht_germ_two.comp_tendsto p2V_tanh_tendsto).const_mul_left 2).congr' ?_
      EventuallyEq.rfl
    filter_upwards [p2V_ht_chi_tau] with K hK
    rw [hK.1]
    simp only [Function.comp_apply]
    ring
  · refine ((p2V_ht_germ_four.comp_tendsto p2V_tanh_tendsto).const_mul_left (-4)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [p2V_ht_chi_tau] with K hK
    rw [hK.2]
    simp only [Function.comp_apply]
    ring

/-- For real `K ≥ 0` near `0` the susceptibilities `χ_2`, `χ_4` of the model are the derivatives of
the function (eq:field) of complex arguments. -/
theorem p2V_chi_real : ∀ᶠ K : ℝ in 𝓝[≥] 0,
    ((p2M_chi 2 K : ℝ) : ℂ) = iteratedDeriv 2 (p2M_PsiC (K : ℂ)) 0 ∧
      ((p2M_chi 4 K : ℝ) : ℂ) = iteratedDeriv 4 (p2M_PsiC (K : ℂ)) 0 := by
  have hof : Tendsto (fun K : ℝ ↦ (K : ℂ)) (𝓝[≥] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ici 0))
    simpa using h
  filter_upwards [self_mem_nhdsWithin, hof.eventually p2Z_ht_cumulants_complex.1] with K hK hc
  have hK0 : (0 : ℝ) ≤ K := hK
  have hy : Complex.exp (-4 * (K : ℂ)) = ((exAE_y K : ℝ) : ℂ) := by
    rw [exAE_y]
    push_cast
    rfl
  have hd : (1 - Complex.exp (-4 * (K : ℂ))) / 4 = ((exAE_d K : ℝ) : ℂ) := by
    rw [hy, exAE_d]
    push_cast
    rfl
  have hd0 : 0 ≤ exAE_d K := by
    have h1 : exAE_y K ≤ 1 := by
      rw [exAE_y, Real.exp_le_one_iff]
      linarith
    rw [exAE_d]
    linarith
  have hξ : 227 * exAE_d K < 1 := by
    have h1 := hc.2
    rwa [hd, Complex.norm_real, Real.norm_of_nonneg hd0] at h1
  have hB : ∀ n : ℕ, aeval ((exAE_y K : ℝ) : ℂ) (exAE_B n) =
      ((aeval (exAE_y K) (exAE_B n) : ℝ) : ℂ) := fun n ↦
    Polynomial.aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B n)
  obtain ⟨-, ⟨r2, -⟩, r4, -⟩ := p2Z_ht_cumulants K hK0 hξ
  obtain ⟨-, ⟨e2, -⟩, e4, -⟩ := p2Z_ht_cumulants_complex.2 K _ _ rfl rfl hc.1 hc.2
  rw [e2, e4, r2, r4, hd, hy]
  simp only [hB]
  push_cast
  exact ⟨rfl, rfl⟩

/-- **C.10** (l.43-45), the reduced susceptibilities `χ_j = ∂_h^j ψ_{3D}(y, h)|_{h=0}` of the
model: as `K ↓ 0`, `χ_2 = 1 + 6 tanh K + 30 tanh² K + O(tanh³ K)` and
`χ_4 = -2 - 48 tanh K - 636 tanh² K + O(tanh³ K)`. -/
theorem p2V_ht_chi :
    ((fun K : ℝ ↦ p2M_chi 2 K - (1 + 6 * Real.tanh K + 30 * Real.tanh K ^ 2))
      =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ 3) ∧
    (fun K : ℝ ↦ p2M_chi 4 K - (-2 - 48 * Real.tanh K - 636 * Real.tanh K ^ 2))
      =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ 3 := by
  have hof : Tendsto (fun K : ℝ ↦ (K : ℂ)) (𝓝[≥] 0) (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ici 0))
    simpa using h
  have key : ∀ (f : ℝ → ℝ) (F : ℂ → ℂ), F =O[𝓝 0] (fun K : ℂ ↦ Complex.tanh K ^ 3) →
      (∀ᶠ K : ℝ in 𝓝[≥] 0, F (K : ℂ) = ((f K : ℝ) : ℂ)) →
        f =O[𝓝[≥] 0] fun K : ℝ ↦ Real.tanh K ^ 3 := by
    intro f F hF he
    have h1 := (hF.comp_tendsto hof).norm_left.norm_right
    refine (h1.congr' ?_ ?_).of_norm_left.of_norm_right
    · filter_upwards [he] with K hK
      rw [Function.comp_apply, hK, Complex.norm_real]
    · filter_upwards with K
      rw [Function.comp_apply, ← Complex.ofReal_tanh, ← Complex.ofReal_pow, Complex.norm_real]
  constructor
  · refine key _ _ p2V_ht_chi_complex.1 ?_
    filter_upwards [p2V_chi_real] with K hK
    rw [← hK.1]
    push_cast
    ring
  · refine key _ _ p2V_ht_chi_complex.2 ?_
    filter_upwards [p2V_chi_real] with K hK
    rw [← hK.2]
    push_cast
    ring

/-! ### The zero-field pressure (C.11) -/

/-- The remainder of a power series after `N` terms is `O(t^N)`, if `|c_n| r^n` is bounded for
some `r > 0`. -/
theorem p2V_power_tail {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (c : ℕ → 𝕜)
    (r C : ℝ) (hr : 0 < r) (hc : ∀ n, ‖c n‖ * r ^ n ≤ C) (N : ℕ) :
    (fun t : 𝕜 ↦ ∑' n, c n * t ^ n - ∑ n ∈ Finset.range N, c n * t ^ n) =O[𝓝 0]
      fun t : 𝕜 ↦ t ^ N := by
  have hC : 0 ≤ C := by
    have h := hc 0
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  refine IsBigO.of_bound (C / r ^ N * 2) ?_
  have hev : ∀ᶠ t : 𝕜 in 𝓝 0, ‖t‖ < r / 2 := by
    have h : Metric.ball (0 : 𝕜) (r / 2) ∈ 𝓝 0 := Metric.ball_mem_nhds _ (by linarith)
    filter_upwards [h] with t ht
    rwa [mem_ball_zero_iff] at ht
  filter_upwards [hev] with t ht
  set q : ℝ := ‖t‖ / r with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ hr]
    linarith
  have hterm : ∀ n, ‖c n * t ^ n‖ ≤ C * q ^ n := by
    intro n
    have h1 : ‖c n * t ^ n‖ = ‖c n‖ * r ^ n * q ^ n := by
      rw [norm_mul, norm_pow, hq, div_pow]
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
  have hgeo : HasSum (fun n : ℕ ↦ C * q ^ N * q ^ n) (C * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hb : ∀ n, ‖c (n + N) * t ^ (n + N)‖ ≤ C * q ^ N * q ^ n := fun n ↦
    (hterm (n + N)).trans (le_of_eq (by ring))
  have hs : Summable fun n ↦ c n * t ^ n :=
    (summable_nat_add_iff N).1 (Summable.of_norm_bounded hgeo.summable hb)
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine (tsum_of_norm_bounded hgeo hb).trans ?_
  have h2 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc C * q ^ N * (1 - q)⁻¹ ≤ C * q ^ N * 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C / r ^ N * 2 * ‖t ^ N‖ := by
        rw [hq, div_pow, norm_pow]
        ring

/-- **C.11, (eq:ht-pressure)** (l.46-49): "The zero-field pressure through fourth order is
`ψ_{3D}(y, 0) = log 2 + 3 log cosh K + 3 tanh⁴ K + O(tanh⁶ K)`", `y = e^{-4K}`, as `K → 0` through
real `K` of either sign. It uses the coefficients `0, 0, 3` of `1, t, t²` in the library's series
`isotropicSeries` in `t = tanh² K`. -/
theorem p2V_ht_pressure :
    (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0 -
        (Real.log 2 + 3 * Real.log (Real.cosh K) + 3 * Real.tanh K ^ 4))
      =O[𝓝 0] fun K : ℝ ↦ Real.tanh K ^ 6 := by
  have hbound : ∀ n : ℕ, ‖((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)‖ * (1 / 800) ^ n ≤
      192 := by
    intro n
    have h1 := abs_coeff_isotropicSeries_le n
    have h2 : (2 * (n : ℝ) + 1) ≤ 2 * 2 ^ n := by
      have h := Nat.lt_two_pow_self (n := n)
      have h3 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast h
      linarith
    have h3 : (2 * (n : ℝ) + 1) ^ 3 ≤ (2 * 2 ^ n) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
    rw [Real.norm_eq_abs]
    calc |((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)| * (1 / 800) ^ n
        ≤ 24 * (2 * 2 ^ n) ^ 3 * 100 ^ n * (1 / 800) ^ n := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
          gcongr
      _ = 192 * (8 * 100 * (1 / 800)) ^ n := by
          rw [mul_pow (8 * 100 : ℝ), mul_pow (8 : ℝ), mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
          ring
      _ = 192 := by norm_num
  have h := p2V_power_tail (fun n ↦ ((PowerSeries.coeff n isotropicSeries : ℚ) : ℝ)) (1 / 800) 192
    (by norm_num) hbound 3
  have ht : Tendsto (fun K : ℝ ↦ Real.tanh K ^ 2) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun K : ℝ ↦ Real.tanh K ^ 2 := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact (Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').pow 2
    simpa using h1.tendsto 0
  refine (h.comp_tendsto ht).congr' ?_ ?_
  · have hev : ∀ᶠ K : ℝ in 𝓝 0, Real.tanh K ^ 2 < 1 / 100 :=
      ht.eventually_lt_const (by norm_num)
    filter_upwards [hev] with K hK
    have h1 : p2F_psi3D (exAE_y K) 0 = isoPressure K := p2F_psi3D_eq K 0
    rw [h1, isoPressure_eq_series K hK]
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries,
      coeff_one_isotropicSeries, coeff_two_isotropicSeries]
    push_cast
    ring
  · filter_upwards with K
    simp only [Function.comp_apply]
    ring

end Ising3D
