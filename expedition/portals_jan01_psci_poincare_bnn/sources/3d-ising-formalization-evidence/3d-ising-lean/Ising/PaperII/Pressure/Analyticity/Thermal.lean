import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.Pressure.Analyticity.SecondDifference
import Ising.PaperII.Moments.Recovery.Main
import Ising.PaperII.ClosedForms.Moments.Definitions

/-!
# Paper II, stage P2M: the thermal polynomial `S_N` and the second difference of the pressure

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.6,
`appendices/B-integer-reconstruction.tex` l.708-775 (audit entries B.72-B.79).

* `p2M_lcm N = L_N = lcm(1, …, N)`; `p2M_S N = S_N(y) ∈ ℤ[y]`, the thermal polynomial;
  `p2M_FN N = 𝓕^{[N]}(ξ₀, y) ∈ ℚ[y]`, the truncation of `𝓕(ξ, y)` (`p2C_Fser`) at order `N` in `ξ`,
  evaluated at `ξ₀ = (1 - y)/4`;
* `p2M_FN_eq` (B.72): `𝓕^{[N]}(ξ₀, y) = Σ_{n ≤ N} (1 - y)^n B_n(y)/(n 4^n)`;
* `p2M_thermal_polynomial` (B.73, eq:thermal-polynomial); `p2M_thermal_coeff` (B.74);
* `p2M_PN_eq` (B.75): `P_N(x) = log 2 + (3/4) x - S_N(e^{-x})/(L_N 4^N)` for the truncated pressure
  `p2F_PN N` of `P2FAppend.lean`;
* `p2M_thermal_at_one` (B.76): `S_N'(1) = -3 L_N 4^{N-1}`, `P_N(0) = log 2`, `P_N'(0) = 0`;
* `p2M_exp_second_difference`, `p2M_thermal_difference` (B.77, eq:thermal-difference):
  `D_{N,δ}(x) = -(4/(L_N 4^N δ²)) Σ_{j=1}^{3N} s_j e^{-jx} sinh²(jδ/2)`;
* `p2M_thermal_limit` (B.78): `D_{N,δ}(x) → P_N''(x)` as `δ → 0` at fixed `N`;
* `p2M_thermal_error` (B.79): the error bound `2/(δ²√N)` (`p2F_second_difference_bound`) for the
  right side of (eq:thermal-difference).
-/

open Polynomial Filter Topology

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- `L_N = lcm(1, …, N)` (appendix B.6, l.719); `L_0 = 1`. -/
def p2M_lcm (N : ℕ) : ℕ := (Finset.Icc 1 N).lcm id

/-- The thermal polynomial `S_N(y) = Σ_{n=1}^N (L_N/n) 4^{N-n} (1 - y)^n B_n(y) ∈ ℤ[y]` of
(eq:thermal-polynomial). The quotient `L_N/n` is exact (`p2M_dvd_lcm`). -/
def p2M_S (N : ℕ) : ℤ[X] :=
  ∑ n ∈ Finset.Icc 1 N, C ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℤ) * (1 - X) ^ n * exAE_B n

/-- `𝓕^{[N]}(ξ₀, y)`: the series `𝓕(ξ, y) = Σ_{n ≥ 1} B_n(y) ξ^n/n` truncated at order `N` in `ξ`
and then evaluated at `ξ = ξ₀ = (1 - y)/4`, a polynomial in `y` (appendix B.6, l.709-715). -/
def p2M_FN (N : ℕ) : ℚ[X] :=
  (PowerSeries.trunc (N + 1) p2C_Fser).eval (C (1 / 4) * (1 - X))

end

/-! ### The polynomial `S_N` -/

/-- `n` divides `L_N` for `1 ≤ n ≤ N`. -/
theorem p2M_dvd_lcm (N n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ N) : n ∣ p2M_lcm N :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h1, h2⟩)

/-- `L_N ≥ 1`. -/
theorem p2M_lcm_pos (N : ℕ) : 0 < p2M_lcm N := by
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  obtain ⟨n, hn, h0⟩ := Finset.lcm_eq_zero_iff.1 h
  have h1 := (Finset.mem_Icc.1 hn).1
  simp only [id_eq] at h0
  omega

/-- "Every denominator `n 4^n` divides `4^N` times the least common multiple of the integers from
`1` to `N`" (appendix B.6, l.716-717). -/
theorem p2M_denominator_dvd (N n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ N) :
    n * 4 ^ n ∣ p2M_lcm N * 4 ^ N :=
  Nat.mul_dvd_mul (p2M_dvd_lcm N n h1 h2) (pow_dvd_pow 4 h2)

/-- The integer weight `(L_N/n) 4^{N-n}` is `L_N 4^N/(n 4^n)`, in any field of characteristic
zero. -/
theorem p2M_weight (k : Type*) [Field k] [CharZero k] (N n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ N) :
    ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : k) =
      (p2M_lcm N : k) * 4 ^ N * (1 / ((n : k) * 4 ^ n)) := by
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h4 : (4 : k) ^ N = 4 ^ (N - n) * 4 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  rw [Nat.cast_mul, Nat.cast_div (p2M_dvd_lcm N n h1 h2) hn, h4]
  push_cast
  field_simp

/-- A sum over `1 ≤ n ≤ N` written as a sum over `0 ≤ i < N`, `n = i + 1`. -/
theorem p2M_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ i ∈ Finset.range N, f (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

/-- **Audit B.72** (appendix B.6, l.711-715):
`𝓕^{[N]}(ξ₀, y) = Σ_{n=1}^N ((1 - y)^n/(n 4^n)) B_n(y)` in `ℚ[y]`. -/
theorem p2M_FN_eq (N : ℕ) :
    p2M_FN N = ∑ n ∈ Finset.Icc 1 N, C (1 / ((n : ℚ) * 4 ^ n)) * (1 - X) ^ n *
      (exAE_B n).map (Int.castRingHom ℚ) := by
  have h0 : PowerSeries.coeff 0 p2C_Fser = 0 := by
    rw [p2C_Fser, PowerSeries.coeff_mk]
    simp only [↓reduceIte]
  rw [p2M_FN, ← Polynomial.eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range,
    Finset.sum_range_succ', h0, map_zero, zero_mul, add_zero, p2M_sum_Icc]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn : n + 1 ≠ 0 := by omega
  rw [p2C_Fser, PowerSeries.coeff_mk]
  simp only [hn, ↓reduceIte, RingHom.id_apply]
  have e : (C (1 / (((n + 1 : ℕ) : ℚ) * 4 ^ (n + 1))) : ℚ[X]) =
      C ((n + 1 : ℕ) : ℚ)⁻¹ * C (1 / 4) ^ (n + 1) := by
    rw [← C_pow, ← C_mul]
    congr 1
    rw [div_pow, one_pow, ← one_div_mul_one_div, one_div ((n + 1 : ℕ) : ℚ)]
  rw [smul_eq_C_mul, mul_pow, e]
  ring

/-- Every term of `S_N` has degree at most `3N`. -/
theorem p2M_S_natDegree_le (N : ℕ) : (p2M_S N).natDegree ≤ 3 * N := by
  refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  have hB := (exAE_height_divisibility n h1).2
  have h1X : ((1 : ℤ[X]) - X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_one, natDegree_X]
    omega
  refine natDegree_mul_le.trans ?_
  have h3 : (C ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℤ) * (1 - X) ^ n : ℤ[X]).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    calc n * ((1 : ℤ[X]) - X).natDegree ≤ n * 1 := Nat.mul_le_mul_left n h1X
      _ = n := mul_one n
  omega

/-- **Audit B.73, (eq:thermal-polynomial)** (appendix B.6, l.716-725). With
`L_N = lcm(1, …, N)` and `S_N(y) = Σ_{n=1}^N (L_N/n) 4^{N-n} (1 - y)^n B_n(y)`, a polynomial with
integer coefficients:
(1) `n 4^n` divides `L_N 4^N` for `1 ≤ n ≤ N`, and `(L_N/n) 4^{N-n}` is the integer
`L_N 4^N/(n 4^n)`;
(2) `S_N(y) = L_N 4^N 𝓕^{[N]}(ξ₀, y)`;
(3) `deg S_N ≤ 3N`, so `S_N(y) = Σ_{j=0}^{3N} s_j y^j` with the integers `s_j = [y^j] S_N`. -/
theorem p2M_thermal_polynomial (N : ℕ) :
    (∀ n : ℕ, 1 ≤ n → n ≤ N → n * 4 ^ n ∣ p2M_lcm N * 4 ^ N ∧
      ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℚ) =
        (p2M_lcm N : ℚ) * 4 ^ N * (1 / ((n : ℚ) * 4 ^ n))) ∧
    (p2M_S N).map (Int.castRingHom ℚ) = C ((p2M_lcm N : ℚ) * 4 ^ N) * p2M_FN N ∧
    (p2M_S N).natDegree ≤ 3 * N ∧
    p2M_S N = ∑ j ∈ Finset.range (3 * N + 1), C ((p2M_S N).coeff j) * X ^ j := by
  refine ⟨fun n h1 h2 ↦ ⟨p2M_denominator_dvd N n h1 h2, p2M_weight ℚ N n h1 h2⟩, ?_,
    p2M_S_natDegree_le N, ?_⟩
  · rw [p2M_FN_eq, p2M_S, Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, eq_intCast, Int.cast_natCast,
      p2M_weight ℚ N n h1 h2, C_mul]
    ring
  · exact (p2M_S N).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (p2M_S_natDegree_le N))

/-! ### The coefficients of `S_N` -/

/-- The coefficients of `(1 - y)^n`: `[y^i] (1 - y)^n = (-1)^i binom(n, i)`. -/
theorem p2M_coeff_one_sub_pow (n i : ℕ) :
    ((1 - X : ℤ[X]) ^ n).coeff i = (-1) ^ i * (n.choose i : ℤ) := by
  have h : (1 - X : ℤ[X]) = 1 + C (-1) * X := by
    rw [C_neg, C_1]
    ring
  have h2 : (1 + C (-1) * X : ℤ[X]) ^ n = ((1 + X : ℤ[X]) ^ n).comp (C (-1) * X) := by
    rw [pow_comp, add_comp, one_comp, X_comp]
  rw [h, h2, comp_C_mul_X_coeff, coeff_one_add_X_pow, mul_comm]

/-- "To obtain `y^j` from `y^k (1 - y)^n` one must select the term of degree `j - k` in
`(1 - y)^n`" (appendix B.6, l.726-727):
`[y^j] (1 - y)^n B_n = Σ_{k = max(0, j-n)}^{min(2n, j)} (-1)^{j-k} binom(n, j-k) a_{n,k}`. -/
theorem p2M_coeff_one_sub_pow_mul_B (n j : ℕ) (hn : 1 ≤ n) :
    ((1 - X : ℤ[X]) ^ n * exAE_B n).coeff j =
      ∑ k ∈ Finset.Icc (j - n) (min (2 * n) j),
        (-1) ^ (j - k) * (n.choose (j - k) : ℤ) * exAR_arr n k := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (exAE_B n).coeff a * ((1 - X : ℤ[X]) ^ n).coeff b) j]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k _ ↦ ?_)
  · rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hk
    rw [p2M_coeff_one_sub_pow]
    by_cases h2 : k ≤ 2 * n
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt
        ((exAE_height_divisibility n hn).2.trans_lt (by omega)), zero_mul]
  · rw [p2M_coeff_one_sub_pow, exAR_arr]
    ring

/-- **Audit B.74** (appendix B.6, l.725-734). For `0 ≤ j ≤ 3N` (and every other `j`, where both
sides vanish), with `a_{n,k} = [y^k] B_n`,
`s_j = Σ_{n=1}^N (L_N/n) 4^{N-n} Σ_{k = max(0, j-n)}^{min(2n, j)} (-1)^{j-k} binom(n, j-k) a_{n,k}`;
the inner sum is empty (zero) if `j - n > 2n`. The numbers `a_{n,k}` are the balanced residues
`bal_{R_n}(b_{n,k})`, `R_n = 2^{9n}`. -/
theorem p2M_thermal_coeff (N j : ℕ) :
    (p2M_S N).coeff j = ∑ n ∈ Finset.Icc 1 N, ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℤ) *
        ∑ k ∈ Finset.Icc (j - n) (min (2 * n) j),
          (-1) ^ (j - k) * (n.choose (j - k) : ℤ) * exAR_arr n k ∧
      (3 * N < j → (p2M_S N).coeff j = 0) ∧
      ∀ n k : ℕ, 1 ≤ n → exAR_arr n k = exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) := by
  refine ⟨?_, fun h ↦ coeff_eq_zero_of_natDegree_lt ((p2M_S_natDegree_le N).trans_lt h),
    fun n k hn ↦ (exAF_bal_val n hn k).symm⟩
  rw [p2M_S, finsetSum_coeff]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [mul_assoc, coeff_C_mul, p2M_coeff_one_sub_pow_mul_B n j (Finset.mem_Icc.1 hn).1]

/-! ### The truncated pressure -/

/-- `S_N(e^{-x}) = Σ_{j=0}^{3N} s_j e^{-jx}`. -/
theorem p2M_aeval_S (N : ℕ) (x : ℝ) :
    aeval (Real.exp (-x)) (p2M_S N) =
      ∑ j ∈ Finset.range (3 * N + 1), ((p2M_S N).coeff j : ℝ) * Real.exp (-((j : ℝ) * x)) := by
  conv_lhs => rw [(p2M_thermal_polynomial N).2.2.2]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, aeval_X, aeval_C, algebraMap_int_eq, eq_intCast, ← Real.exp_natCast_mul]
  congr 2
  ring

/-- **Audit B.75** (appendix B.6, l.734-739). In the variable `x = -log y = 4K` the truncated
zero-field pressure is `P_N(x) = ψ^{[N]}(e^{-x}, 0) = log 2 + (3/4) x - S_N(e^{-x})/(L_N 4^N)`. -/
theorem p2M_PN_eq (N : ℕ) (x : ℝ) :
    p2F_PN N x = Real.log 2 + 3 / 4 * x -
      aeval (Real.exp (-x)) (p2M_S N) / ((p2M_lcm N : ℝ) * 4 ^ N) := by
  have hL : (p2M_lcm N : ℝ) * 4 ^ N ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (p2M_lcm_pos N).ne') (by positivity)
  have hS : aeval (Real.exp (-x)) (p2M_S N) / ((p2M_lcm N : ℝ) * 4 ^ N) =
      ∑ n ∈ Finset.range N, aeval (Real.exp (-x)) (exAE_B (n + 1)) / ((n : ℝ) + 1) *
        ((1 - Real.exp (-x)) / (4 * Real.cosh 0 ^ 2)) ^ (n + 1) := by
    rw [div_eq_iff hL, p2M_S, map_sum, Finset.sum_mul, p2M_sum_Icc]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hw := p2M_weight ℝ N (n + 1) (by omega) (by have := Finset.mem_range.1 hn; omega)
    rw [map_mul, map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast, hw, map_pow,
      map_sub, map_one, aeval_X, Real.cosh_zero, one_pow, mul_one, div_pow]
    push_cast
    field_simp
  rw [p2F_PN, p2F_psiN, hS, Real.cosh_zero, mul_one, Real.log_exp]
  ring

/-- The derivative of `S_N` at `y = 1`: only `n = 1` contributes. -/
theorem p2M_S_derivative_one (N : ℕ) (hN : 1 ≤ N) :
    (derivative (p2M_S N)).eval 1 = -3 * (p2M_lcm N : ℤ) * 4 ^ (N - 1) := by
  have hterm : ∀ n : ℕ, (derivative (C ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℤ) * (1 - X) ^ n *
      exAE_B n)).eval 1 = if n = 1 then -3 * (p2M_lcm N : ℤ) * 4 ^ (N - 1) else
        if n = 0 then (derivative (C ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℤ) * (1 - X) ^ n *
          exAE_B n)).eval 1 else 0 := by
    intro n
    by_cases h1 : n = 1
    · subst h1
      simp only [↓reduceIte, pow_one, Nat.div_one]
      rw [p2C_example_one.2.2.2]
      simp only [derivative_mul, derivative_C, derivative_sub, derivative_one, derivative_X,
        derivative_add, derivative_X_pow, eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_C,
        eval_pow, eval_zero]
      push_cast
      ring
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte, zero_ne_one]
    · simp only [h1, h0, ↓reduceIte]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [derivative_mul, eval_add, eval_mul, eval_mul, derivative_C_mul, eval_mul,
        derivative_pow, eval_mul, eval_mul, eval_pow, eval_mul, eval_pow]
      simp
  rw [p2M_S, derivative_sum, eval_finsetSum, Finset.sum_eq_single_of_mem 1
    (Finset.mem_Icc.2 ⟨le_rfl, hN⟩)]
  · rw [hterm 1]
    simp only [↓reduceIte]
  · intro n hn h1
    rw [hterm n]
    have h0 : n ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1
      omega
    simp only [h1, h0, ↓reduceIte]

/-- The truncated pressure `P_N` is differentiable, with
`P_N'(x) = 3/4 + e^{-x} S_N'(e^{-x})/(L_N 4^N)`. -/
theorem p2M_PN_hasDerivAt (N : ℕ) (x : ℝ) :
    HasDerivAt (p2F_PN N) (3 / 4 + Real.exp (-x) *
      aeval (Real.exp (-x)) (derivative (p2M_S N)) / ((p2M_lcm N : ℝ) * 4 ^ N)) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-x)) x :=
    (hasDerivAt_neg x).exp.congr_deriv (by ring)
  have h2 := ((p2M_S N).hasDerivAt_aeval (Real.exp (-x))).comp x h1
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.log 2 + 3 / 4 * x) (3 / 4) x := by
    simpa using ((hasDerivAt_id x).const_mul (3 / 4 : ℝ)).const_add (Real.log 2)
  have h4 := h3.sub (h2.div_const ((p2M_lcm N : ℝ) * 4 ^ N))
  refine (h4.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ p2M_PN_eq N z)).congr_deriv ?_
  ring

/-- **Audit B.76** (appendix B.6, l.740-743). For `N ≥ 1`: every summand of `S_N` vanishes at
`y = 1`, `B_1(1) = 3`, `S_N'(1) = -3 L_N 4^{N-1}`; consequently `P_N(0) = log 2` and
`P_N'(0) = 0`. (For `N = 0` the sum is empty and `P_0(x) = log 2 + 3x/4`.) -/
theorem p2M_thermal_at_one (N : ℕ) (hN : 1 ≤ N) :
    ((∀ n ∈ Finset.Icc 1 N, (C ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℤ) * (1 - X) ^ n *
        exAE_B n).eval 1 = 0) ∧ (exAE_B 1).eval 1 = 3) ∧
    (derivative (p2M_S N)).eval 1 = -3 * (p2M_lcm N : ℤ) * 4 ^ (N - 1) ∧
    p2F_PN N 0 = Real.log 2 ∧ HasDerivAt (p2F_PN N) 0 0 ∧ deriv (p2F_PN N) 0 = 0 := by
  have h1 : ∀ n ∈ Finset.Icc 1 N, (C ((p2M_lcm N / n * 4 ^ (N - n) : ℕ) : ℤ) * (1 - X) ^ n *
        exAE_B n).eval 1 = 0 := by
    intro n hn
    have h0 : n ≠ 0 := by
      have := (Finset.mem_Icc.1 hn).1
      omega
    rw [eval_mul, eval_mul, eval_pow, eval_sub, eval_one, eval_X, sub_self, zero_pow h0, mul_zero,
      zero_mul]
  have hS0 : (p2M_S N).eval 1 = 0 := by
    rw [p2M_S, eval_finsetSum]
    exact Finset.sum_eq_zero h1
  have hcast : ∀ p : ℤ[X], aeval (1 : ℝ) p = ((p.eval 1 : ℤ) : ℝ) := fun p ↦ by
    have h5 := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) (1 : ℤ) p
    rwa [map_one] at h5
  have hD := p2M_S_derivative_one N hN
  have hder : HasDerivAt (p2F_PN N) 0 0 := by
    refine (p2M_PN_hasDerivAt N 0).congr_deriv ?_
    have h4 : (4 : ℝ) ^ N = 4 ^ (N - 1) * 4 := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    have hL : (p2M_lcm N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (p2M_lcm_pos N).ne'
    rw [neg_zero, Real.exp_zero, hcast, hD, h4]
    push_cast
    field_simp
    ring
  refine ⟨⟨h1, ?_⟩, hD, ?_, hder, hder.deriv⟩
  · rw [p2C_example_one.2.2.2]
    norm_num
  · rw [p2M_PN_eq, neg_zero, Real.exp_zero, hcast, hS0]
    simp

/-! ### The centred second difference of the truncated pressure -/

/-- "Each remaining monomial contributes the factor" (appendix B.6, l.748-753):
`e^{-j(x+δ)} - 2e^{-jx} + e^{-j(x-δ)} = e^{-jx}(e^{jδ} + e^{-jδ} - 2) = 4 e^{-jx} sinh²(jδ/2)`. -/
theorem p2M_exp_second_difference (j x δ : ℝ) :
    Real.exp (-(j * (x + δ))) - 2 * Real.exp (-(j * x)) + Real.exp (-(j * (x - δ))) =
        Real.exp (-(j * x)) * (Real.exp (j * δ) + Real.exp (-(j * δ)) - 2) ∧
      Real.exp (-(j * x)) * (Real.exp (j * δ) + Real.exp (-(j * δ)) - 2) =
        4 * Real.exp (-(j * x)) * Real.sinh (j * δ / 2) ^ 2 := by
  constructor
  · rw [show -(j * (x + δ)) = -(j * x) + -(j * δ) by ring,
      show -(j * (x - δ)) = -(j * x) + j * δ by ring, Real.exp_add, Real.exp_add]
    ring
  · have h1 : Real.exp (j * δ) = Real.exp (j * δ / 2) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-(j * δ)) = Real.exp (-(j * δ / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h3 : Real.exp (j * δ / 2) * Real.exp (-(j * δ / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h1, h2, Real.sinh_eq]
    linear_combination (2 * Real.exp (-(j * x))) * h3

/-- **Audit B.77, (eq:thermal-difference)** (appendix B.6, l.745-760). With
`D_{N,δ}(x) = (P_N(x + δ) - 2 P_N(x) + P_N(x - δ))/δ²` (`p2F_D (p2F_PN N) δ x`),
`D_{N,δ}(x) = -(4/(L_N 4^N δ²)) Σ_{j=1}^{3N} s_j e^{-jx} sinh²(jδ/2)`. The paper takes
`0 < δ < x`; the identity holds for all real `x`, `δ ≠ 0` (and for `δ = 0` in Lean's convention
`1/0 = 0`). -/
theorem p2M_thermal_difference (N : ℕ) (δ x : ℝ) :
    p2F_D (p2F_PN N) δ x =
      (p2F_PN N (x + δ) - 2 * p2F_PN N x + p2F_PN N (x - δ)) / δ ^ 2 ∧
    p2F_D (p2F_PN N) δ x = -(4 / ((p2M_lcm N : ℝ) * 4 ^ N * δ ^ 2)) *
      ∑ j ∈ Finset.Icc 1 (3 * N), ((p2M_S N).coeff j : ℝ) * Real.exp (-((j : ℝ) * x)) *
        Real.sinh ((j : ℝ) * δ / 2) ^ 2 := by
  refine ⟨rfl, ?_⟩
  have h1 : p2F_PN N (x + δ) - 2 * p2F_PN N x + p2F_PN N (x - δ) =
      -(4 / ((p2M_lcm N : ℝ) * 4 ^ N)) * ∑ j ∈ Finset.Icc 1 (3 * N),
        ((p2M_S N).coeff j : ℝ) * Real.exp (-((j : ℝ) * x)) *
          Real.sinh ((j : ℝ) * δ / 2) ^ 2 := by
    have h2 : aeval (Real.exp (-(x + δ))) (p2M_S N) - 2 * aeval (Real.exp (-x)) (p2M_S N) +
        aeval (Real.exp (-(x - δ))) (p2M_S N) = 4 * ∑ j ∈ Finset.Icc 1 (3 * N),
          ((p2M_S N).coeff j : ℝ) * Real.exp (-((j : ℝ) * x)) *
            Real.sinh ((j : ℝ) * δ / 2) ^ 2 := by
      rw [p2M_aeval_S, p2M_aeval_S, p2M_aeval_S, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.sum_range_succ', p2M_sum_Icc, Finset.mul_sum]
      have h0 : ((p2M_S N).coeff 0 : ℝ) * Real.exp (-(((0 : ℕ) : ℝ) * (x + δ))) -
          2 * (((p2M_S N).coeff 0 : ℝ) * Real.exp (-(((0 : ℕ) : ℝ) * x))) +
          ((p2M_S N).coeff 0 : ℝ) * Real.exp (-(((0 : ℕ) : ℝ) * (x - δ))) = 0 := by
        simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero]
        ring
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h3 := p2M_exp_second_difference ((j + 1 : ℕ) : ℝ) x δ
      linear_combination ((p2M_S N).coeff (j + 1) : ℝ) * (h3.1.trans h3.2)
    rw [p2M_PN_eq, p2M_PN_eq, p2M_PN_eq]
    linear_combination -(1 / ((p2M_lcm N : ℝ) * 4 ^ N)) * h2
  rw [p2F_D, h1, ← div_div]
  ring

/-- "Taking `δ ↓ 0` amounts to replacing `4 sinh²(jδ/2)/δ²` by `j²`" (appendix B.6, l.761-762). -/
theorem p2M_sinh_sq_tendsto (j : ℝ) :
    Tendsto (fun δ : ℝ ↦ 4 * Real.sinh (j * δ / 2) ^ 2 / δ ^ 2) (𝓝[≠] 0) (𝓝 (j ^ 2)) := by
  have h1 : HasDerivAt (fun δ : ℝ ↦ Real.sinh (j * δ / 2)) (j / 2) 0 := by
    have h2 : HasDerivAt (fun δ : ℝ ↦ j * δ / 2) (j / 2) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul j).div_const 2).congr_deriv (by rw [mul_one])
    refine h2.sinh.congr_deriv ?_
    rw [mul_zero, zero_div, Real.cosh_zero, one_mul]
  have h4 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).pow 2
  have h5 := h4.const_mul 4
  rw [show 4 * (j / 2) ^ 2 = j ^ 2 by ring] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := hδ
  simp only [zero_add, mul_zero, zero_div, Real.sinh_zero, sub_zero, smul_eq_mul]
  field_simp

/-- **Audit B.78** (appendix B.6, l.761-763). At fixed `N`, the limit `δ → 0` of `D_{N,δ}(x)`,
obtained by replacing `4 sinh²(jδ/2)/δ²` by `j²`, is `P_N''(x)`:
`lim_{δ → 0} D_{N,δ}(x) = P_N''(x) = -(1/(L_N 4^N)) Σ_{j=1}^{3N} j² s_j e^{-jx}`. The limit is taken
over `δ ≠ 0`; in particular it holds for `δ ↓ 0`. -/
theorem p2M_thermal_limit (N : ℕ) (x : ℝ) :
    (∀ j : ℝ, Tendsto (fun δ : ℝ ↦ 4 * Real.sinh (j * δ / 2) ^ 2 / δ ^ 2) (𝓝[≠] 0) (𝓝 (j ^ 2))) ∧
    Tendsto (fun δ : ℝ ↦ p2F_D (p2F_PN N) δ x) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 (p2F_PN N) x)) ∧
    Tendsto (fun δ : ℝ ↦ p2F_D (p2F_PN N) δ x) (𝓝[>] 0) (𝓝 (iteratedDeriv 2 (p2F_PN N) x)) ∧
    iteratedDeriv 2 (p2F_PN N) x = -(1 / ((p2M_lcm N : ℝ) * 4 ^ N)) *
      ∑ j ∈ Finset.Icc 1 (3 * N), (j : ℝ) ^ 2 * ((p2M_S N).coeff j : ℝ) *
        Real.exp (-((j : ℝ) * x)) := by
  have hsum : Tendsto (fun δ : ℝ ↦ p2F_D (p2F_PN N) δ x) (𝓝[≠] 0)
      (𝓝 (-(1 / ((p2M_lcm N : ℝ) * 4 ^ N)) * ∑ j ∈ Finset.Icc 1 (3 * N),
        (j : ℝ) ^ 2 * ((p2M_S N).coeff j : ℝ) * Real.exp (-((j : ℝ) * x)))) := by
    have h1 : Tendsto (fun δ : ℝ ↦ ∑ j ∈ Finset.Icc 1 (3 * N),
        4 * Real.sinh ((j : ℝ) * δ / 2) ^ 2 / δ ^ 2 * ((p2M_S N).coeff j : ℝ) *
          Real.exp (-((j : ℝ) * x))) (𝓝[≠] 0)
        (𝓝 (∑ j ∈ Finset.Icc 1 (3 * N),
          (j : ℝ) ^ 2 * ((p2M_S N).coeff j : ℝ) * Real.exp (-((j : ℝ) * x)))) :=
      tendsto_finsetSum _ fun j _ ↦ ((p2M_sinh_sq_tendsto j).mul_const _).mul_const _
    refine (h1.const_mul (-(1 / ((p2M_lcm N : ℝ) * 4 ^ N)))).congr fun δ ↦ ?_
    rw [(p2M_thermal_difference N δ x).2, ← div_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsmooth : ContDiff ℝ 2 (p2F_PN N) := by
    have h1 : p2F_PN N = fun x : ℝ ↦ Real.log 2 + 3 / 4 * x -
        aeval (Real.exp (-x)) (p2M_S N) / ((p2M_lcm N : ℝ) * 4 ^ N) :=
      funext fun z ↦ p2M_PN_eq N z
    rw [h1]
    have h2 : ContDiff ℝ 2 fun z : ℝ ↦ aeval (Real.exp (-z)) (p2M_S N) :=
      (Polynomial.contDiff_aeval (p2M_S N) 2).comp (by fun_prop)
    fun_prop
  have hlim : Tendsto (fun δ : ℝ ↦ p2F_D (p2F_PN N) δ x) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 2 (p2F_PN N) x)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine p2M_second_difference_limit (p2F_PN N) x
      (Eventually.of_forall fun z ↦ (p2M_PN_hasDerivAt N z).differentiableAt) ?_
    have h3 := hsmooth.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at h3
    exact h3 x
  exact ⟨p2M_sinh_sq_tendsto, hlim, hlim.mono_left
    (nhdsWithin_mono 0 fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hδ),
    tendsto_nhds_unique hlim hsum⟩

/-- **Audit B.79** (appendix B.6, l.764-772), with `D_{N,δ}(x)` written as the right side of
(eq:thermal-difference): for `N ≥ 1` and `0 < δ < x` (also `δ = x`), it differs from the centred
second difference of the pressure `ψ_{3D}(e^{-x}, 0)` by at most `2/(δ²√N)`. The bound is
`p2F_second_difference_bound`. -/
theorem p2M_thermal_error (N : ℕ) (hN : 1 ≤ N) (δ x : ℝ) (hδ : 0 < δ) (hx : δ ≤ x) :
    |-(4 / ((p2M_lcm N : ℝ) * 4 ^ N * δ ^ 2)) *
        ∑ j ∈ Finset.Icc 1 (3 * N), ((p2M_S N).coeff j : ℝ) * Real.exp (-((j : ℝ) * x)) *
          Real.sinh ((j : ℝ) * δ / 2) ^ 2 -
      (p2F_psi3D (Real.exp (-(x + δ))) 0 - 2 * p2F_psi3D (Real.exp (-x)) 0 +
        p2F_psi3D (Real.exp (-(x - δ))) 0) / δ ^ 2| ≤ 2 / (δ ^ 2 * Real.sqrt N) := by
  rw [← (p2M_thermal_difference N δ x).2]
  exact p2F_second_difference_bound N hN δ x hδ hx

end Ising3D
