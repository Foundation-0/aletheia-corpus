import Ising.Shared.Consequences.Arithmetic.Arithmetic
import Ising.Shared.Arithmetic.Integrality.GaussSeq

/-!
# The finite Euler-product countermodel (D6/D7): statement C45 of `Challenge_full.lean`
-/

noncomputable section

open scoped PowerSeries Polynomial

namespace Ising3D

/-- The Euler exponents `e_N` of `g ∈ tℚ[[t]]`, defined by `exp g = ∏_N (1 - t^N)^{-e_N}`, i.e.
`g = -Σ_N e_N log(1 - t^N)`. Comparing coefficients gives `n g_n = Σ_{N ∣ n} N e_N`, and Möbius
inversion gives the closed form used here, `e_N = Σ_{m ∣ N} (μ(m) / m) g_{N/m}`. -/
def eulerExponent (g : ℚ⟦X⟧) (N : ℕ) : ℚ :=
  ∑ m ∈ N.divisors, (ArithmeticFunction.moebius m : ℚ) / m * PowerSeries.coeff (N / m) g

/-- The logarithm of a finite Euler product, `-Σ_{n ≤ N₀} e_n log(1 - tⁿ)`. -/
def finiteEulerLog (e : ℕ → ℚ) (N₀ : ℕ) : ℚ⟦X⟧ :=
  -∑ n ∈ Finset.Icc 1 N₀, e n • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)

/-- The coefficients of `log (1 - Xⁿ) = -Σ_{k ≥ 1} X^{nk} / k`. -/
theorem coeff_log_subst_neg_X_pow {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    PowerSeries.coeff m ((PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) =
      if n ∣ m then -((n : ℚ) / m) else 0 := by
  have h1 : PowerSeries.HasSubst (-(PowerSeries.X : ℚ⟦X⟧)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have h2 : PowerSeries.HasSubst ((PowerSeries.X : ℚ⟦X⟧) ^ n) := PowerSeries.HasSubst.X_pow hn
  have hX : (-(PowerSeries.X : ℚ⟦X⟧)).subst ((PowerSeries.X : ℚ⟦X⟧) ^ n) =
      -(PowerSeries.X : ℚ⟦X⟧) ^ n := by
    rw [← PowerSeries.coe_substAlgHom h2, map_neg, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X h2]
  rw [← hX, ← PowerSeries.subst_comp_subst_apply h1 h2, PowerSeries.coeff_subst_X_pow hn,
    ← neg_one_smul ℚ PowerSeries.X, ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale,
    PowerSeries.coeff_log]
  split_ifs with hd h0
  · obtain ⟨k, rfl⟩ := hd
    simp_all
  · obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hn)] at h0 ⊢
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_mul]
    field_simp
    rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · rfl

/-- `log (1 - Xⁿ)` has zero constant coefficient. -/
theorem constantCoeff_log_subst_neg_X_pow {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.constantCoeff ((PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_log_subst_neg_X_pow hn]
  simp

/-- The coefficients of `-Σ_{n ≤ N₀} e_n log(1 - Xⁿ)`. -/
theorem coeff_finiteEulerLog (e : ℕ → ℚ) (N₀ m : ℕ) :
    PowerSeries.coeff m (finiteEulerLog e N₀) =
      ∑ n ∈ (Finset.Icc 1 N₀).filter (· ∣ m), e n * n / m := by
  rw [finiteEulerLog, map_neg, map_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by
    rw [Finset.mem_Icc] at hn
    omega
  rw [PowerSeries.coeff_smul, coeff_log_subst_neg_X_pow hn0, smul_eq_mul]
  split_ifs <;> ring

/-- Möbius inversion of the definition of the Euler exponents: `Σ_{n ∣ m} n e_n = m g_m`. -/
theorem sum_divisors_mul_eulerExponent (g : ℚ⟦X⟧) {m : ℕ} (hm : 0 < m) :
    ∑ n ∈ m.divisors, (n : ℚ) * eulerExponent g n = m * PowerSeries.coeff m g := by
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℚ)
    (f := fun n ↦ (n : ℚ) * eulerExponent g n)
    (g := fun n ↦ (n : ℚ) * PowerSeries.coeff n g)).2 (fun n _ ↦ ?_) m hm
  rw [Nat.sum_divisorsAntidiagonal
    (fun a b ↦ (ArithmeticFunction.moebius a : ℚ) * ((b : ℚ) * PowerSeries.coeff b g)),
    eulerExponent, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.pos_of_mem_divisors hk |>.ne'
  rw [Nat.cast_div hkn hk0]
  field_simp

/-- The finite Euler logarithm built from the Euler exponents of `g` agrees with `g` through
order `N₀`. -/
theorem coeff_finiteEulerLog_eulerExponent (g : ℚ⟦X⟧) (hg : PowerSeries.constantCoeff g = 0)
    {N₀ m : ℕ} (hm : m ≤ N₀) :
    PowerSeries.coeff m (finiteEulerLog (eulerExponent g) N₀) = PowerSeries.coeff m g := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [coeff_finiteEulerLog, hg]
  · have hs : (Finset.Icc 1 N₀).filter (· ∣ m) = m.divisors := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h⟩
        exact ⟨h, hm0.ne'⟩
      · rintro ⟨h, -⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h hm0, (Nat.le_of_dvd hm0 h).trans hm⟩, h⟩
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    rw [coeff_finiteEulerLog, hs, ← Finset.sum_div, div_eq_iff hm', mul_comm _ (m : ℚ),
      ← sum_divisors_mul_eulerExponent g hm0]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

/-- One step beyond the matched range: the coefficient of `X^N` in the Euler logarithm truncated
at `N - 1` misses exactly `e_N`. -/
theorem coeff_finiteEulerLog_eulerExponent_pred (g : ℚ⟦X⟧) {N : ℕ} (hN : 0 < N) :
    PowerSeries.coeff N (finiteEulerLog (eulerExponent g) (N - 1)) =
      PowerSeries.coeff N g - eulerExponent g N := by
  have hs : (Finset.Icc 1 (N - 1)).filter (· ∣ N) = N.properDivisors := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_properDivisors]
    constructor
    · rintro ⟨⟨-, h1⟩, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, h1⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hN, by omega⟩, h⟩
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hsum := sum_divisors_mul_eulerExponent g hN
  rw [← Nat.cons_self_properDivisors hN.ne', Finset.sum_cons] at hsum
  rw [coeff_finiteEulerLog, hs, ← Finset.sum_div, div_eq_iff hN']
  have hc : ∑ n ∈ N.properDivisors, eulerExponent g n * n =
      ∑ n ∈ N.properDivisors, (n : ℚ) * eulerExponent g n :=
    Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hc]
  linear_combination hsum

/-- `exp` turns finite sums of power series with zero constant coefficient into products. -/
theorem exp_subst_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 0) :
    (PowerSeries.exp ℚ).subst (∑ i ∈ s, f i) = ∏ i ∈ s, (PowerSeries.exp ℚ).subst (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, PowerSeries.subst_zero_eq_C_constantCoeff]
    simp
  | insert i s hi ih =>
    have hs : PowerSeries.constantCoeff (∑ j ∈ s, f j) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      exp_subst_add (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- If `exp a` and `exp (-a)` have integer coefficients, so does `exp (k a)` for every `k ∈ ℤ`. -/
theorem exists_int_exp_subst_zsmul {a : ℚ⟦X⟧} (ha : PowerSeries.constantCoeff a = 0)
    {U V : ℤ⟦X⟧} (hU : (PowerSeries.exp ℚ).subst a = PowerSeries.map (Int.castRingHom ℚ) U)
    (hV : (PowerSeries.exp ℚ).subst (-a) = PowerSeries.map (Int.castRingHom ℚ) V) (k : ℤ) :
    ∃ W : ℤ⟦X⟧, (PowerSeries.exp ℚ).subst ((k : ℚ) • a) =
      PowerSeries.map (Int.castRingHom ℚ) W := by
  have hpow : ∀ b : ℚ⟦X⟧, PowerSeries.constantCoeff b = 0 → ∀ j : ℕ,
      (PowerSeries.exp ℚ).subst (j • b) = ((PowerSeries.exp ℚ).subst b) ^ j := by
    intro b hb j
    have h := exp_subst_sum (Finset.range j) (fun _ ↦ b) (fun _ _ ↦ hb)
    rwa [Finset.sum_const, Finset.card_range, Finset.prod_const, Finset.card_range] at h
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨U ^ j, ?_⟩
    rw [Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_pow, ← hU]
    exact hpow a ha j
  · refine ⟨V ^ j, ?_⟩
    rw [Int.cast_neg, Int.cast_natCast, neg_smul, ← smul_neg, Nat.cast_smul_eq_nsmul, map_pow,
      ← hV]
    exact hpow (-a) (by rw [map_neg, ha, neg_zero]) j

/-- `exp (k log (1 - Xⁿ)) = (1 - Xⁿ)^k` has integer coefficients for every `k ∈ ℤ`. -/
theorem exists_int_exp_subst_zsmul_log {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    ∃ W : ℤ⟦X⟧, (PowerSeries.exp ℚ).subst
      ((k : ℚ) • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) =
        PowerSeries.map (Int.castRingHom ℚ) W := by
  set P : ℤ⟦X⟧ := 1 - PowerSeries.X ^ n with hP
  have hP1 : PowerSeries.constantCoeff P = 1 := by simp [hP, hn]
  have hmapP : PowerSeries.map (Int.castRingHom ℚ) P - 1 = -(PowerSeries.X : ℚ⟦X⟧) ^ n := by
    simp [hP]
  have hc1 : ∀ W : ℤ⟦X⟧, PowerSeries.constantCoeff W = 1 →
      MvPowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ) W) = 1 := fun W hW ↦ by
    change PowerSeries.constantCoeff _ = 1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hW, map_one]
  have hcP := hc1 P hP1
  set V : ℤ⟦X⟧ := PowerSeries.invOfUnit P 1 with hV
  have hPV : PowerSeries.map (Int.castRingHom ℚ) P * PowerSeries.map (Int.castRingHom ℚ) V = 1 := by
    rw [← map_mul, PowerSeries.mul_invOfUnit P 1 (by simp [hP1]), map_one]
  have hcV := hc1 V (by simp [hV, PowerSeries.constantCoeff_invOfUnit])
  refine exists_int_exp_subst_zsmul (U := P) (V := V)
    (constantCoeff_log_subst_neg_X_pow hn) ?_ ?_ k
  · rw [← hmapP]
    exact exp_log_subst_eq_self hcP
  · rw [← hmapP, ← log_subst_of_mul_eq_one _ _ hcP hPV]
    exact exp_log_subst_eq_self hcV

/-- `Σ_{n ∈ s} f_n log(1 - Xⁿ)` has zero constant coefficient. -/
theorem constantCoeff_sum_smul_log (s : Finset ℕ) (f : ℕ → ℚ) (hs : ∀ n ∈ s, n ≠ 0) :
    PowerSeries.constantCoeff
      (∑ n ∈ s, f n • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) = 0 := by
  rw [map_sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  simp [constantCoeff_log_subst_neg_X_pow (hs n hn)]

/-- A finite sum `Σ_{n ∈ s} f_n log(1 - Xⁿ)` with integers `f_n` has an integral exponential. -/
theorem exists_int_exp_subst_sum_log (s : Finset ℕ) (f : ℕ → ℚ) (hs : ∀ n ∈ s, n ≠ 0)
    (hf : ∀ n ∈ s, ∃ z : ℤ, f n = z) :
    ∃ W : ℤ⟦X⟧, (PowerSeries.exp ℚ).subst
      (∑ n ∈ s, f n • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) =
        PowerSeries.map (Int.castRingHom ℚ) W := by
  have h : ∀ n ∈ s, ∃ W : ℤ⟦X⟧, (PowerSeries.exp ℚ).subst
      (f n • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) =
        PowerSeries.map (Int.castRingHom ℚ) W := by
    intro n hn
    obtain ⟨z, hz⟩ := hf n hn
    rw [hz]
    exact exists_int_exp_subst_zsmul_log (hs n hn) z
  choose! W hW using h
  refine ⟨∏ n ∈ s, W n, ?_⟩
  rw [exp_subst_sum _ _ fun n hn ↦ ?_, map_prod]
  · exact Finset.prod_congr rfl hW
  · simp [constantCoeff_log_subst_neg_X_pow (hs n hn)]

/-- If `h = O(X^N)` with `N ≥ 1`, then `exp h` and `h` have the same coefficient of `X^N`. -/
theorem coeff_exp_subst_of_coeff_lt {h : ℚ⟦X⟧} {N : ℕ} (hN : N ≠ 0)
    (hlt : ∀ m < N, PowerSeries.coeff m h = 0) :
    PowerSeries.coeff N ((PowerSeries.exp ℚ).subst h) = PowerSeries.coeff N h := by
  obtain ⟨u, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hlt
  have hs : PowerSeries.HasSubst ((PowerSeries.X : ℚ⟦X⟧) ^ N * u) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hN])
  rw [PowerSeries.coeff_subst' hs, finsum_eq_single _ 1]
  · simp
  · intro k hk
    rcases k with _ | _ | k
    · simp [hN]
    · exact absurd rfl hk
    · have hNk : ¬ N * (k + 1 + 1) ≤ N := by
        have := Nat.pos_of_ne_zero hN
        nlinarith
      rw [mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul', ite_eq_right hNk, smul_zero]

/-- If `exp g` has integer coefficients, then so do all the Euler exponents of `g`. -/
theorem exists_int_eulerExponent (g : ℚ⟦X⟧) (hg : PowerSeries.constantCoeff g = 0) (E : ℤ⟦X⟧)
    (hE : (PowerSeries.exp ℚ).subst g = PowerSeries.map (Int.castRingHom ℚ) E) (N : ℕ) :
    ∃ z : ℤ, eulerExponent g N = z := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, by simp [eulerExponent]⟩
  have hs : ∀ n ∈ Finset.Icc 1 (N - 1), n ≠ 0 := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    omega
  obtain ⟨W, hW⟩ := exists_int_exp_subst_sum_log (Finset.Icc 1 (N - 1)) (eulerExponent g) hs
    (fun n hn ↦ ih n (by rw [Finset.mem_Icc] at hn; omega))
  set h := g - finiteEulerLog (eulerExponent g) (N - 1) with hh
  have hexp : (PowerSeries.exp ℚ).subst h = PowerSeries.map (Int.castRingHom ℚ) (E * W) := by
    rw [hh, finiteEulerLog, sub_neg_eq_add,
      exp_subst_add hg (constantCoeff_sum_smul_log _ _ hs), hE, hW, map_mul]
  have hlt : ∀ m < N, PowerSeries.coeff m h = 0 := fun m hm ↦ by
    rw [hh, map_sub, coeff_finiteEulerLog_eulerExponent g hg (by omega : m ≤ N - 1), sub_self]
  have hcN : PowerSeries.coeff N h = eulerExponent g N := by
    rw [hh, map_sub, coeff_finiteEulerLog_eulerExponent_pred g hN]
    ring
  refine ⟨PowerSeries.coeff N (E * W), ?_⟩
  rw [← hcN, ← coeff_exp_subst_of_coeff_lt hN.ne' hlt, hexp, PowerSeries.coeff_map, eq_intCast]

/-- `(1 - Xⁿ) · (log (1 - Xⁿ))' = (1 - Xⁿ)'`. -/
theorem coe_mul_derivative_log_subst {n : ℕ} (hn : n ≠ 0) :
    ((1 - Polynomial.X ^ n : ℚ[X]) : ℚ⟦X⟧) *
        PowerSeries.derivative ((PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) =
      (Polynomial.derivative (1 - Polynomial.X ^ n : ℚ[X]) : ℚ⟦X⟧) := by
  have hc : MvPowerSeries.constantCoeff ((1 - Polynomial.X ^ n : ℚ[X]) : ℚ⟦X⟧) = 1 := by
    change PowerSeries.constantCoeff _ = 1
    simp [hn]
  have h1 : ((1 - Polynomial.X ^ n : ℚ[X]) : ℚ⟦X⟧) - 1 = -(PowerSeries.X : ℚ⟦X⟧) ^ n := by
    simp
  have hexp := exp_log_subst_eq_self hc
  rw [h1] at hexp
  have hd := congrArg PowerSeries.derivative hexp
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero'
    (constantCoeff_log_subst_neg_X_pow hn)), PowerSeries.derivative_exp, hexp,
    PowerSeries.derivative_coe] at hd
  exact hd

/-- `Q · g'` is a polynomial for `Q = ∏_{n ∈ s} (1 - Xⁿ)` and `g = Σ_{n ∈ s} f_n log(1 - Xⁿ)`. -/
theorem exists_coe_mul_derivative_sum_log (s : Finset ℕ) (f : ℕ → ℚ) (hs : ∀ n ∈ s, n ≠ 0) :
    ∃ R : ℚ[X], ((∏ n ∈ s, (1 - Polynomial.X ^ n) : ℚ[X]) : ℚ⟦X⟧) *
      PowerSeries.derivative
        (∑ n ∈ s, f n • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n)) = R := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨R, hR⟩ := ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)
    have hL := coe_mul_derivative_log_subst (hs i (Finset.mem_insert_self i s))
    refine ⟨(∏ n ∈ s, (1 - Polynomial.X ^ n)) * Polynomial.C (f i) *
      Polynomial.derivative (1 - Polynomial.X ^ i) + (1 - Polynomial.X ^ i) * R, ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi, map_add, Polynomial.coe_mul,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_C, Derivation.map_smul, PowerSeries.smul_eq_C_mul]
    linear_combination
      ((∏ n ∈ s, (1 - Polynomial.X ^ n) : ℚ[X]) * PowerSeries.C (f i)) * hL +
        ((1 - Polynomial.X ^ i : ℚ[X]) : ℚ⟦X⟧) * hR

/-- A power series whose derivative is a rational function `R / Q` is D-finite: it is
annihilated by `R Q ∂² + (R Q' - R' Q) ∂` (or by `∂` when `R = 0`). -/
theorem isDFinite_of_mul_derivative_eq {G : ℂ⟦X⟧} {Q R : ℂ[X]} (hQ : Q ≠ 0)
    (h : (Q : ℂ⟦X⟧) * PowerSeries.derivative G = R) : IsDFinite G := by
  have hsmul : ∀ (c : ℂ[X]) (H : ℂ⟦X⟧), c • H = (c : ℂ⟦X⟧) * H := fun c H ↦ by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      PowerSeries.map_id]
    rfl
  have hQ' : (Q : ℂ⟦X⟧) ≠ 0 := by
    rwa [Ne, Polynomial.coe_eq_zero_iff]
  by_cases hR : R = 0
  · refine ⟨Finsupp.single 1 1, by simp, ?_⟩
    rw [Finsupp.sum_single_index (by simp), one_smul]
    rw [hR, Polynomial.coe_zero] at h
    exact (mul_eq_zero.1 h).resolve_left hQ'
  · refine ⟨Finsupp.single 2 (R * Q) +
      Finsupp.single 1 (R * Polynomial.derivative Q - Polynomial.derivative R * Q), ?_, ?_⟩
    · intro h0
      have h2 := congrArg (fun a : ℕ →₀ ℂ[X] ↦ a 2) h0
      simp at h2
      exact h2.elim hR hQ
    · rw [Finsupp.sum_add_index' (h := fun i c ↦ c • iterDeriv i G) (fun _ ↦ zero_smul _ _)
          (fun _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), hsmul, hsmul]
      have hd := congrArg PowerSeries.derivative h
      rw [Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe, smul_eq_mul,
        smul_eq_mul] at hd
      simp only [iterDeriv, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
        id, Polynomial.coe_mul, Polynomial.coe_sub]
      linear_combination (R : ℂ⟦X⟧) * hd - (Polynomial.derivative R : ℂ⟦X⟧) * h

/-- Each coefficient of `-Σ_{n ≤ N₀} e_n log(1 - Xⁿ)` is bounded by `Σ_n |e_n|`. -/
theorem abs_coeff_finiteEulerLog_le (e : ℕ → ℚ) (N₀ m : ℕ) :
    |PowerSeries.coeff m (finiteEulerLog e N₀)| ≤ ∑ n ∈ Finset.Icc 1 N₀, |e n| := by
  rw [coeff_finiteEulerLog]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n hn ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ abs_nonneg _))
  have hnm : n ∣ m := (Finset.mem_filter.1 hn).2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, mul_div_assoc]
    have h1 : (n : ℚ) / m ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_dvd hm hnm) (by positivity)
    calc |e n| * (n / m) ≤ |e n| * 1 := by gcongr
      _ = |e n| := mul_one _

/-- **C45** (D6/D7): for every `N₀` the logarithm of the finite Euler product with the true
exponents `e₁, …, e_{N₀}` of `p` matches `p` through order `N₀`, has an integral exponential, is
D-finite and converges on the open unit disc. -/
theorem finiteEulerLog_matches_prefix (N₀ : ℕ) :
    (∀ n ≤ N₀, PowerSeries.coeff n (finiteEulerLog (eulerExponent isotropicSeries) N₀) =
        PowerSeries.coeff n isotropicSeries) ∧
      HasIntegerCoeffs (formalExp (finiteEulerLog (eulerExponent isotropicSeries) N₀)) ∧
      IsDFinite (PowerSeries.map (algebraMap ℚ ℂ)
        (finiteEulerLog (eulerExponent isotropicSeries) N₀)) ∧
      ∀ z : ℂ, ‖z‖ < 1 → Summable fun n : ℕ ↦
        ((PowerSeries.coeff n (finiteEulerLog (eulerExponent isotropicSeries) N₀) : ℚ) : ℂ) *
          z ^ n := by
  set e := eulerExponent isotropicSeries with he
  have hs : ∀ n ∈ Finset.Icc 1 N₀, n ≠ 0 := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn
    omega
  obtain ⟨E, -, hE⟩ := exp_isotropicSeries_integral
  refine ⟨fun n hn ↦ coeff_finiteEulerLog_eulerExponent _ constantCoeff_isotropicSeries hn,
    ?_, ?_, ?_⟩
  · have hneg : finiteEulerLog e N₀ = ∑ n ∈ Finset.Icc 1 N₀,
        (-e n) • (PowerSeries.log ℚ).subst (-(PowerSeries.X : ℚ⟦X⟧) ^ n) := by
      rw [finiteEulerLog, ← Finset.sum_neg_distrib]
      simp_rw [neg_smul]
    obtain ⟨W, hW⟩ := exists_int_exp_subst_sum_log (Finset.Icc 1 N₀) (fun n ↦ -e n) hs
      fun n _ ↦ by
        obtain ⟨z, hz⟩ := exists_int_eulerExponent _ constantCoeff_isotropicSeries E hE n
        exact ⟨-z, by rw [he, hz, Int.cast_neg]⟩
    exact ⟨W, by rw [formalExp, hneg, hW]; rfl⟩
  · obtain ⟨R, hR⟩ := exists_coe_mul_derivative_sum_log (Finset.Icc 1 N₀) e hs
    set Q : ℚ[X] := ∏ n ∈ Finset.Icc 1 N₀, (1 - Polynomial.X ^ n) with hQ
    have hD : PowerSeries.derivative (PowerSeries.map (algebraMap ℚ ℂ) (finiteEulerLog e N₀)) =
        PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.derivative (finiteEulerLog e N₀)) := by
      ext n
      simp [PowerSeries.coeff_derivative]
    refine isDFinite_of_mul_derivative_eq (Q := Q.map (algebraMap ℚ ℂ))
      (R := (-R).map (algebraMap ℚ ℂ)) ?_ ?_
    · intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp only [hQ, Polynomial.map_prod, Polynomial.eval_prod, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero,
        Finset.prod_eq_zero_iff] at this
      obtain ⟨n, hn, h1⟩ := this
      rw [zero_pow (hs n hn), sub_zero] at h1
      exact one_ne_zero h1
    · rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, hD, ← map_mul,
        finiteEulerLog, map_neg, mul_neg, hR, Polynomial.coe_neg]
  · intro z hz
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
      (∑ n ∈ Finset.Icc 1 N₀, |(e n : ℝ)|)) fun m ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_ratCast]
    gcongr
    exact_mod_cast abs_coeff_finiteEulerLog_le e N₀ m

end Ising3D
