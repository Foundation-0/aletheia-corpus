/-
SPDX-License-Identifier: Apache-2.0
Universal parametric and sublinear rational abc theorem unifying S1Rational (k=16, slope 91/8)
and S6RationalTighter (k=32, slope 181/16), attaining the exact asymptotic infimum 1437/128
with an explicit logarithmic correction and arbitrary-step k >= 1 specialization.
Builds on Astra.Slope (modified Witt range, Apache-2.0).
-/
import Astra.Slope

noncomputable section
open Real NumberField UniqueFactorizationMonoid Abc Abc.SlopeOne Filter Topology

namespace ParametricRationalAbc

/-- Witt jet depth parameter matching S1Rational and S6RationalTighter. -/
def depth (n : ℕ) : ℕ := (2874 * (n + 2) + 511) / 512 - 3

/-- Exact multiplicative prefactor in the rational Witt threshold. -/
def factor (l : ℕ) : ℕ := 101 * 211815584 * 4000 * 8192 * (l + 18) * (l + 3)

/-- Exact sublinear-overhead inner exponent: 2 * depth n + log2((depth n + 18)(depth n + 3)) + 55.
Eliminates the finite-step linear penalty 2/k completely. -/
def sublinearExponent (n : ℕ) : ℕ :=
  2 * depth n + ((depth n + 18) * (depth n + 3)).log2 + 55

/-- Numerator of the k-step rational slope: stepSlopeNum k / k.
Specializes to 182/16 = 91/8 (k=16, S1Rational) and 362/32 = 181/16 (k=32, S6RationalTighter). -/
def stepSlopeNum (k : ℕ) : ℕ := 2 * ((2874 * k + 511) / 512) + 2

/-- Explicit closed-form offset for the k-step linear envelope. -/
def stepOffset (k : ℕ) : ℕ :=
  2 * ((2874 * (k + 2) + 511) / 512) + 2 * (6 * k + 30).log2 + 57

/-- Parametric k-step linear exponent unifying all finite-step induction branches. -/
def stepExponent (k n : ℕ) : ℕ := stepSlopeNum k * n / k + stepOffset k

theorem stepSlopeNum_16 : (stepSlopeNum 16 : ℚ) / 16 = 91 / 8 := by norm_num [stepSlopeNum]

theorem stepSlopeNum_32 : (stepSlopeNum 32 : ℚ) / 32 = 181 / 16 := by norm_num [stepSlopeNum]

theorem stepSlopeNum_64 : (stepSlopeNum 64 : ℚ) / 64 = 361 / 32 := by norm_num [stepSlopeNum]

theorem stepSlopeNum_128 : (stepSlopeNum 128 : ℚ) / 128 = 45 / 4 := by norm_num [stepSlopeNum]

/-- Direct logarithmic factor bound without finite-step induction or case-splitting. -/
theorem factor_le (n : ℕ) :
    factor (depth n) ≤ 50 * 2 ^ (sublinearExponent n - 2 * depth n) := by
  set l := depth n with hl_def
  have hsub : sublinearExponent n - 2 * l = ((l + 18) * (l + 3)).log2 + 55 := by
    unfold sublinearExponent; rw [← hl_def]; omega
  rw [hsub]
  have hconst : 101 * 211815584 * 4000 * 8192 ≤ 50 * 2 ^ 54 := by decide
  have hlog : (l + 18) * (l + 3) ≤ 2 ^ (((l + 18) * (l + 3)).log2 + 1) :=
    Nat.lt_log2_self.le
  calc factor l
      = (101 * 211815584 * 4000 * 8192) * ((l + 18) * (l + 3)) := by unfold factor; ring
    _ ≤ (50 * 2 ^ 54) * 2 ^ (((l + 18) * (l + 3)).log2 + 1) := Nat.mul_le_mul hconst hlog
    _ = 50 * 2 ^ (((l + 18) * (l + 3)).log2 + 55) := by
        rw [mul_assoc, ← pow_add]
        congr 2; omega

theorem power_le (n : ℕ) :
    (depth n + 18) * (2 * 2 ^ depth n + 7) *
      (211815584 * (25 * (160 * (8192 * (depth n + 3))) * (2 ^ depth n + 1))) ≤
        2 ^ sublinearExponent n := by
  set l := depth n
  have hl : 9 ≤ l := by unfold l depth; omega
  have he : 2 * l ≤ sublinearExponent n := by unfold sublinearExponent l; omega
  have m_le : 512 ≤ 2 ^ l := Nat.pow_le_pow_right (n := 2) two_pos hl
  have product : 50 * ((2 * 2 ^ l + 7) * (2 ^ l + 1)) ≤ 101 * (2 ^ l) ^ 2 := by
    nlinarith [Nat.mul_le_mul_left (2 ^ l) m_le]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 50 by decide)
  calc _ = (211815584 * 4000 * 8192 * (l + 18) * (l + 3)) *
              (50 * ((2 * 2 ^ l + 7) * (2 ^ l + 1))) := by ring
    _ ≤ (211815584 * 4000 * 8192 * (l + 18) * (l + 3)) *
              (101 * (2 ^ l) ^ 2) := Nat.mul_le_mul_left _ product
    _ = factor l * 2 ^ (2 * l) := by unfold factor; rw [pow_mul' 2 2 l]; ring
    _ ≤ 50 * 2 ^ (sublinearExponent n - 2 * l) * 2 ^ (2 * l) :=
          Nat.mul_le_mul_right _ (factor_le n)
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]

theorem threshold (n : ℕ) : (formBounds (depth n)).threshold ℚ ≤ 2 ^ 2 ^ sublinearExponent n := by
  let l := depth n
  have hl : 9 ≤ l := by unfold l depth; omega
  have bound_le : (formBounds l).bound ≤ 2 ^ (l + 18) := by
    change 64 * (8192 * (l + 3) + 2 ^ l * 1 + (512 * (l + 3) + 2868)) ≤ _
    have h : 2 ^ l = 4 * 2 ^ (l - 2) := by
      nth_rw 1 [show l = 2 + (l - 2) by omega, pow_add]
      rfl
    have u := (l - 2).lt_two_pow_self
    rw [pow_add]
    omega
  let a := 2 * 2 ^ l + 7
  let b := 211815584 * (((2 + 3) ^ 2) * (160 * (8192 * (l + 3) * 1)) * (2 ^ l + 1))
  have small : ((formBounds l).bound ^ a) ^ b ≤ 2 ^ 2 ^ sublinearExponent n := by
    grw [bound_le, ← pow_mul, ← pow_mul, ← mul_assoc]
    apply Nat.pow_le_pow_right two_pos
    simp only [a, b, mul_one, show (2 + 3 : ℕ) ^ 2 = 25 by decide]
    exact power_le n
  simp only [FormBounds.threshold, Module.finrank_self, Nat.cast_one, log_one, add_zero, one_pow,
    mul_one]
  have h := Nat.cast_le (α := ℝ) |>.mpr small
  rw [Nat.cast_pow, Nat.cast_pow (m := 2), Nat.cast_ofNat] at h
  exact h

theorem rational_height (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ sublinearExponent t := by
  have hl : 9 ≤ depth t := by unfold depth; omega
  have le_D : (2874 * (1 * (t + 1) + 1) : ℝ) ≤ 512 * (depth t + 3) := by
    unfold depth
    exact_mod_cast (by omega : 2874 * (1 * (t + 1) + 1) ≤
      512 * ((2874 * (t + 2) + 511) / 512 - 3 + 3))
  exact le_of_mul_sub_le t one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_D
    fun large _ ↦ by simpa only [one_mul] using
      (excess hl hx₀ hx₁ ((threshold t).trans large)).le

theorem log_le_of_add_eq (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    log c ≤ (1 + 1 / (n + 1)) * log (radical (a * b * c) : ℕ) +
      2 ^ 2 ^ sublinearExponent n := by
  have hc : 0 < c := by omega
  have coprime_sum : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  let x : ℚ := (a : ℤ) / (c : ℤ)
  have den_eq : (x.den : ℤ) = c := Rat.den_div_eq_of_coprime (mod_cast hc) coprime_sum
  have hx₀ : x ≠ 0 := by positivity
  have hx₁ : x ≠ 1 := ((div_lt_one (mod_cast hc)).2 (mod_cast by omega)).ne
  have height_le : log c ≤ absLogHeight₁ x := by
    grw [← Rat.cast_id x, absLogHeight₁_ratCast, ← le_max_right, Int.ofNat_inj.1 den_eq]
  have radical_le : logRadical x ≤ log (radical (a * b * c) : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v meets =>
      (dvd_radical_iff_of_irreducible v.prime_p (by positivity)).2 ?_
    by_contra not_dvd
    simp only [v.prime_p.dvd_mul, not_or, ← v.valuation_natCast_eq_one_iff] at not_dvd
    have sub_one_eq : x - 1 = -b / c := by simp [x, ← add_eq, field]
    rw [Set.mem_ofPred_eq, sub_one_eq] at meets
    simp [x, not_dvd] at meets
  grw [height_le, ← radical_le]
  exact rational_height n x hx₀ hx₁

/-- Sublinear-overhead rational abc inequality achieving asymptotic slope 1437/128. -/
theorem sublinear_abc_explicit (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ sublinearExponent n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← log_le_log_iff hc (by positivity), log_mul (exp_ne_zero _) (by positivity), log_exp,
    log_rpow (by positivity), add_comm]
  exact log_le_of_add_eq n ha hb coprime add_eq

/-- Elementary domination of the sublinear exponent by EVERY k-step linear envelope (k >= 1). -/
theorem sublinearExponent_le_stepExponent {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    sublinearExponent n ≤ stepExponent k n := by
  set q := n / k
  set r := n % k
  have hdiv : n = k * q + r := (Nat.div_add_mod n k).symm
  have hr : r < k := Nat.mod_lt n (by omega)
  have hdepth : depth n ≤ q * ((2874 * k + 511) / 512) + (2874 * (k + 2) + 511) / 512 := by
    unfold depth
    have hk1 : 2874 * k ≤ 512 * ((2874 * k + 511) / 512) := by omega
    have hq1 : q * (2874 * k) ≤ 512 * (q * ((2874 * k + 511) / 512)) := by
      have := Nat.mul_le_mul_left q hk1
      linarith
    have hn1 : 2874 * (n + 2) + 511 ≤ q * (2874 * k) + (2874 * (k + 2) + 511) := by
      rw [hdiv]; nlinarith
    have hmul : 2874 * (n + 2) + 511 ≤
        512 * (q * ((2874 * k + 511) / 512)) + (2874 * (k + 2) + 511) :=
      hn1.trans (Nat.add_le_add_right hq1 _)
    have hdiv_le : (2874 * (n + 2) + 511) / 512 ≤
        (512 * (q * ((2874 * k + 511) / 512)) + (2874 * (k + 2) + 511)) / 512 :=
      Nat.div_le_div_right hmul
    rw [Nat.mul_add_div (by decide : 0 < 512)] at hdiv_le
    exact (Nat.sub_le _ 3).trans hdiv_le
  have hlin : depth n + 18 ≤ (q + 1) * (6 * k + 30) := by
    have hd6 : depth n ≤ 6 * n + 12 := by unfold depth; omega
    have hnk : n ≤ (q + 1) * k := by rw [hdiv]; nlinarith
    nlinarith
  have hpow : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  have hprod_lt : (depth n + 18) * (depth n + 3) < 2 ^ (2 * q + 2 * (6 * k + 30).log2 + 2) := by
    have hlt1 : depth n + 18 < 2 ^ (q + (6 * k + 30).log2 + 1) := by
      calc depth n + 18
          ≤ (q + 1) * (6 * k + 30) := hlin
        _ ≤ 2 ^ q * (6 * k + 30) := Nat.mul_le_mul_right _ hpow
        _ < 2 ^ q * 2 ^ ((6 * k + 30).log2 + 1) :=
            Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity)
        _ = 2 ^ (q + (6 * k + 30).log2 + 1) := by rw [← pow_add, add_assoc]
    have hlt2 : depth n + 3 < 2 ^ (q + (6 * k + 30).log2 + 1) := lt_of_le_of_lt (by omega) hlt1
    calc (depth n + 18) * (depth n + 3)
        < 2 ^ (q + (6 * k + 30).log2 + 1) * 2 ^ (q + (6 * k + 30).log2 + 1) :=
          Nat.mul_lt_mul'' hlt1 hlt2
      _ = 2 ^ (2 * q + 2 * (6 * k + 30).log2 + 2) := by rw [← pow_add]; congr 1; omega
  have hlog : ((depth n + 18) * (depth n + 3)).log2 ≤ 2 * q + 2 * (6 * k + 30).log2 + 2 := by
    by_contra! h
    have hge : 2 ^ (2 * q + 2 * (6 * k + 30).log2 + 2) ≤ (depth n + 18) * (depth n + 3) := by
      have hne : (depth n + 18) * (depth n + 3) ≠ 0 := by positivity
      exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.log2_self_le hne)
    omega
  have hqmul : stepSlopeNum k * q ≤ stepSlopeNum k * n / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [hdiv]; nlinarith)
  unfold sublinearExponent stepExponent stepSlopeNum stepOffset at *
  nlinarith

/-- Universal parametric arbitrary-step rational abc theorem for EVERY step k >= 1.
Unifies S1Rational (k=16, slope 91/8) and S6RationalTighter (k=32, slope 181/16). -/
theorem parametric_step_abc_explicit (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ stepExponent k n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  refine (sublinear_abc_explicit n ha hb coprime add_eq).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hle : 2 ^ 2 ^ sublinearExponent n ≤ 2 ^ 2 ^ stepExponent k n :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (sublinearExponent_le_stepExponent hk n))
  have h := (Nat.cast_le (α := ℝ)).mpr hle
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact asymptotic limit of the k-step slope sequence: lim_{k -> infty} stepSlopeNum k / k = 1437/128. -/
theorem tendsto_stepSlope :
    Tendsto (fun k : ℕ ↦ (stepSlopeNum k : ℝ) / k) atTop (nhds (1437 / 128 : ℝ)) := by
  have hlo : ∀ᶠ k : ℕ in atTop, (1437 / 128 : ℝ) ≤ (stepSlopeNum k : ℝ) / k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ hk']
    have hnat : 1437 * k ≤ 128 * stepSlopeNum k := by unfold stepSlopeNum; omega
    have hreal : (1437 : ℝ) * k ≤ 128 * (stepSlopeNum k : ℝ) := by exact_mod_cast hnat
    linarith
  have hhi : ∀ᶠ k : ℕ in atTop, (stepSlopeNum k : ℝ) / k ≤ 1437 / 128 + 4 / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hnat : 128 * stepSlopeNum k ≤ 1437 * k + 512 := by unfold stepSlopeNum; omega
    have hreal : (128 : ℝ) * (stepSlopeNum k : ℝ) ≤ 1437 * k + 512 := by exact_mod_cast hnat
    rw [div_le_iff₀ hk']
    have hdiv : (1437 / 128 + 4 / (k : ℝ)) * k = (1437 / 128) * k + 4 := by field_simp
    rw [hdiv]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ hlo hhi
  have h0 : Tendsto (fun k : ℕ ↦ (4 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add h0

/-- For every ε > 0, the rational abc inequality holds with slope 1437/128 + ε. -/
theorem abc_slope_1437_128_add_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ (n : ℕ) {a b c : ℕ}, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ exp (2 ^ 2 ^ (Nat.floor ((1437 / 128 + ε) * n) + C)) *
        (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  obtain ⟨k, hk1, hk_lt⟩ : ∃ k : ℕ, 1 ≤ k ∧ (stepSlopeNum k : ℝ) / k < 1437 / 128 + ε := by
    have hev := (tendsto_stepSlope.eventually (gt_mem_nhds (by linarith : (1437 / 128 : ℝ) < 1437 / 128 + ε))).and
      (eventually_ge_atTop 1)
    obtain ⟨k, hlt, hk1⟩ := hev.exists
    exact ⟨k, hk1, hlt⟩
  refine ⟨stepOffset k, fun n a b c ha hb cop add_eq ↦ ?_⟩
  refine (parametric_step_abc_explicit k hk1 n ha hb cop add_eq).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  have hdiv_le : stepSlopeNum k * n / k ≤ Nat.floor ((1437 / 128 + ε) * n) := by
    apply Nat.le_floor
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 : ((stepSlopeNum k * n / k : ℕ) : ℝ) ≤ (stepSlopeNum k : ℝ) * n / k := by
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast Nat.div_mul_le_self (stepSlopeNum k * n) k
    have h2 : (stepSlopeNum k : ℝ) * n / k ≤ (1437 / 128 + ε) * n := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hk_lt.le (Nat.cast_nonneg n)
    linarith
  have hle : 2 ^ 2 ^ stepExponent k n ≤ 2 ^ 2 ^ (Nat.floor ((1437 / 128 + ε) * n) + stepOffset k) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by unfold stepExponent; omega))
  have h := (Nat.cast_le (α := ℝ)).mpr hle
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Strict domination of the S1Rational (91/8) and S6RationalTighter (181/16) branches for all n >= 35. -/
theorem sublinear_beats_s1_and_s6 (n : ℕ) (hn : 35 ≤ n) :
    sublinearExponent n < min (23 * n / 2 + 82) (91 * n / 8 + 84) ∧
    sublinearExponent n < min (23 * n / 2 + 82) (181 * n / 16 + 362) := by
  have hlog : ((depth n + 18) * (depth n + 3)).log2 < 181 * n / 16 + 362 - (2 * depth n + 55) ∧
      ((depth n + 18) * (depth n + 3)).log2 < 91 * n / 8 + 84 - (2 * depth n + 55) ∧
      ((depth n + 18) * (depth n + 3)).log2 < 23 * n / 2 + 82 - (2 * depth n + 55) := by
    by_cases hsmall : n < 64
    · interval_cases n <;> decide
    · have hlt : (depth n + 18) * (depth n + 3) < 2 ^ (2 * (n / 64) + 18) := by
        have h1 : depth n + 18 ≤ 6 * n + 30 := by unfold depth; omega
        have h2 : (depth n + 18) * (depth n + 3) ≤ (6 * n + 30) * (6 * n + 30) :=
          Nat.mul_le_mul h1 (by omega)
        have hq : n / 64 + 1 ≤ 2 ^ (n / 64) := Nat.lt_two_pow_self
        have hlin : 6 * n + 30 < 512 * 2 ^ (n / 64) := by
          have : 6 * n + 30 < 512 * (n / 64 + 1) := by omega
          nlinarith
        calc (depth n + 18) * (depth n + 3)
            ≤ (6 * n + 30) * (6 * n + 30) := h2
          _ < (512 * 2 ^ (n / 64)) * (512 * 2 ^ (n / 64)) := Nat.mul_lt_mul'' hlin hlin
          _ = 2 ^ (2 * (n / 64) + 18) := by
              rw [show 512 = 2 ^ 9 by decide]
              ring_nf
      have hlog_le : ((depth n + 18) * (depth n + 3)).log2 < 2 * (n / 64) + 18 := by
        by_contra! h
        have hge : 2 ^ (2 * (n / 64) + 18) ≤ (depth n + 18) * (depth n + 3) :=
          (Nat.pow_le_pow_right two_pos h).trans (Nat.log2_self_le (by positivity))
        omega
      unfold depth at *
      omega
  unfold sublinearExponent
  omega

/-- Negative control (sharpness of finite-step gap): for every k >= 1, stepSlopeNum k / k is
strictly greater than 1437/128 (no finite induction step attains the infimum 1437/128). -/
theorem finite_step_strictly_above_infimum (k : ℕ) (hk : 1 ≤ k) :
    (1437 / 128 : ℚ) < (stepSlopeNum k : ℚ) / k := by
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [lt_div_iff₀ hk']
  have hnat : 1437 * k < 128 * stepSlopeNum k := by unfold stepSlopeNum; omega
  have hq : (1437 : ℚ) * k < 128 * (stepSlopeNum k : ℚ) := by exact_mod_cast hnat
  linarith

#print axioms factor_le
#print axioms power_le
#print axioms threshold
#print axioms rational_height
#print axioms log_le_of_add_eq
#print axioms sublinear_abc_explicit
#print axioms sublinearExponent_le_stepExponent
#print axioms parametric_step_abc_explicit
#print axioms tendsto_stepSlope
#print axioms abc_slope_1437_128_add_eps
#print axioms sublinear_beats_s1_and_s6
#print axioms finite_step_strictly_above_infimum

end ParametricRationalAbc
