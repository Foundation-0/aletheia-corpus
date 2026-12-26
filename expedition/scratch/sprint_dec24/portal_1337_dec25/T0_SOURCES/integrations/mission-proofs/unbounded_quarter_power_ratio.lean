-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeLiTinyGrowth.Proof_unbounded_quarter_power_ratio.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 and Claude Opus 5.5 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeLiTinyGrowth

open Prove2MeLiTinyGrowth

open scoped BigOperators

namespace Prove2MeLiTinyGrowth.Proof_unbounded_quarter_power_ratio

/-- Taylor coefficient `c_n` of `F = log G` at `0`. -/
noncomputable def Prove2MeLiTinyGrowth.coef (n : ℕ) : ℂ :=
  iteratedDeriv n (fun z => Complex.log (analyticFactor z)) 0 / (n.factorial : ℂ)

/-- `F(r e^{iθ})` as a power series. -/
noncomputable def Prove2MeLiTinyGrowth.Fr (r θ : ℝ) : ℂ :=
  ∑' n : ℕ, coef n * (r : ℂ) ^ n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)

/-- Squared `L²` translation modulus of `θ ↦ F(r e^{iθ})`. -/
noncomputable def Prove2MeLiTinyGrowth.transMod (r h : ℝ) : ℝ :=
  ∫ θ in (-Real.pi)..Real.pi, ‖Fr r (θ + h) - Fr r θ‖ ^ 2

theorem Prove2MeLiTinyGrowth.tiny_eq_coef (n : ℕ) : tiny n = (n : ℂ) * coef n := by
  unfold tiny coef
  ring

theorem Prove2MeLiTinyGrowth.int_exp (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hc
    simp_rw [show ∀ θ : ℝ, (m : ℂ) * (θ : ℂ) * Complex.I = (m : ℂ) * Complex.I * θ from
      fun θ => by ring]
    rw [this]
    have h2 : Complex.exp ((m : ℂ) * Complex.I * (Real.pi : ℂ)) =
        Complex.exp ((m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      have := Complex.exp_int_mul_two_pi_mul_I m
      rw [show (m : ℂ) * Complex.I * (Real.pi : ℂ) = (m : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ)
        + (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add, this, mul_one]
    rw [h2, sub_self, zero_div]

theorem Prove2MeLiTinyGrowth.coeff_hasSum (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (k : ℤ) :
    HasSum (fun n : ℕ => a n * (if (n : ℤ) - k = 0 then (2 * Real.pi : ℂ) else 0))
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((-k : ℂ) * (θ : ℂ) * Complex.I) *
        ∑' n : ℕ, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) := by
  have hnormexp : ∀ (m : ℂ) (x : ℝ), m.im = 0 → ‖Complex.exp (m * (x : ℂ) * Complex.I)‖ = 1 := by
    intro m x hm
    rw [show m * (x : ℂ) * Complex.I = ((m.re * x : ℝ) : ℂ) * Complex.I by
      apply Complex.ext <;> simp [hm]]
    exact Complex.norm_exp_ofReal_mul_I _
  have key : ∀ n : ℕ, (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((-k : ℂ) * (θ : ℂ) * Complex.I) *
      (a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))) =
      a n * (if (n : ℤ) - k = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro n
    rw [← int_exp ((n : ℤ) - k), ← intervalIntegral.integral_const_mul]
    congr 1
    funext θ
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp_rw [← key]
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => ‖a n‖)
  · intro n
    apply Continuous.aestronglyMeasurable
    fun_prop
  · intro n
    refine Filter.Eventually.of_forall (fun θ _ => ?_)
    rw [norm_mul, norm_mul, hnormexp _ _ (by simp), hnormexp _ _ (by simp)]
    simp
  · exact Filter.Eventually.of_forall (fun θ _ => ha)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun θ _ => ?_)
    apply HasSum.mul_left
    apply Summable.hasSum
    refine Summable.of_norm_bounded ha (fun n => ?_)
    rw [norm_mul, hnormexp _ _ (by simp), mul_one]

theorem Prove2MeLiTinyGrowth.coeff_val (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (k : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp ((-k : ℂ) * (θ : ℂ) * Complex.I) *
        ∑' n : ℕ, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) =
      if 0 ≤ k then a k.toNat * (2 * Real.pi : ℂ) else 0 := by
  have H := coeff_hasSum a ha k
  split_ifs with hk
  · have H2 := hasSum_single (f := fun n : ℕ => a n * (if (n : ℤ) - k = 0 then
      (2 * Real.pi : ℂ) else 0)) k.toNat (fun n hn => by
        have : (n : ℤ) - k ≠ 0 := by omega
        simp [this])
    rw [H.unique H2]
    simp
    omega
  · have H2 : HasSum (fun n : ℕ => a n * (if (n : ℤ) - k = 0 then
      (2 * Real.pi : ℂ) else 0)) 0 := by
      convert hasSum_zero with n
      have : (n : ℤ) - k ≠ 0 := by omega
      simp [this]
    exact H.unique H2

/-- Parseval for an absolutely summable one-sided trigonometric series. -/
theorem Prove2MeLiTinyGrowth.parseval_series (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    ∫ θ in (-Real.pi)..Real.pi,
        ‖∑' n : ℕ, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 =
      2 * Real.pi * ∑' n : ℕ, ‖a n‖ ^ 2 := by
  set g : ℝ → ℂ := fun θ => ∑' n : ℕ, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) with hg
  have hnormexp : ∀ (n : ℕ) (x : ℝ), ‖Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
    intro n x
    rw [show (n : ℂ) * (x : ℂ) * Complex.I = ((n * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hbd : ∀ (n : ℕ) (x : ℝ), ‖a n * Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I)‖ ≤ ‖a n‖ := by
    intro n x; rw [norm_mul, hnormexp, mul_one]
  have hcont : Continuous g := continuous_tsum (fun n => by fun_prop) ha hbd
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hmem : MeasureTheory.MemLp g 2
      (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    refine MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable (∑' n, ‖a n‖)
      (Filter.Eventually.of_forall (fun θ => ?_))
    have hsn := ha.of_nonneg_of_le (fun _ => norm_nonneg _) (hbd · θ)
    exact (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum (hbd · θ) hsn ha)
  have HP := hasSum_sq_fourierCoeffOn hab hmem
  have hcoef : ∀ k : ℤ, fourierCoeffOn hab g k =
      if 0 ≤ k then a k.toNat else 0 := by
    intro k
    rw [fourierCoeffOn_eq_integral]
    have : ∀ θ : ℝ, (fourier (-k) (θ : AddCircle (Real.pi - -Real.pi))) • g θ =
        Complex.exp ((-k : ℂ) * (θ : ℂ) * Complex.I) * g θ := by
      intro θ
      rw [fourier_coe_apply, smul_eq_mul]
      congr 2
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring
    simp_rw [this]
    rw [coeff_val a ha k]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    split_ifs
    · rw [Complex.real_smul]; push_cast; field_simp; ring
    · simp
  have HP2 : HasSum (fun n : ℕ => ‖a n‖ ^ 2)
      ((Real.pi - -Real.pi)⁻¹ • ∫ (x : ℝ) in -Real.pi..Real.pi, ‖g x‖ ^ 2) := by
    rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff] at HP
    · convert HP using 1
      funext n
      simp [hcoef]
    · intro k hk
      have : ¬ 0 ≤ k := by
        intro h0; exact hk ⟨k.toNat, by simp [h0]⟩
      simp [hcoef, this]
  rw [HP2.tsum_eq, smul_eq_mul]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem Prove2MeLiTinyGrowth.rpow_m32 (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(3 : ℝ) / 2) = 1 / (n * Real.sqrt n) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (-(3 : ℝ) / 2) = -(1 + 1/2) by norm_num, Real.rpow_neg hpos.le,
    Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

theorem Prove2MeLiTinyGrowth.tele_ineq (x : ℝ) (hx : 2 ≤ x) :
    1 / (x * Real.sqrt x) ≤ 2 * (1 / Real.sqrt (x - 1) - 1 / Real.sqrt x) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ x by linarith)
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ x - 1 by linarith)
  set s := Real.sqrt x
  set t := Real.sqrt (x - 1)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hts : t ≤ s := Real.sqrt_le_sqrt (by linarith)
  rw [← hs]
  rw [div_le_iff₀ (by positivity)]
  have : 2 * (1 / t - 1 / s) = 2 * (s - t) / (s * t) := by field_simp
  rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h1 : (s - t) * (s + t) = 1 := by nlinarith
  nlinarith [mul_pos hs0 ht0, mul_le_mul_of_nonneg_left hts hs0.le]

theorem Prove2MeLiTinyGrowth.exp_sub_one_bd (n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖ ≤ 2 ∧
    ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖ ≤ n * h := by
  have e : (n : ℂ) * (h : ℂ) * Complex.I = Complex.I * ((n * h : ℝ) : ℂ) := by push_cast; ring
  rw [e]
  constructor
  · calc _ ≤ ‖Complex.exp (Complex.I * ((n * h : ℝ) : ℂ))‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]; norm_num
  · have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := n * h)
    rwa [Real.norm_of_nonneg (by positivity)] at this

/-- `|e^{ix}-1|² ≤ min(4, x²)`-type sum estimate (26). -/
theorem Prove2MeLiTinyGrowth.sum_bound (B : ℝ) (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n)
    (hb : ∀ n : ℕ, 1 ≤ n → b n ≤ B * (n : ℝ) ^ (-(3 : ℝ) / 2)) (h : ℝ) (hh : 0 < h)
    (hh2 : h < 1 / 2) (hs : Summable b) :
    ∑' n : ℕ, b n * ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖ ^ 2 ≤
      20 * |B| * Real.sqrt h := by
  set e : ℕ → ℝ := fun n => b n * ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖ ^ 2 with he
  have he0 : ∀ i, 0 ≤ e i := fun i => mul_nonneg (hb0 i) (by positivity)
  have hes : Summable e := by
    refine Summable.of_nonneg_of_le he0 (fun i => ?_) (hs.mul_left 4)
    have := (exp_sub_one_bd i h hh.le).1
    have h0 := norm_nonneg (Complex.exp ((i : ℂ) * (h : ℂ) * Complex.I) - 1)
    have : ‖Complex.exp ((i : ℂ) * (h : ℂ) * Complex.I) - 1‖ ^ 2 ≤ 4 := by nlinarith
    calc e i ≤ b i * 4 := mul_le_mul_of_nonneg_left this (hb0 i)
      _ = 4 * b i := by ring
  have hbB : ∀ i : ℕ, 1 ≤ i → b i ≤ |B| * (1 / (i * Real.sqrt i)) := by
    intro i hi
    rw [← rpow_m32 i hi]
    exact (hb i hi).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
  set M : ℕ := ⌊1 / h⌋₊ with hMdef
  have hM1 : (M : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
  have hM2 : 1 / h < M + 1 := Nat.lt_floor_add_one _
  have h1h : 2 < 1 / h := by rw [lt_div_iff₀ hh]; linarith
  have hM2' : 2 ≤ M := by
    have : (1 : ℝ) < M := by linarith
    have : 1 < M := by exact_mod_cast this
    omega
  have hsh := Real.sq_sqrt hh.le
  have hsh0 : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  -- head terms
  have hhead : ∀ i, i ≤ M → e i ≤ |B| * h * Real.sqrt h := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · simp [he]; positivity
    · have hip : (0 : ℝ) < i := by exact_mod_cast hi1
      have hsi0 : 0 < Real.sqrt i := Real.sqrt_pos.mpr hip
      have hex := (exp_sub_one_bd i h hh.le).2
      have h0 := norm_nonneg (Complex.exp ((i : ℂ) * (h : ℂ) * Complex.I) - 1)
      have hsq : ‖Complex.exp ((i : ℂ) * (h : ℂ) * Complex.I) - 1‖ ^ 2 ≤ (i * h) ^ 2 := by
        exact pow_le_pow_left₀ h0 hex 2
      have hbi := hbB i hi1
      have hiM : (i : ℝ) ≤ 1 / h := le_trans (by exact_mod_cast hi) hM1
      have hih : Real.sqrt i * Real.sqrt h ≤ 1 := by
        rw [← Real.sqrt_mul hip.le]
        rw [Real.sqrt_le_one]
        rw [le_div_iff₀ hh] at hiM; linarith
      calc e i ≤ b i * (i * h) ^ 2 := mul_le_mul_of_nonneg_left hsq (hb0 i)
        _ ≤ |B| * (1 / (i * Real.sqrt i)) * (i * h) ^ 2 :=
            mul_le_mul_of_nonneg_right hbi (by positivity)
        _ = |B| * h * (Real.sqrt i * Real.sqrt h) * Real.sqrt h := by
            field_simp
            rw [Real.sq_sqrt hip.le, Real.sq_sqrt hh.le]
        _ ≤ |B| * h * 1 * Real.sqrt h := by gcongr
        _ = |B| * h * Real.sqrt h := by ring
  have hheadsum : ∑ i ∈ Finset.range (M + 1), e i ≤ 2 * |B| * Real.sqrt h := by
    have := Finset.sum_le_card_nsmul (Finset.range (M + 1)) e (|B| * h * Real.sqrt h)
      (fun i hi => hhead i (by simp at hi; omega))
    rw [Finset.card_range, nsmul_eq_mul] at this
    refine this.trans ?_
    push_cast
    have hMh : ((M : ℝ) + 1) * h ≤ 2 := by
      rw [le_div_iff₀ hh] at hM1; nlinarith
    have hB0 : 0 ≤ |B| := abs_nonneg B
    nlinarith [mul_nonneg hB0 hsh0.le]
  -- tail terms
  have htail : ∀ i : ℕ, M + 1 ≤ i →
      e i ≤ 8 * |B| * (1 / Real.sqrt ((i : ℝ) - 1) - 1 / Real.sqrt i) := by
    intro i hi
    have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    have hbi := hbB i (by omega)
    have := (exp_sub_one_bd i h hh.le).1
    have h0 := norm_nonneg (Complex.exp ((i : ℂ) * (h : ℂ) * Complex.I) - 1)
    have h4 : ‖Complex.exp ((i : ℂ) * (h : ℂ) * Complex.I) - 1‖ ^ 2 ≤ 4 := by nlinarith
    have ht := tele_ineq i hi2
    have hB0 : 0 ≤ |B| := abs_nonneg B
    calc e i ≤ b i * 4 := mul_le_mul_of_nonneg_left h4 (hb0 i)
      _ ≤ |B| * (1 / (i * Real.sqrt i)) * 4 := by gcongr
      _ ≤ |B| * (2 * (1 / Real.sqrt ((i : ℝ) - 1) - 1 / Real.sqrt i)) * 4 := by gcongr
      _ = _ := by ring
  have hind : ∀ m : ℕ, M + 1 ≤ m → ∑ i ∈ Finset.range m, e i ≤
      2 * |B| * Real.sqrt h + 8 * |B| * (1 / Real.sqrt M - 1 / Real.sqrt ((m : ℝ) - 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => push_cast; simp only [add_sub_cancel_right, sub_self, mul_zero, add_zero]; exact hheadsum
    | succ m hm ih =>
      rw [Finset.sum_range_succ]
      have := htail m hm
      push_cast
      simp only [add_sub_cancel_right]
      linarith
  have hfinal : 1 / Real.sqrt M ≤ 3 / 2 * Real.sqrt h := by
    have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hsM := Real.sq_sqrt hMp.le
    have hsM0 : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMp
    rw [div_le_iff₀ hsM0]
    have hMh : 1 / 2 ≤ (M : ℝ) * h := by
      have : 1 < ((M : ℝ) + 1) * h := by rw [div_lt_iff₀ hh] at hM2; linarith
      nlinarith
    nlinarith [mul_pos hsM0 hsh0, sq_nonneg (Real.sqrt M * Real.sqrt h - 1)]
  refine hes.tsum_le_of_sum_range_le (fun m => ?_)
  have hB0 : 0 ≤ |B| := abs_nonneg B
  have hmono : ∑ i ∈ Finset.range m, e i ≤ ∑ i ∈ Finset.range (max m (M + 1)), e i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_left _ _))
      (fun i _ _ => he0 i)
  refine hmono.trans ((hind _ (le_max_right _ _)).trans ?_)
  have : 0 ≤ 1 / Real.sqrt (((max m (M + 1) : ℕ) : ℝ) - 1) := by positivity
  nlinarith

/-- Section 4 (Parseval, (25)-(26)): coefficient bound gives `M_r(h) ≪ A² √h`,
uniformly in `r < 1`. -/
theorem Prove2MeLiTinyGrowth.transMod_upper (A : ℝ)
    (hA : ∀ n : ℕ, 1 ≤ n → ‖coef n‖ ≤ A * (n : ℝ) ^ (-(3 : ℝ) / 4)) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ h : ℝ, 0 < h → h < 1 / 2 →
      transMod r h ≤ K * Real.sqrt h := by
  refine ⟨2 * Real.pi * (20 * |A ^ 2|), ?_⟩
  intro r hr0 hr1 h hh hh2
  -- uniform bound on coefficients
  set D : ℝ := max |A| ‖coef 0‖ with hD
  have hcD : ∀ n, ‖coef n‖ ≤ D := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_max_right _ _
    · have h1 := hA n hn
      have h2 : (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
      have h3 : 0 ≤ (n : ℝ) ^ (-(3 : ℝ) / 4) := by positivity
      have : A * (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ |A| := by
        calc A * (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ |A| * (n : ℝ) ^ (-(3 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right (le_abs_self A) h3
          _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg A)
          _ = |A| := mul_one _
      exact (h1.trans this).trans (le_max_left _ _)
  have hgeo : Summable (fun n : ℕ => D * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left D
  have hnormexp : ∀ (n : ℕ) (x : ℝ), ‖Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
    intro n x
    rw [show (n : ℂ) * (x : ℂ) * Complex.I = ((n * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsumm : ∀ x : ℝ, Summable (fun n : ℕ =>
      coef n * (r : ℂ) ^ n * Complex.exp ((n : ℂ) * (x : ℂ) * Complex.I)) := by
    intro x
    refine Summable.of_norm_bounded hgeo (fun n => ?_)
    rw [norm_mul, norm_mul, hnormexp, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0,
      mul_one]
    exact mul_le_mul_of_nonneg_right (hcD n) (pow_nonneg hr0 n)
  set a : ℕ → ℂ := fun n =>
    coef n * (r : ℂ) ^ n * (Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1) with ha
  have hdiff : ∀ θ : ℝ, Fr r (θ + h) - Fr r θ =
      ∑' n : ℕ, a n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    intro θ
    unfold Fr
    rw [← (hsumm (θ + h)).tsum_sub (hsumm θ)]
    congr 1
    funext n
    rw [ha]
    simp only
    rw [show (n : ℂ) * ((θ + h : ℝ) : ℂ) * Complex.I =
      (n : ℂ) * (θ : ℂ) * Complex.I + (n : ℂ) * (h : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    ring
  have hasumm : Summable (fun n => ‖a n‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hgeo.mul_left 2)
    rw [ha]
    simp only
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    have : ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc _ ≤ ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnormexp]; norm_num
    have h1 := hcD n
    have h2 : 0 ≤ r ^ n := pow_nonneg hr0 n
    have h3 : 0 ≤ ‖coef n‖ := norm_nonneg _
    have h4 : 0 ≤ ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖ := norm_nonneg _
    calc ‖coef n‖ * r ^ n * ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖
        ≤ D * r ^ n * 2 := by gcongr
      _ = 2 * (D * r ^ n) := by ring
  unfold transMod
  simp_rw [hdiff]
  rw [parseval_series a hasumm]
  -- now bound the sum
  set b : ℕ → ℝ := fun n => ‖coef n‖ ^ 2 * (r ^ n) ^ 2 with hbdef
  have hb0 : ∀ n, 0 ≤ b n := fun n => by positivity
  have hbB : ∀ n : ℕ, 1 ≤ n → b n ≤ A ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    intro n hn
    have h1 := hA n hn
    have h0 : 0 ≤ ‖coef n‖ := norm_nonneg _
    have hsq : ‖coef n‖ ^ 2 ≤ A ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
      have : (A * (n : ℝ) ^ (-(3 : ℝ) / 4)) ^ 2 = A ^ 2 * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(3 : ℝ) / 4)) 2,
          ← Real.rpow_mul (by positivity)]
        norm_num
      rw [← this]
      exact pow_le_pow_left₀ h0 h1 2
    have hr2 : (r ^ n) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
      (pow_le_one₀ hr0 hr1.le)
    calc b n = ‖coef n‖ ^ 2 * (r ^ n) ^ 2 := rfl
      _ ≤ ‖coef n‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hr2 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact hsq
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le hb0 (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) (by nlinarith : r ^ 2 < 1)).mul_left (D ^ 2))
    rw [hbdef]
    simp only
    rw [← pow_mul, mul_comm n 2, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hcD n) 2) (by positivity)
  have hSB := sum_bound (A ^ 2) b hb0 hbB h hh hh2 hbs
  have heq : (fun n => ‖a n‖ ^ 2) = fun n =>
      b n * ‖Complex.exp ((n : ℂ) * (h : ℂ) * Complex.I) - 1‖ ^ 2 := by
    funext n
    rw [ha, hbdef]
    simp only
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    ring
  rw [heq]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- (L1a) `G = analyticFactor` is holomorphic on the unit disk (removable singularity at 0). -/
theorem Prove2MeLiTinyGrowth.analyticFactor_differentiableOn :
    DifferentiableOn ℂ analyticFactor (Metric.ball 0 1) := by
  have hball : Metric.ball (0:ℂ) 1 ∈ nhds (0:ℂ) := Metric.ball_mem_nhds 0 one_pos
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball]
  constructor
  · intro z hz
    obtain ⟨hz1, hz0⟩ := hz
    have hz0 : z ≠ 0 := hz0
    have hzn : ‖z‖ < 1 := by simpa using hz1
    have h1z : (1 : ℂ) - z ≠ 0 := by
      intro h
      have : z = 1 := by linear_combination -h
      rw [this] at hzn; simp at hzn
    have hs : (1 - z)⁻¹ ≠ 1 := by
      intro h
      apply hz0
      have := congrArg (·⁻¹) h
      simp at this
      exact this
    apply DifferentiableAt.differentiableWithinAt
    have hev : (fun w => (w / (1 - w)) * riemannZeta ((1 - w)⁻¹)) =ᶠ[nhds z] analyticFactor := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      simp [analyticFactor, hw]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
    apply DifferentiableAt.mul
    · exact (differentiableAt_id.div (by fun_prop) h1z)
    · exact (differentiableAt_riemannZeta hs).comp z
        ((differentiableAt_const _ |>.sub differentiableAt_id).inv h1z)
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hg : Filter.Tendsto (fun w : ℂ => (1 - w)⁻¹) (nhdsWithin 0 {0}ᶜ)
        (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Filter.Tendsto (fun w : ℂ => (1 - w)⁻¹) (nhds 0) (nhds 1) := by
          have h : ContinuousAt (fun w : ℂ => (1 - w)⁻¹) 0 :=
            (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
          have := h.tendsto
          simpa using this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        apply hw
        have h' : (1 - w)⁻¹ = 1 := h
        have := congrArg (·⁻¹) h'
        simp at this
        exact this
    have := riemannZeta_residue_one.comp hg
    have h0 : analyticFactor 0 = 1 := by simp [analyticFactor]
    rw [h0]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (show (0:ℂ) ≠ 1 by norm_num))] with w hw hw1
    have hw0 : w ≠ 0 := hw
    have hw1' : w ≠ 1 := hw1
    have h1w : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1')
    simp only [Function.comp, analyticFactor, if_neg hw0]
    congr 1
    field_simp
    ring

/-- (L1b) Near `0`, the coefficient series sums to `log G`. -/
theorem Prove2MeLiTinyGrowth.coef_series_near_zero : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ z ∈ Metric.ball (0:ℂ) ρ, analyticFactor z ∈ Complex.slitPlane ∧
    ∑' n : ℕ, coef n * z ^ n = Complex.log (analyticFactor z) := by
  have hd := analyticFactor_differentiableOn
  have hc : ContinuousAt analyticFactor 0 :=
    (hd.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have h0 : analyticFactor 0 = 1 := by simp [analyticFactor]
  have hmem : analyticFactor ⁻¹' Complex.slitPlane ∈ nhds (0:ℂ) := by
    apply hc.preimage_mem_nhds
    rw [h0]
    exact Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.slitPlane])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, ?_⟩
  have hsub1 : Metric.ball (0:ℂ) (min ε 1) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hsub2 : Metric.ball (0:ℂ) (min ε 1) ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hdiff : DifferentiableOn ℂ (fun z => Complex.log (analyticFactor z))
      (Metric.ball 0 (min ε 1)) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.clog
    · exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub1 hz))
    · exact hball (hsub2 hz)
  intro z hz
  refine ⟨hball (hsub2 hz), ?_⟩
  have := Complex.taylorSeries_eq_on_ball' hz hdiff
  rw [← this]
  congr 1
  funext n
  simp only [coef, sub_zero]
  ring

/-- (L1c) With bounded coefficients the series is analytic on the unit disk. -/
theorem Prove2MeLiTinyGrowth.coef_series_analytic (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) :
    AnalyticOnNhd ℂ (fun z => ∑' n : ℕ, coef n * z ^ n) (Metric.ball 0 1) := by
  set p := FormalMultilinearSeries.ofScalars ℂ coef with hp
  have hnorm : ∀ n, ‖p n‖ ≤ D := by
    intro n
    rw [hp, FormalMultilinearSeries.ofScalars_norm_eq_mul]
    have h1 := ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℂ) (n := n) (A := ℂ)
    simp only [norm_one, max_self] at h1
    calc ‖coef n‖ * _ ≤ ‖coef n‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ D := by rw [mul_one]; exact hD n
  have hrad : (1 : ENNReal) ≤ p.radius := by
    apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    apply p.le_radius_of_bound D
    intro n
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    calc ‖p n‖ * (r : ℝ) ^ n ≤ D * 1 := by
          apply mul_le_mul (hnorm n) (pow_le_one₀ r.2 hr1.le) (pow_nonneg r.2 n)
          exact (norm_nonneg _).trans (hnorm n)
      _ = D := mul_one D
  have hps := p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)
  intro z hz
  have hz' : z ∈ Metric.eball (0:ℂ) p.radius := by
    rw [Metric.mem_ball] at hz
    rw [Metric.mem_eball, edist_dist]
    exact lt_of_lt_of_le (by rw [ENNReal.ofReal_lt_one]; exact hz) hrad
  have := hps.analyticAt_of_mem hz'
  convert this using 1
  funext w
  have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) coef w
  rw [FormalMultilinearSeries.ofScalarsSum] at this
  rw [this]
  simp [smul_eq_mul]

/-- (L1d) eq. (8): `exp F = G` on the whole unit disk under bounded coefficients. -/
theorem Prove2MeLiTinyGrowth.exp_coef_series (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) :
    ∀ z ∈ Metric.ball (0:ℂ) 1, Complex.exp (∑' n : ℕ, coef n * z ^ n) = analyticFactor z := by
  have hP := coef_series_analytic D hD
  have hG : AnalyticOnNhd ℂ analyticFactor (Metric.ball 0 1) :=
    analyticFactor_differentiableOn.analyticOnNhd Metric.isOpen_ball
  have hEP : AnalyticOnNhd ℂ (fun z => Complex.exp (∑' n : ℕ, coef n * z ^ n))
      (Metric.ball 0 1) :=
    fun z hz => (hP z hz).cexp
  obtain ⟨ρ, hρ, hρ1, hnear⟩ := coef_series_near_zero
  have hev : (fun z => Complex.exp (∑' n : ℕ, coef n * z ^ n)) =ᶠ[nhds 0] analyticFactor := by
    filter_upwards [Metric.ball_mem_nhds 0 hρ] with z hz
    obtain ⟨hs, he⟩ := hnear z hz
    rw [he, Complex.exp_log (Complex.slitPlane_ne_zero hs)]
  intro z hz
  exact hEP.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball 0 1).isPreconnected
    (Metric.mem_ball_self one_pos) hev hz

/-- `Fr r θ = F(r e^{iθ})`. -/
theorem Prove2MeLiTinyGrowth.Fr_eq (r θ : ℝ) :
    Fr r θ = ∑' n : ℕ, coef n * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ n := by
  unfold Fr
  congr 1
  funext n
  rw [mul_pow, ← Complex.exp_nat_mul]
  ring_nf

/-- Section 1: bounded coefficients force `ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem Prove2MeLiTinyGrowth.zeta_ne_zero_of_bounded (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; exact riemannZeta_one_ne_zero
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  set z : ℂ := 1 - s⁻¹ with hz
  have hz0 : z ≠ 0 := by
    intro h; apply hs1
    have : s⁻¹ = 1 := by linear_combination -h
    simpa using congrArg (·⁻¹) this
  have h1z : 1 - z = s⁻¹ := by rw [hz]; ring
  have hzb : z ∈ Metric.ball (0:ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hz]
    have : (1 : ℂ) - s⁻¹ = (s - 1) / s := by field_simp
    rw [this, norm_div]
    rw [div_lt_one (norm_pos_iff.mpr hs0)]
    have h1 : ‖s - 1‖ ^ 2 < ‖s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1
  have he := exp_coef_series D hD z hzb
  have hne : analyticFactor z ≠ 0 := by rw [← he]; exact Complex.exp_ne_zero _
  simp only [analyticFactor, if_neg hz0, h1z, inv_inv] at hne
  exact right_ne_zero_of_mul hne

/-- eq. (10): `1/(1-e^{iθ}) = 1/2 + i t`, `t = cot(θ/2)/2`. -/
theorem Prove2MeLiTinyGrowth.inv_one_sub_exp (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    (1 - Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      1 / 2 + Complex.I * ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ) := by
  have hθ : θ = 2 * (θ / 2) := by ring
  set u := θ / 2
  have key : (1 - Complex.exp ((θ : ℂ) * Complex.I)) *
      (1 / 2 + Complex.I * ((Real.cos u / (2 * Real.sin u) : ℝ) : ℂ)) = 1 := by
    rw [hθ]
    push_cast
    rw [show (2 * (u : ℂ)) * Complex.I = (u * Complex.I) + (u * Complex.I) by ring,
      Complex.exp_add, ← Complex.cos_add_sin_I]
    have hs' : Complex.sin (u : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at *
    field_simp
    have h1 := Complex.sin_sq_add_cos_sq (u : ℂ)
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h1
    set c : ℂ := (Real.cos u : ℂ)
    set s : ℂ := (Real.sin u : ℂ)
    linear_combination (s - Complex.I * c) * h1 +
      (-c * s ^ 2 * Complex.I - 2 * c ^ 2 * s - s ^ 3) * Complex.I_sq
  exact inv_eq_of_mul_eq_one_right key

/-- eq. (11): `t'(θ) = -(t² + 1/4)`. -/
theorem Prove2MeLiTinyGrowth.hasDerivAt_t (θ : ℝ) (hs : Real.sin (θ / 2) ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.cos (x / 2) / (2 * Real.sin (x / 2)))
      (-((Real.cos (θ / 2) / (2 * Real.sin (θ / 2))) ^ 2 + 1 / 4)) θ := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).div_const 2
  have hc := (Real.hasDerivAt_cos (θ / 2)).comp θ h1
  have hsn := ((Real.hasDerivAt_sin (θ / 2)).comp θ h1).const_mul 2
  have hd := hc.div hsn (mul_ne_zero two_ne_zero hs)
  refine hd.congr_deriv ?_
  have := Real.sin_sq_add_cos_sq (θ / 2)
  simp only [Function.comp]
  field_simp
  linear_combination 0 * this

/-- Inverse of (10): `θ(t) = 2 arctan(1/(2t))` satisfies `t(θ(t)) = t`. -/
theorem Prove2MeLiTinyGrowth.t_theta (t : ℝ) (ht : 0 < t) :
    Real.cos (2 * Real.arctan (1 / (2 * t)) / 2) /
      (2 * Real.sin (2 * Real.arctan (1 / (2 * t)) / 2)) = t := by
  rw [show 2 * Real.arctan (1 / (2 * t)) / 2 = Real.arctan (1 / (2 * t)) by ring,
    Real.sin_arctan, Real.cos_arctan]
  have hp : 0 < Real.sqrt (1 + (1 / (2 * t)) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- eq. (17): the arc `I_T = [θ(2T), θ(T)]` has length `≥ 1/(5T)`. -/
theorem Prove2MeLiTinyGrowth.arc_length (T : ℝ) (hT : 1 ≤ T) :
    1 / (5 * T) ≤ 2 * Real.arctan (1 / (2 * T)) - 2 * Real.arctan (1 / (2 * (2 * T))) := by
  have hT0 : 0 < T := by linarith
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0:ℝ) (1/2))
    Real.continuous_arctan.continuousOn Real.differentiable_arctan.differentiableOn
    (C := 4 / 5) (by
      intro x hx
      rw [interior_Icc] at hx
      rw [Real.deriv_arctan]
      simp only
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hx.1, hx.2])
    (1 / (2 * (2 * T))) ⟨by positivity, by
      rw [div_le_iff₀ (by positivity)]; nlinarith⟩
    (1 / (2 * T)) ⟨by positivity, by
      rw [div_le_iff₀ (by positivity)]; nlinarith⟩
    (by
      apply one_div_le_one_div_of_le (by positivity); nlinarith)
  have : 1 / (2 * T) - 1 / (2 * (2 * T)) = 1 / (4 * T) := by field_simp; ring
  rw [this] at key
  have h2 : 1 / (5 * T) ≤ 2 * (4 / 5 * (1 / (4 * T))) := by
    rw [show 2 * (4 / 5 * (1 / (4 * T))) = 2 / (5 * T) by field_simp]
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- `G(z) = (s-1) ζ(s)` with `s = 1/(1-z)`. -/
theorem Prove2MeLiTinyGrowth.analyticFactor_eq (z : ℂ) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    analyticFactor z = ((1 - z)⁻¹ - 1) * riemannZeta ((1 - z)⁻¹) := by
  have h1z : (1:ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  simp only [analyticFactor, if_neg hz0]
  congr 1
  field_simp
  ring

/-- eq. (21)-(22): removing, for each zero angle `z ∈ Z`, the starting points `[z-h, z]`
of segments `[x, x+h]` containing it, costs measure at most `|Z| h`. -/
theorem Prove2MeLiTinyGrowth.zero_free_starts (a b h : ℝ) (Z : Finset ℝ) :
    ENNReal.ofReal (b - a) - (Z.card : ENNReal) * ENNReal.ofReal h ≤
      MeasureTheory.volume (Set.Icc a b \ ⋃ z ∈ Z, Set.Icc (z - h) z) := by
  refine le_trans ?_ MeasureTheory.le_measure_sdiff
  rw [Real.volume_Icc]
  apply tsub_le_tsub_left
  refine (MeasureTheory.measure_biUnion_finset_le Z _).trans ?_
  simp only [Real.volume_Icc, sub_sub_cancel]
  rw [Finset.sum_const, nsmul_eq_mul]

/-- Segments starting in the good set avoid `Z`. -/
theorem Prove2MeLiTinyGrowth.zero_free_segment (a b h x : ℝ) (Z : Finset ℝ)
    (hx : x ∈ Set.Icc a b \ ⋃ z ∈ Z, Set.Icc (z - h) z) :
    ∀ y ∈ Set.Icc x (x + h), y ∉ Z := by
  intro y hy hyZ
  apply hx.2
  simp only [Set.mem_iUnion, Set.mem_Icc]
  exact ⟨y, hyZ, by linarith [hy.2], hy.1⟩

/-- eq. (24) shape: pointwise lower bound on a set `E` gives integral lower bound. -/
theorem Prove2MeLiTinyGrowth.integral_lower (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (E : Set ℝ)
    (hE : MeasurableSet E) (hEsub : E ⊆ Set.Ioc (-Real.pi) Real.pi) (δ : ℝ)
    (hδ : ∀ x ∈ E, δ ≤ f x) :
    δ * (MeasureTheory.volume E).toReal ≤ ∫ x in (-Real.pi)..Real.pi, f x := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hpi]
  have hint : MeasureTheory.IntegrableOn f (Set.Ioc (-Real.pi) Real.pi) :=
    (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hEfin : MeasureTheory.volume E ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (MeasureTheory.measure_mono hEsub)
    simp
  calc δ * (MeasureTheory.volume E).toReal ≤ ∫ x in E, f x := by
        have := MeasureTheory.setIntegral_ge_of_const_le (μ := MeasureTheory.volume) hE hEfin hδ
          (hint.mono_set hEsub)
        rw [smul_eq_mul, MeasureTheory.measureReal_def] at this
        linarith [this, mul_comm δ (MeasureTheory.volume E).toReal]
    _ ≤ ∫ x in Set.Ioc (-Real.pi) Real.pi, f x :=
        MeasureTheory.setIntegral_mono_set hint (Filter.Eventually.of_forall hf0)
          (Filter.Eventually.of_forall hEsub)

theorem Prove2MeLiTinyGrowth.Fr_continuous (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (Fr r) := by
  unfold Fr
  refine continuous_tsum (u := fun n => D * r ^ n) (fun n => by fun_prop)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left D) (fun n θ => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  rw [show (n : ℂ) * (θ : ℂ) * Complex.I = ((n * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_right (hD n) (pow_nonneg hr0 n)

/-- eq. (23)→(24) at fixed `r`: increments of `Im F_r` of size `≥ δ` on `E` give
`transMod r h ≥ δ² |E|`. -/
theorem Prove2MeLiTinyGrowth.transMod_ge_of_im (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ℝ) (E : Set ℝ) (hE : MeasurableSet E)
    (hEsub : E ⊆ Set.Ioc (-Real.pi) Real.pi) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ θ ∈ E, δ ≤ (Fr r (θ + h)).im - (Fr r θ).im) :
    δ ^ 2 * (MeasureTheory.volume E).toReal ≤ transMod r h := by
  unfold transMod
  have hc := Fr_continuous D hD r hr0 hr1
  apply integral_lower _ (by fun_prop) (fun _ => by positivity) E hE hEsub
  intro θ hθ
  have h1 := hδ θ hθ
  have h2 : |(Fr r (θ + h) - Fr r θ).im| ≤ ‖Fr r (θ + h) - Fr r θ‖ := Complex.abs_im_le_norm _
  rw [Complex.sub_im] at h2
  have h3 : δ ≤ ‖Fr r (θ + h) - Fr r θ‖ := h1.trans ((le_abs_self _).trans h2)
  exact pow_le_pow_left₀ hδ0 h3 2

/-- `G` is holomorphic at every `z ≠ 0, 1` (in particular on the unit circle minus `1`). -/
theorem Prove2MeLiTinyGrowth.analyticFactor_differentiableAt (z : ℂ) (hz0 : z ≠ 0)
    (hz1 : z ≠ 1) : DifferentiableAt ℂ analyticFactor z := by
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hs : (1 - z)⁻¹ ≠ 1 := by
    intro h
    apply hz0
    have := congrArg (·⁻¹) h
    simp at this
    exact this
  have hev : (fun w => (w / (1 - w)) * riemannZeta ((1 - w)⁻¹)) =ᶠ[nhds z] analyticFactor := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp [analyticFactor, hw]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
  apply DifferentiableAt.mul
  · exact (differentiableAt_id.div (by fun_prop) h1z)
  · exact (differentiableAt_riemannZeta hs).comp z
      ((differentiableAt_const _ |>.sub differentiableAt_id).inv h1z)

/-- Two continuous logarithms of the same function differ by a constant on a
preconnected set (branch constants in Section 2). -/
theorem Prove2MeLiTinyGrowth.log_diff_const (U : Set ℂ) (hU : IsPreconnected U)
    (f g : ℂ → ℂ) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (he : ∀ z ∈ U, Complex.exp (f z) = Complex.exp (g z)) :
    ∀ z ∈ U, ∀ w ∈ U, f z - g z = f w - g w := by
  have hdisc : IsDiscrete (Set.range (fun n : ℤ => (n : ℂ))) := by
    apply Topology.IsInducing.isDiscrete_range
    have h1 : Topology.IsInducing (fun n : ℤ => (n : ℝ)) :=
      Int.isClosedEmbedding_coe_real.isInducing
    have h2 : Topology.IsInducing (fun x : ℝ => (x : ℂ)) :=
      Complex.isometry_ofReal.isEmbedding.isInducing
    convert h2.comp h1 using 1
    funext n
    simp
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this, Complex.I_ne_zero]
  have hk : ContinuousOn (fun z => (f z - g z) / (2 * (Real.pi : ℂ) * Complex.I)) U :=
    (hf.sub hg).div_const _
  have hmaps : Set.MapsTo (fun z => (f z - g z) / (2 * (Real.pi : ℂ) * Complex.I)) U
      (Set.range (fun n : ℤ => (n : ℂ))) := by
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (he z hz)
    refine ⟨n, ?_⟩
    simp only
    rw [hn]
    field_simp
    ring
  intro z hz w hw
  have h := hU.constant_of_mapsTo hdisc hk hmaps hz hw
  have := congrArg (· * (2 * (Real.pi : ℂ) * Complex.I)) h
  simp only [div_mul_cancel₀ _ hc] at this
  exact this

/-- Local holomorphic logarithm of `G` near any `w ≠ 0, 1` with `G w ≠ 0`. -/
theorem Prove2MeLiTinyGrowth.local_log (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hG : analyticFactor w ≠ 0) :
    ∃ ε > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball w ε) ∧
      ∀ z ∈ Metric.ball w ε, Complex.exp (g z) = analyticFactor z := by
  have hd : ∀ᶠ z in nhds w, DifferentiableAt ℂ analyticFactor z := by
    filter_upwards [isOpen_ne.mem_nhds hw0, isOpen_ne.mem_nhds hw1] with z hz0 hz1
    exact analyticFactor_differentiableAt z hz0 hz1
  have hc : ContinuousAt (fun z => analyticFactor z / analyticFactor w) w :=
    (analyticFactor_differentiableAt w hw0 hw1).continuousAt.div_const _
  have hsl : ∀ᶠ z in nhds w, analyticFactor z / analyticFactor w ∈ Complex.slitPlane := by
    apply hc.eventually_mem
    simp only [div_self hG]
    exact Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.slitPlane])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hd.and hsl)
  refine ⟨ε, hε, fun z => Complex.log (analyticFactor z / analyticFactor w) +
    Complex.log (analyticFactor w), ?_, ?_⟩
  · intro z hz
    obtain ⟨hdz, hsz⟩ := hball hz
    apply DifferentiableAt.differentiableWithinAt
    exact ((hdz.div_const _).clog hsz).add_const _
  · intro z hz
    obtain ⟨hdz, hsz⟩ := hball hz
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hsz), Complex.exp_log hG]
    field_simp

/-- Near a boundary point `w ≠ 1` with `G w ≠ 0`, `F` equals a local logarithm `g` of `G`
plus a constant inside the disk. -/
theorem Prove2MeLiTinyGrowth.F_local (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (w : ℂ) (hw0 : w ≠ 0)
    (hw1 : w ≠ 1) (hG : analyticFactor w ≠ 0) :
    ∃ ε > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball w ε) ∧
      (∀ z ∈ Metric.ball w ε, Complex.exp (g z) = analyticFactor z) ∧
      ∃ c : ℂ, ∀ z ∈ Metric.ball w ε ∩ Metric.ball 0 1,
        (∑' n : ℕ, coef n * z ^ n) = g z + c := by
  obtain ⟨ε, hε, g, hgd, hge⟩ := local_log w hw0 hw1 hG
  refine ⟨ε, hε, g, hgd, hge, ?_⟩
  set U := Metric.ball w ε ∩ Metric.ball (0:ℂ) 1 with hU
  rcases U.eq_empty_or_nonempty with hUe | ⟨z0, hz0⟩
  · exact ⟨0, fun z hz => by rw [hUe] at hz; exact absurd hz (Set.notMem_empty z)⟩
  refine ⟨(∑' n : ℕ, coef n * z0 ^ n) - g z0, fun z hz => ?_⟩
  have hpre : IsPreconnected U :=
    ((convex_ball w ε).inter (convex_ball 0 1)).isPreconnected
  have hFc : ContinuousOn (fun z => ∑' n : ℕ, coef n * z ^ n) U :=
    ((coef_series_analytic D hD).continuousOn).mono Set.inter_subset_right
  have hgc : ContinuousOn g U := hgd.continuousOn.mono Set.inter_subset_left
  have he : ∀ z ∈ U, Complex.exp (∑' n : ℕ, coef n * z ^ n) = Complex.exp (g z) := by
    intro z hz
    rw [exp_coef_series D hD z hz.2, hge z hz.1]
  have := log_diff_const U hpre _ g hFc hgc he z hz z0 hz0
  linear_combination this

theorem Prove2MeLiTinyGrowth.Gammaℝ_conj (s : ℂ) :
    Complex.Gammaℝ ((starRingEnd ℂ) s) = (starRingEnd ℂ) (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul, ← Complex.Gamma_conj]
  have h1 : -(starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (-s / 2) := by
    rw [map_div₀, map_neg, map_ofNat]
  have h2 : (starRingEnd ℂ) s / 2 = (starRingEnd ℂ) (s / 2) := by rw [map_div₀, map_ofNat]
  rw [h1, h2, Complex.cpow_conj _ _ (by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

/-- `Λ(1/2+it)` is real (Hardy `Z`-function realness). -/
theorem Prove2MeLiTinyGrowth.completed_real (t : ℝ) :
    (completedRiemannZeta (1/2 + (t:ℂ) * Complex.I)).im = 0 := by
  set s : ℂ := 1/2 + (t:ℂ) * Complex.I
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hre : 0 < s.re := by simp [s]
  have hcs : (starRingEnd ℂ) s = 1 - s := by apply Complex.ext <;> simp [s]; norm_num
  have hcs0 : (starRingEnd ℂ) s ≠ 0 := by
    rw [hcs]; intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hΛ : ∀ u : ℂ, u ≠ 0 → 0 < u.re →
      completedRiemannZeta u = riemannZeta u * Complex.Gammaℝ u := by
    intro u hu hur
    rw [riemannZeta_def_of_ne_zero hu, div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos hur)]
  have key : (starRingEnd ℂ) (completedRiemannZeta s) = completedRiemannZeta s := by
    rw [hΛ s hs0 hre, map_mul, ← riemannZeta_conj, ← Gammaℝ_conj,
      ← hΛ _ hcs0 (by simpa using hre), hcs, completedRiemannZeta_one_sub]
    exact hΛ s hs0 hre
  exact Complex.conj_eq_iff_im.mp key

/-- Per-term telescoping bound for `Re 1/(1/4 + iy + j)`. -/
theorem Prove2MeLiTinyGrowth.re_term_bound (j y : ℝ) (hj : 1 ≤ j) (hy : 1 ≤ y) :
    (j + 1/4) / ((j + 1/4)^2 + y^2) ≤
      (1/2) * (Real.log ((j+1)^2 + y^2) - Real.log (j^2 + y^2)) + (4 / j - 4 / (j + 1)) := by
  have ha : 0 < j^2 + y^2 := by positivity
  have hb : 0 < (j+1)^2 + y^2 := by positivity
  have hc : 0 < (j + 1/4)^2 + y^2 := by positivity
  have hlog : (2*j+1) / ((j+1)^2 + y^2) ≤ Real.log ((j+1)^2 + y^2) - Real.log (j^2 + y^2) := by
    rw [← Real.log_div hb.ne' ha.ne']
    have := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have h4 : 4 / j - 4 / (j+1) = 4 / (j * (j+1)) := by field_simp; ring
  rw [h4]
  have key : (j + 1/4) / ((j + 1/4)^2 + y^2) ≤
      (j + 1/2) / ((j+1)^2 + y^2) + 4 / (j * (j+1)) := by
    rw [div_add_div _ _ hb.ne' (by positivity), div_le_div_iff₀ hc (by positivity)]
    nlinarith [mul_pos ha hb, sq_nonneg y, mul_pos (by linarith : (0:ℝ) < j) hb, sq_nonneg (j*y),
      mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ j - 1) (sq_nonneg y)) (sq_nonneg y)]
  have : (j + 1/2) / ((j+1)^2 + y^2) = (1/2) * ((2*j+1) / ((j+1)^2 + y^2)) := by ring
  linarith

/-- `Σ_{j≤n} Re 1/(1/4+iy+j) ≤ (1/2) log(((n+1)²+y²)/y²) + 5`. -/
theorem Prove2MeLiTinyGrowth.re_sum_bound (y : ℝ) (hy : 1 ≤ y) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((j:ℝ) + 1/4) / (((j:ℝ) + 1/4)^2 + y^2) ≤
      (1/2) * (Real.log (((n:ℝ)+1)^2 + y^2) - Real.log (y^2)) + 5 - 4 / ((n:ℝ) + 1) := by
  induction n with
  | zero =>
    have h1 : Real.log (y^2) ≤ Real.log (1 + y^2) := Real.log_le_log (by positivity) (by linarith)
    have h3 : Real.log (y^2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
    have h2 : (1/4 : ℝ) / ((1/4)^2 + y^2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero]
    norm_num at h2 ⊢
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := re_term_bound ((n:ℝ)+1) y (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith) hy
    push_cast
    linarith

/-- Partial sums for the digamma series `ψ(s) = lim (log n - Σ_{j≤n} 1/(s+j))`. -/
noncomputable def Prove2MeLiTinyGrowth.psiSeq (s : ℂ) (n : ℕ) : ℂ :=
  (Real.log n : ℂ) - ∑ j ∈ Finset.range (n + 1), 1 / (s + j)

theorem Prove2MeLiTinyGrowth.psiSeq_decomp (s : ℂ) (n : ℕ) : psiSeq s n =
    ((Real.log n - (harmonic (n+1) : ℝ) : ℝ) : ℂ) +
      ∑ j ∈ Finset.range (n + 1), (1 / ((j:ℂ) + 1) - 1 / (s + j)) := by
  unfold psiSeq
  rw [Finset.sum_sub_distrib, harmonic]
  push_cast
  simp only [one_div]
  ring

theorem Prove2MeLiTinyGrowth.log_sub_harmonic_tendsto :
    Filter.Tendsto (fun n : ℕ => Real.log n - (harmonic (n+1) : ℝ)) Filter.atTop
      (nhds (-Real.eulerMascheroniConstant)) := by
  have h := (Real.tendsto_eulerMascheroniSeq'.neg).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  simp only [Real.eulerMascheroniSeq', if_neg hn.ne', harmonic_succ]
  push_cast
  ring

theorem Prove2MeLiTinyGrowth.psi_tail_unif (s0 : ℂ) (hs0 : 0 < s0.re) :
    TendstoUniformlyOn (fun (n : ℕ) (s : ℂ) => ∑ j ∈ Finset.range (n+1), (1/((j:ℂ)+1) - 1/(s+j)))
      (fun s => ∑' j : ℕ, (1/((j:ℂ)+1) - 1/(s+j))) Filter.atTop (Metric.ball s0 (s0.re/2)) := by
  set δ := min (s0.re / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  set M := ‖s0 - 1‖ + s0.re / 2 with hM
  have hu : Summable (fun j : ℕ => M / δ * (1 / ((j:ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr this |>.congr (fun j => by push_cast; ring)
  have H := tendstoUniformlyOn_tsum_nat hu (f := fun j (s : ℂ) => 1/((j:ℂ)+1) - 1/(s+j))
    (s := Metric.ball s0 (s0.re/2)) (by
      intro j s hs
      rw [Metric.mem_ball, dist_eq_norm] at hs
      have hre : s0.re / 2 < s.re := by
        have := Complex.abs_re_le_norm (s - s0)
        rw [Complex.sub_re] at this
        have := neg_abs_le (s.re - s0.re)
        linarith
      have hsj : δ * ((j:ℝ) + 1) ≤ ‖s + j‖ := by
        have h1 : (s + j).re ≤ ‖s + j‖ := Complex.re_le_norm _
        simp at h1
        have h2 : δ ≤ s0.re / 2 := min_le_left _ _
        have h3 : δ ≤ 1 := min_le_right _ _
        have : (0:ℝ) ≤ j := j.cast_nonneg
        nlinarith
      have hs1 : ‖s - 1‖ ≤ M := by
        calc ‖s - 1‖ = ‖(s - s0) + (s0 - 1)‖ := by ring_nf
          _ ≤ ‖s - s0‖ + ‖s0 - 1‖ := norm_add_le _ _
          _ ≤ M := by rw [hM]; linarith
      have hne : s + j ≠ 0 := by
        intro h; rw [h, norm_zero] at hsj; have : (0:ℝ) ≤ j := j.cast_nonneg; nlinarith
      have hj1 : ((j:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have heq : 1/((j:ℂ)+1) - 1/(s+j) = (s - 1) / (((j:ℂ)+1) * (s + j)) := by
        field_simp; ring
      rw [heq, norm_div, norm_mul]
      have hj1n : ‖((j:ℂ)+1)‖ = (j:ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (j+1)
      rw [hj1n, div_le_iff₀ (by positivity)]
      have hMnn : 0 ≤ M := by positivity
      calc ‖s - 1‖ ≤ M := hs1
        _ = M / δ * (1 / ((j:ℝ) + 1) ^ 2) * (((j:ℝ) + 1) * (δ * ((j:ℝ) + 1))) := by
          field_simp
        _ ≤ M / δ * (1 / ((j:ℝ) + 1) ^ 2) * (((j:ℝ) + 1) * ‖s + j‖) := by gcongr)
  intro u hu
  exact (Filter.tendsto_add_atTop_nat 1).eventually (H u hu)

/-- Limit of the digamma partial sums. -/
noncomputable def Prove2MeLiTinyGrowth.psiLim (s : ℂ) : ℂ :=
  ((-Real.eulerMascheroniConstant : ℝ) : ℂ) + ∑' j : ℕ, (1/((j:ℂ)+1) - 1/(s+j))

theorem Prove2MeLiTinyGrowth.psiSeq_locUnif :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (s : ℂ) => psiSeq s n) psiLim Filter.atTop
      {s : ℂ | 0 < s.re} := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro x hx
  refine ⟨Metric.ball x (x.re / 2), mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds x (by simp at hx; linarith)), ?_⟩
  have h1 := ((Complex.continuous_ofReal.tendsto _).comp
    log_sub_harmonic_tendsto).tendstoUniformlyOn_const (Metric.ball x (x.re / 2))
  have h2 := h1.add (psi_tail_unif x hx)
  refine (h2.congr (Filter.Eventually.of_forall (fun n s _ => ?_)))
  simp only [Function.comp, Pi.add_apply]
  rw [psiSeq_decomp]

/-- `L_n(s) = s log n + log n! - Σ log(s+j)`, a logarithm of `GammaSeq s n`. -/
noncomputable def Prove2MeLiTinyGrowth.Lseq (n : ℕ) (s : ℂ) : ℂ :=
  s * (Real.log n : ℂ) + (Real.log n.factorial : ℂ) -
    ∑ j ∈ Finset.range (n + 1), Complex.log (s + j)

theorem Prove2MeLiTinyGrowth.Lseq_hasDeriv (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    HasDerivAt (Lseq n) (psiSeq s n) s := by
  unfold Lseq psiSeq
  have h1 : HasDerivAt (fun s : ℂ => s * (Real.log n : ℂ) + (Real.log n.factorial : ℂ))
      (Real.log n : ℂ) s := by
    simpa using ((hasDerivAt_id s).mul_const (Real.log n : ℂ)).add_const
      (Real.log n.factorial : ℂ)
  have h2 : HasDerivAt (fun s : ℂ => ∑ j ∈ Finset.range (n + 1), Complex.log (s + j))
      (∑ j ∈ Finset.range (n + 1), 1 / (s + j)) s := by
    apply HasDerivAt.fun_sum
    intro j _
    have hsl : s + j ∈ Complex.slitPlane := by
      left; simp; positivity
    have := ((hasDerivAt_id s).add_const (j : ℂ)).clog hsl
    simpa [one_div] using this
  exact h1.sub h2

theorem Prove2MeLiTinyGrowth.Lseq_exp (n : ℕ) (hn : 1 ≤ n) (s : ℂ) (hs : 0 < s.re) :
    Complex.exp (Lseq n s) = Complex.GammaSeq s n := by
  unfold Lseq Complex.GammaSeq
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.exp_sub, Complex.exp_add, Complex.exp_sum]
  rw [Complex.cpow_def_of_ne_zero hn0]
  have hl : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log n.cast_nonneg]
  have hf : Complex.exp (Real.log n.factorial : ℂ) = (n.factorial : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast n.factorial_pos)]; simp
  have hp : ∀ j ∈ Finset.range (n + 1), Complex.exp (Complex.log (s + j)) = s + j := by
    intro j _
    apply Complex.exp_log
    intro h; have := congrArg Complex.re h; simp at this
    have : (0:ℝ) ≤ j := j.cast_nonneg; linarith
  rw [Finset.prod_congr rfl hp, hf, hl, mul_comm s]

theorem Prove2MeLiTinyGrowth.Lseq_im (R : ℝ) (hR : 0 < R) (n : ℕ) :
    (Lseq n (R:ℂ)).im = 0 := by
  unfold Lseq
  rw [Complex.sub_im, Complex.im_sum]
  have : ∀ j ∈ Finset.range (n+1), (Complex.log ((R:ℂ) + j)).im = 0 := by
    intro j _
    rw [Complex.log_im, show (R:ℂ) + j = ((R + j : ℝ) : ℂ) by push_cast; ring]
    exact Complex.arg_ofReal_of_nonneg (by positivity)
  rw [Finset.sum_eq_zero this, Complex.add_im, Complex.mul_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero, sub_zero]

theorem Prove2MeLiTinyGrowth.Lseq_center (R : ℝ) (hR : 0 < R) :
    Filter.Tendsto (fun n => Lseq n (R:ℂ)) Filter.atTop
      (nhds ((Real.log ‖Complex.Gamma R‖ : ℝ) : ℂ)) := by
  have hRe : 0 < (R:ℂ).re := by simpa using hR
  have hG := Complex.GammaSeq_tendsto_Gamma (R:ℂ)
  have hGn : ‖Complex.Gamma R‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hRe)
  have h1 := ((Real.continuousAt_log hGn).tendsto.comp ((continuous_norm.tendsto _).comp hG))
  have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  rw [← Lseq_exp n hn _ hRe, Complex.norm_exp, Real.log_exp]
  apply Complex.ext
  · simp
  · simp [Lseq_im R hR n]

/-- Pointwise convergence of `L_n(s)` on `Re s > 0`. -/
theorem Prove2MeLiTinyGrowth.Lseq_conv (s : ℂ) (hs : 0 < s.re) :
    ∃ l : ℂ, Filter.Tendsto (fun n => Lseq n s) Filter.atTop (nhds l) := by
  set R : ℝ := ‖s‖ ^ 2 / s.re + 1 with hRdef
  have hR : 0 < R := by positivity
  set d : ℝ := ‖s - (R:ℂ)‖ with hd
  have hdR : d < R := by
    have hsq : d ^ 2 = ‖s‖ ^ 2 - 2 * R * s.re + R ^ 2 := by
      rw [hd, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp; ring
    have h1 : ‖s‖ ^ 2 < 2 * R * s.re := by
      rw [hRdef]
      have : (‖s‖ ^ 2 / s.re + 1) * s.re = ‖s‖ ^ 2 + s.re := by field_simp
      nlinarith [sq_nonneg ‖s‖]
    have h0 : 0 ≤ d := norm_nonneg _
    nlinarith
  set ρ : ℝ := (d + R) / 2 with hρ
  have hsb : s ∈ Metric.ball (R:ℂ) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]; rw [hρ]; linarith
  have hsub : Metric.closedBall (R:ℂ) ρ ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := Complex.abs_re_le_norm (z - R)
    rw [Complex.sub_re, Complex.ofReal_re] at this
    have := neg_abs_le (z.re - R)
    show 0 < z.re
    linarith
  have hUo : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hTU := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).mp psiSeq_locUnif _ hsub
    (isCompact_closedBall _ _)
  have huc := (hTU.mono Metric.ball_subset_closedBall).uniformCauchySeqOn
  have hLc := uniformCauchySeqOn_ball_of_deriv (f := fun n => Lseq n)
    (f' := fun n z => psiSeq z n) huc
    (fun n y hy => Lseq_hasDeriv n y (hsub (Metric.ball_subset_closedBall hy)))
    (Lseq_center R hR).cauchy_map
  exact cauchySeq_tendsto_of_complete (hLc.cauchySeq hsb)

theorem Prove2MeLiTinyGrowth.digamma_eq_psiLim (s : ℂ) (hs : 0 < s.re) :
    Complex.digamma s = psiLim s := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set L : ℂ → ℂ := fun x => Filter.limUnder Filter.atTop (fun n => Lseq n x) with hLdef
  have hL : ∀ x ∈ U, Filter.Tendsto (fun n => Lseq n x) Filter.atTop (nhds (L x)) := by
    intro x hx
    obtain ⟨l, hl⟩ := Lseq_conv x hx
    rw [hLdef]; simp only
    rw [hl.limUnder_eq]; exact hl
  have hD : HasDerivAt L (psiLim s) s :=
    hasDerivAt_of_tendstoLocallyUniformlyOn hUo psiSeq_locUnif
      (Filter.Eventually.of_forall (fun n x hx => Lseq_hasDeriv n x hx)) hL hs
  have hexp : ∀ x ∈ U, Complex.exp (L x) = Complex.Gamma x := by
    intro x hx
    have h1 := ((Complex.continuous_exp.tendsto _).comp (hL x hx))
    have h2 := Complex.GammaSeq_tendsto_Gamma x
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact Lseq_exp n hn x hx
  have hev : (fun x => Complex.exp (L x)) =ᶠ[nhds s] Complex.Gamma := by
    filter_upwards [hUo.mem_nhds hs] with x hx
    exact hexp x hx
  have hG : HasDerivAt Complex.Gamma (Complex.exp (L s) * psiLim s) s :=
    (hD.cexp).congr_of_eventuallyEq hev.symm
  rw [Complex.digamma_def, logDeriv_apply, hG.deriv, ← hexp s hs]
  field_simp [Complex.exp_ne_zero]

/-- Digamma series (route: L_n(s) = s log n + log n! - Σ log(s+j), exp L_n = GammaSeq;
L_n' = psiSeq; `uniformCauchySeqOn_ball_of_deriv` on balls `ball R R`, centre real;
`hasDerivAt_of_tendstoLocallyUniformlyOn`; `Complex.GammaSeq_tendsto_Gamma`). -/
theorem Prove2MeLiTinyGrowth.psiSeq_tendsto (s : ℂ) (hs : 0 < s.re) :
    Filter.Tendsto (psiSeq s) Filter.atTop (nhds (Complex.digamma s)) := by
  rw [digamma_eq_psiLim s hs]
  exact psiSeq_locUnif.tendsto_at hs

theorem Prove2MeLiTinyGrowth.psiSeq_re (y : ℝ) (n : ℕ) :
    (psiSeq (1/4 + (y:ℂ) * Complex.I) n).re = Real.log n -
      ∑ j ∈ Finset.range (n + 1), ((j:ℝ) + 1/4) / (((j:ℝ) + 1/4)^2 + y^2) := by
  unfold psiSeq
  rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  simp
  ring

theorem Prove2MeLiTinyGrowth.log_sub_half_log_tendsto (y : ℝ) :
    Filter.Tendsto (fun n : ℕ => Real.log n - (1/2) * Real.log (((n:ℝ)+1)^2 + y^2))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun n : ℕ => ((n:ℝ))^2 / (((n:ℝ)+1)^2 + y^2)) Filter.atTop
      (nhds 1) := by
    have : Filter.Tendsto (fun n : ℕ => 1 / ((1 + 1/(n:ℝ))^2 + y^2 * (1/(n:ℝ))^2))
        Filter.atTop (nhds (1 / ((1 + 0)^2 + y^2 * 0^2))) := by
      apply Filter.Tendsto.div tendsto_const_nhds _ (by norm_num)
      have h0 := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact ((tendsto_const_nhds.add h0).pow 2).add (tendsto_const_nhds.mul (h0.pow 2))
    norm_num at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  have h3 := h2.const_mul (1/2)
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- Stirling-type lower bound `Re ψ(1/4+iy) ≥ log y - 5`. -/
theorem Prove2MeLiTinyGrowth.digamma_re_lower (y : ℝ) (hy : 1 ≤ y) :
    Real.log y - 5 ≤ (Complex.digamma (1/4 + (y:ℂ) * Complex.I)).re := by
  have hT := (Complex.continuous_re.tendsto _).comp
    (psiSeq_tendsto (1/4 + (y:ℂ) * Complex.I) (by norm_num))
  have hb := log_sub_half_log_tendsto y
  have hlim := hT.sub hb
  rw [sub_zero] at hlim
  apply ge_of_tendsto hlim
  refine Filter.Eventually.of_forall (fun n => ?_)
  simp only [Function.comp]
  rw [psiSeq_re]
  have := re_sum_bound y hy n
  have h3 : Real.log (y^2) = 2 * Real.log y := by rw [Real.log_pow]; norm_num
  have h4 : 0 ≤ 4 / ((n:ℝ) + 1) := by positivity
  linarith

/-- `Γℝ'(s) = Γℝ(s) (-(log π)/2 + ψ(s/2)/2)` for `Re s > 0`. -/
theorem Prove2MeLiTinyGrowth.hasDerivAt_Gammaℝ (s : ℂ) (hs : 0 < s.re) :
    HasDerivAt Complex.Gammaℝ (Complex.Gammaℝ s *
      (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2)) s := by
  have hs2 : 0 < (s/2).re := by simp; linarith
  have hΓd : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
    apply Complex.differentiableAt_Gamma
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ m := m.cast_nonneg
    linarith
  have hΓne : Complex.Gamma (s/2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs2
  have h1 : HasDerivAt (fun z : ℂ => z / 2) (1/2) s := by
    simpa using (hasDerivAt_id s).div_const 2
  have hG := hΓd.hasDerivAt.comp s h1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hP : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2))
      ((Real.pi : ℂ) ^ (-s / 2) * Complex.log (Real.pi) * (-1/2)) s := by
    have h2 : HasDerivAt (fun z : ℂ => -z / 2) (-1/2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact h2.const_cpow (Or.inl hpi)
  have hm := hP.mul hG
  have heq : Complex.Gammaℝ = ((fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) *
      (Complex.Gamma ∘ fun z : ℂ => z / 2)) := by
    funext z; exact Complex.Gammaℝ_def z
  rw [heq]
  refine hm.congr_deriv ?_
  rw [Complex.digamma_def, logDeriv_apply, ← Complex.ofReal_log Real.pi_pos.le]
  simp only [Pi.mul_apply, Function.comp]
  field_simp

/-- `Λ'(1/2+it)` is purely imaginary (derivative of the real function `t ↦ Λ(1/2+it)`). -/
theorem Prove2MeLiTinyGrowth.completed_deriv_re (t : ℝ) :
    (deriv completedRiemannZeta (1/2 + (t:ℂ) * Complex.I)).re = 0 := by
  set s : ℂ := 1/2 + (t:ℂ) * Complex.I
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hd := (differentiableAt_completedZeta hs0 hs1).hasDerivAt
  have hl : HasDerivAt (fun x : ℝ => 1/2 + (x:ℂ) * Complex.I) Complex.I t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add
      (1/2 : ℂ)
  have hc := hd.comp t hl
  have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc)
  have hzero : (⇑Complex.imCLM ∘ completedRiemannZeta ∘ fun x : ℝ => 1/2 + (x:ℂ) * Complex.I) =
      fun _ => (0:ℝ) := by
    funext x
    simp only [Function.comp, Complex.imCLM_apply]
    exact completed_real x
  rw [hzero] at him
  have := him.unique (hasDerivAt_const t (0:ℝ))
  simpa using this

/-- eq. (12)-(15) in the `t`-variable: `H(s) = (s-1)ζ(s)` has log-derivative `D` at
`s = 1/2+it` with `Re D ≤ (log π + 5 - log(t/2))/2`. -/
theorem Prove2MeLiTinyGrowth.H_logDeriv (t : ℝ) (ht : 2 ≤ t)
    (hz : riemannZeta (1/2 + (t:ℂ) * Complex.I) ≠ 0) :
    ∃ D : ℂ, HasDerivAt (fun z => (z - 1) * riemannZeta z)
      (((1/2 + (t:ℂ) * Complex.I) - 1) * riemannZeta (1/2 + (t:ℂ) * Complex.I) * D)
        (1/2 + (t:ℂ) * Complex.I) ∧
      D.re ≤ (Real.log Real.pi + 5 - Real.log (t / 2)) / 2 := by
  set s : ℂ := 1/2 + (t:ℂ) * Complex.I with hsdef
  have hsre : 0 < s.re := by simp [s]
  have hs0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hsre
  have hΛ : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hGne]
  have hΛne : completedRiemannZeta s ≠ 0 := by rw [hΛ]; exact mul_ne_zero hz hGne
  have hdΛ := (differentiableAt_completedZeta hs0 hs1).hasDerivAt
  have hdG := hasDerivAt_Gammaℝ s hsre
  have hq := hdΛ.div hdG hGne
  have hev : (fun z => completedRiemannZeta z / Complex.Gammaℝ z) =ᶠ[nhds s] riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hs0] with z hz
    rw [riemannZeta_def_of_ne_zero hz]
  have hζ := hq.congr_of_eventuallyEq hev.symm
  have hlin : HasDerivAt (fun z : ℂ => z - 1) 1 s := by
    simpa using (hasDerivAt_id s).sub_const 1
  have hm := hlin.mul hζ
  set ψ := Complex.digamma (s / 2)
  refine ⟨1 / (s - 1) + deriv completedRiemannZeta s / completedRiemannZeta s -
    (-(Real.log Real.pi : ℂ) / 2 + ψ / 2), hm.congr_deriv ?_, ?_⟩
  · rw [riemannZeta_def_of_ne_zero hs0]
    field_simp
    ring
  · have h1 : (1 / (s - 1)).re ≤ 0 := by
      rw [one_div, Complex.inv_re]
      apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
      simp [s]; norm_num
    have h2 : (deriv completedRiemannZeta s / completedRiemannZeta s).re = 0 := by
      have hr := completed_real t
      have hd := completed_deriv_re t
      rw [Complex.div_re]
      simp only [← hsdef] at hr hd
      rw [hr, hd]; simp
    have h3 : Real.log (t / 2) - 5 ≤ ψ.re := by
      have := digamma_re_lower (t / 2) (by linarith)
      convert this using 3
      simp [s]; ring
    have h4 : ((-(Real.log Real.pi : ℂ)) / 2 + ψ / 2).re = -(Real.log Real.pi)/2 + ψ.re/2 := by
      simp
    rw [Complex.sub_re, Complex.add_re, h2, h4]
    linarith

/-- eq. (14)-(16): boundary slope of `Im g(e^{iθ})` for a local logarithm `g` of `G`. -/
theorem Prove2MeLiTinyGrowth.boundary_slope (θ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0)
    (ht : 2 ≤ Real.cos (θ / 2) / (2 * Real.sin (θ / 2)))
    (hz : riemannZeta (1/2 + ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ) *
      Complex.I) ≠ 0)
    (ε : ℝ) (hε : 0 < ε) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (Complex.exp ((θ : ℂ) * Complex.I)) ε))
    (hge : ∀ z ∈ Metric.ball (Complex.exp ((θ : ℂ) * Complex.I)) ε,
      Complex.exp (g z) = analyticFactor z) :
    ∃ v : ℝ, HasDerivAt (fun x : ℝ => (g (Complex.exp ((x : ℂ) * Complex.I))).im) v θ ∧
      ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2))) ^ 2 + 1/4) *
        (Real.log ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2))) / 2) - 5 - Real.log Real.pi) / 2
          ≤ v := by
  set tf : ℝ → ℝ := fun x => Real.cos (x / 2) / (2 * Real.sin (x / 2)) with htf
  set t := tf θ with htdef
  set w := Complex.exp ((θ : ℂ) * Complex.I) with hw
  set H : ℂ → ℂ := fun z => (z - 1) * riemannZeta z with hHdef
  obtain ⟨D, hH, hD⟩ := H_logDeriv t ht hz
  have hecont : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) := by fun_prop
  have hev1 : ∀ᶠ x : ℝ in nhds θ, Complex.exp ((x : ℂ) * Complex.I) ∈ Metric.ball w ε :=
    hecont.continuousAt.eventually_mem (Metric.ball_mem_nhds w hε)
  have hev2 : ∀ᶠ x in nhds θ, Real.sin (x / 2) ≠ 0 :=
    (show Continuous (fun x : ℝ => Real.sin (x / 2)) by fun_prop).continuousAt.eventually_ne hθ
  have hgw : HasDerivAt g (deriv g w) w :=
    (hg.differentiableAt (Metric.ball_mem_nhds w hε)).hasDerivAt
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) (w * Complex.I) θ := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp
    simpa [hw] using this
  have hφ := hgw.comp θ hexp
  set φ' := deriv g w * (w * Complex.I)
  have h1 := hφ.cexp
  have htd := hasDerivAt_t θ hθ
  have hsd : HasDerivAt (fun x : ℝ => (1/2 : ℂ) + ((tf x : ℝ) : ℂ) * Complex.I)
      (((-(t ^ 2 + 1/4) : ℝ) : ℂ) * Complex.I) θ := by
    have := ((htd.ofReal_comp).mul_const Complex.I).const_add (1/2 : ℂ)
    exact this
  have h2 := hH.comp θ hsd
  have h3 : (fun x : ℝ => Complex.exp ((g ∘ fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) x))
      =ᶠ[nhds θ] (H ∘ fun x : ℝ => (1/2 : ℂ) + ((tf x : ℝ) : ℂ) * Complex.I) := by
    filter_upwards [hev1, hev2] with x hx1 hx2
    simp only [Function.comp]
    rw [hge _ hx1]
    have hinv := inv_one_sub_exp x hx2
    have hz0 : Complex.exp ((x : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hz1 : Complex.exp ((x : ℂ) * Complex.I) ≠ 1 := by
      intro h
      rw [h, sub_self, inv_zero] at hinv
      have := congrArg Complex.re hinv
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, Complex.div_ofNat_re, Complex.one_re] at this
      norm_num at this
    rw [analyticFactor_eq _ hz0 hz1, hinv, hHdef]
    simp only [htf]
    ring_nf
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 := h3.eq_of_nhds
  simp only [Function.comp] at h4 h5
  set s : ℂ := 1/2 + (t : ℂ) * Complex.I with hs
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
  have hHs : H s ≠ 0 := mul_ne_zero hs1 hz
  rw [h5] at h4
  have hφ'eq : φ' = D * (((-(t ^ 2 + 1/4) : ℝ) : ℂ) * Complex.I) := by
    have : H s * φ' = H s * (D * (((-(t ^ 2 + 1/4) : ℝ) : ℂ) * Complex.I)) := by
      rw [h4]; simp only [hHdef, s]; ring
    exact mul_left_cancel₀ hHs this
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hφ
  refine ⟨φ'.im, him, ?_⟩
  rw [hφ'eq]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_re]
  have hc : 0 ≤ t ^ 2 + 1/4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hD hc]

/-- Radial boundary function `f(θ) = lim_{r→1⁻} F(r e^{iθ})`. -/
noncomputable def Prove2MeLiTinyGrowth.fB (θ : ℝ) : ℂ :=
  Filter.limUnder (nhdsWithin (1:ℝ) (Set.Iio 1)) (fun r => Fr r θ)

/-- Near a good angle, `Fr r → g(e^{iθ}) + c` uniformly as `r → 1⁻`. -/
theorem Prove2MeLiTinyGrowth.Fr_unif_local (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (θ0 : ℝ)
    (hw1 : Complex.exp ((θ0 : ℂ) * Complex.I) ≠ 1)
    (hG : analyticFactor (Complex.exp ((θ0 : ℂ) * Complex.I)) ≠ 0) :
    ∃ ε > 0, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball (Complex.exp ((θ0 : ℂ) * Complex.I)) ε) ∧
      (∀ z ∈ Metric.ball (Complex.exp ((θ0 : ℂ) * Complex.I)) ε,
        Complex.exp (g z) = analyticFactor z) ∧
      ∃ c : ℂ, ∃ δ > 0, TendstoUniformlyOn (fun r θ => Fr r θ)
        (fun θ => g (Complex.exp ((θ : ℂ) * Complex.I)) + c) (nhdsWithin (1:ℝ) (Set.Iio 1))
        (Metric.ball θ0 δ) := by
  set w := Complex.exp ((θ0 : ℂ) * Complex.I) with hw
  obtain ⟨ε, hε, g, hgd, hge, c, hc⟩ := F_local D hD w (Complex.exp_ne_zero _) hw1 hG
  refine ⟨ε, hε, g, hgd, hge, c, ε / 4, by positivity, ?_⟩
  have hK : Metric.closedBall w (ε/2) ⊆ Metric.ball w ε :=
    Metric.closedBall_subset_ball (by linarith)
  have huc := (isCompact_closedBall w (ε/2)).uniformContinuousOn_of_continuous
    (hgd.continuousOn.mono hK)
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨ρ, hρ, hgρ⟩ := huc η hη
  set m := min (ε / 4) (ρ / 2) with hm
  have hm0 : 0 < m := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show 1 - min m 1 < 1 by
    have := lt_min hm0 one_pos; linarith)] with r hr
  intro θ hθ
  have hr0 : 0 ≤ r := by have := min_le_right m 1; linarith [hr.1]
  have hr1 : r < 1 := hr.2
  have h1r : 1 - r < m := by have := min_le_left m 1; linarith [hr.1]
  set e := Complex.exp ((θ : ℂ) * Complex.I) with he
  have hne : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set z := (r : ℂ) * e with hz
  have hze : dist z e = 1 - r := by
    rw [dist_eq_norm, hz, show (r:ℂ) * e - e = ((r:ℂ) - 1) * e by ring, norm_mul, hne,
      mul_one, show (r:ℂ) - 1 = ((r - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonpos (by linarith)]
    ring
  have hew : dist e w ≤ |θ - θ0| := by
    rw [dist_eq_norm, he, hw]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ0)
    rw [Real.norm_eq_abs] at this
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((θ0 : ℂ) * Complex.I)‖
        = ‖Complex.exp (Complex.I * ((θ - θ0 : ℝ) : ℂ)) - 1‖ := by
          rw [show Complex.exp ((θ : ℂ) * Complex.I) =
            Complex.exp (Complex.I * ((θ - θ0 : ℝ) : ℂ)) *
            Complex.exp ((θ0 : ℂ) * Complex.I) by rw [← Complex.exp_add]; push_cast; ring_nf,
            ← sub_one_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ |θ - θ0| := this
  have hθ' : |θ - θ0| < ε / 4 := by rw [Metric.mem_ball, Real.dist_eq] at hθ; exact hθ
  have hmε : m ≤ ε / 4 := min_le_left _ _
  have hmρ : m ≤ ρ / 2 := min_le_right _ _
  have heK : e ∈ Metric.closedBall w (ε/2) := by
    rw [Metric.mem_closedBall]; linarith
  have hzK : z ∈ Metric.closedBall w (ε/2) := by
    rw [Metric.mem_closedBall]
    have := dist_triangle z e w
    linarith
  have hz1 : z ∈ Metric.ball (0:ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hz, norm_mul, hne, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact hr1
  have hFr : Fr r θ = g z + c := by
    rw [Fr_eq]
    exact hc z ⟨hK hzK, hz1⟩
  rw [hFr, dist_add_right]
  apply hgρ e heK z hzK
  rw [dist_comm, hze]; linarith

/-- Good angles: `e^{iθ} ≠ 1` and `G(e^{iθ}) ≠ 0`. -/
def Prove2MeLiTinyGrowth.goodSet : Set ℝ :=
  {θ : ℝ | Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 ∧
    analyticFactor (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0}

/-- Near a good angle, `fB = g(e^{iθ}) + c` and `Fr r → fB` uniformly. -/
theorem Prove2MeLiTinyGrowth.fB_local (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (θ0 : ℝ)
    (hw1 : Complex.exp ((θ0 : ℂ) * Complex.I) ≠ 1)
    (hG : analyticFactor (Complex.exp ((θ0 : ℂ) * Complex.I)) ≠ 0) :
    ∃ ε > 0, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball (Complex.exp ((θ0 : ℂ) * Complex.I)) ε) ∧
      (∀ z ∈ Metric.ball (Complex.exp ((θ0 : ℂ) * Complex.I)) ε,
        Complex.exp (g z) = analyticFactor z) ∧
      ∃ c : ℂ, ∃ δ > 0, (∀ θ ∈ Metric.ball θ0 δ,
        fB θ = g (Complex.exp ((θ : ℂ) * Complex.I)) + c) ∧
        TendstoUniformlyOn (fun r θ => Fr r θ) fB (nhdsWithin (1:ℝ) (Set.Iio 1))
          (Metric.ball θ0 δ) := by
  obtain ⟨ε, hε, g, hgd, hge, c, δ, hδ, hU⟩ := Fr_unif_local D hD θ0 hw1 hG
  have heq : ∀ θ ∈ Metric.ball θ0 δ, fB θ = g (Complex.exp ((θ : ℂ) * Complex.I)) + c := by
    intro θ hθ
    have := hU.tendsto_at hθ
    unfold fB
    exact this.limUnder_eq
  refine ⟨ε, hε, g, hgd, hge, c, δ, hδ, heq, ?_⟩
  refine hU.congr_right ?_
  intro θ hθ
  exact (heq θ hθ).symm

theorem Prove2MeLiTinyGrowth.Fr_locUnif (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) :
    TendstoLocallyUniformlyOn (fun r θ => Fr r θ) fB (nhdsWithin (1:ℝ) (Set.Iio 1)) goodSet := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro θ0 hθ0
  obtain ⟨ε, hε, g, hgd, hge, c, δ, hδ, heq, hU⟩ := fB_local D hD θ0 hθ0.1 hθ0.2
  exact ⟨Metric.ball θ0 δ, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds θ0 hδ), hU⟩

theorem Prove2MeLiTinyGrowth.goodSet_open : IsOpen goodSet := by
  have hc : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
  rw [isOpen_iff_mem_nhds]
  intro θ0 hθ0
  obtain ⟨h1, h2⟩ := hθ0
  have hd := analyticFactor_differentiableAt _ (Complex.exp_ne_zero _) h1
  have hev1 : ∀ᶠ θ : ℝ in nhds θ0, Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 :=
    hc.continuousAt.eventually_ne h1
  have hev2 : ∀ᶠ θ : ℝ in nhds θ0, analyticFactor (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 :=
    (ContinuousAt.comp (g := analyticFactor)
      (f := fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) (x := θ0)
      hd.continuousAt hc.continuousAt).eventually_ne h2
  filter_upwards [hev1, hev2] with θ a b
  exact ⟨a, b⟩

/-- Angles whose mapped point is not a zeta zero are good. -/
theorem Prove2MeLiTinyGrowth.good_of_zeta_ne (θ : ℝ) (hθ : Real.sin (θ / 2) ≠ 0)
    (hz : riemannZeta (1/2 + ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ) *
      Complex.I) ≠ 0) : θ ∈ goodSet := by
  have hinv := inv_one_sub_exp θ hθ
  have hz1 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
    intro h
    rw [h, sub_self, inv_zero] at hinv
    have := congrArg Complex.re hinv
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, Complex.div_ofNat_re, Complex.one_re] at this
    norm_num at this
  refine ⟨hz1, ?_⟩
  rw [analyticFactor_eq _ (Complex.exp_ne_zero _) hz1, hinv]
  refine mul_ne_zero ?_ ?_
  · intro h; have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.div_ofNat_re,
      Complex.one_re] at this
    norm_num at this
  · rwa [mul_comm Complex.I]

/-- eq. (14)-(16) for the boundary function `fB`. -/
theorem Prove2MeLiTinyGrowth.fB_slope (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (θ : ℝ)
    (hθg : θ ∈ goodSet) (hθ : Real.sin (θ / 2) ≠ 0)
    (ht : 2 ≤ Real.cos (θ / 2) / (2 * Real.sin (θ / 2)))
    (hz : riemannZeta (1/2 + ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ) *
      Complex.I) ≠ 0) :
    ∃ v : ℝ, HasDerivAt (fun x : ℝ => (fB x).im) v θ ∧
      ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2))) ^ 2 + 1/4) *
        (Real.log ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2))) / 2) - 5 - Real.log Real.pi) / 2
          ≤ v := by
  obtain ⟨ε, hε, g, hgd, hge, c, δ, hδ, heq, -⟩ := fB_local D hD θ hθg.1 hθg.2
  obtain ⟨v, hv, hvle⟩ := boundary_slope θ hθ ht hz ε hε g hgd hge
  refine ⟨v, ?_, hvle⟩
  have hv' := hv.add_const c.im
  refine hv'.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds θ hδ] with x hx
  rw [heq x hx, Complex.add_im]

/-- Mean value step for (23): derivative `≥ m` on `[a,b]` gives increment `≥ m (b-a)`. -/
theorem Prove2MeLiTinyGrowth.incr_of_deriv (f : ℝ → ℝ) (a b m : ℝ) (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, ∃ v, HasDerivAt f v x ∧ m ≤ v) : m * (b - a) ≤ f b - f a := by
  have hcont : ContinuousOn f (Set.Icc a b) := fun x hx =>
    (hf x hx).choose_spec.1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := fun x hx =>
    (hf x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
  have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b) hcont hdiff (C := m)
    (fun x hx => by
      obtain ⟨v, hv, hmv⟩ := hf x (interior_subset hx)
      rw [hv.deriv]; exact hmv)
    a (Set.left_mem_Icc.mpr hab) b (Set.right_mem_Icc.mpr hab) hab
  linarith

/-- eq. (16): numeric slope bound for `t ≥ T ≥ e^{18}`. -/
theorem Prove2MeLiTinyGrowth.slope_numeric (T t : ℝ) (hT : Real.exp 18 ≤ T) (ht : T ≤ t) :
    T ^ 2 * Real.log T / 4 ≤ (t ^ 2 + 1/4) * (Real.log (t / 2) - 5 - Real.log Real.pi) / 2 := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hlT : 18 ≤ Real.log T := by
    rw [← Real.log_exp 18]; exact Real.log_le_log (Real.exp_pos _) hT
  have hpi : Real.log Real.pi ≤ 3 := by
    have := Real.log_le_sub_one_of_pos Real.pi_pos; linarith [Real.pi_lt_four]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hlt : Real.log (t / 2) = Real.log t - Real.log 2 := Real.log_div (by linarith) (by norm_num)
  have hlTt : Real.log T ≤ Real.log t := Real.log_le_log hT0 ht
  have hk : Real.log T / 2 ≤ Real.log (t / 2) - 5 - Real.log Real.pi := by linarith
  have hsq : T ^ 2 ≤ t ^ 2 + 1/4 := by nlinarith
  have hpos : 0 ≤ Real.log T / 2 := by linarith
  calc T ^ 2 * Real.log T / 4 = T ^ 2 * (Real.log T / 2) / 2 := by ring
    _ ≤ (t ^ 2 + 1/4) * (Real.log (t / 2) - 5 - Real.log Real.pi) / 2 := by
      have := mul_le_mul hsq hk hpos (by positivity)
      linarith

theorem Prove2MeLiTinyGrowth.sin_half_pos (x : ℝ) (hx0 : 0 < x) (hx : x < 2 * Real.pi) :
    0 < Real.sin (x / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem Prove2MeLiTinyGrowth.uniform_close (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (K : Set ℝ)
    (hK : IsCompact K) (hKg : K ⊆ goodSet) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ θ ∈ K, ‖Fr r θ - fB θ‖ < ε := by
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact goodSet_open).mp
    (Fr_locUnif D hD) K hKg hK
  have h1 := Metric.tendstoUniformlyOn_iff.mp hU ε hε
  have h2 : ∀ᶠ r in nhdsWithin (1:ℝ) (Set.Iio 1), r ∈ Set.Ioo (0:ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨r, hr, hr2⟩ := (h1.and h2).exists
  refine ⟨r, hr2.1.le, hr2.2, fun θ hθ => ?_⟩
  have := hr θ hθ
  rw [dist_comm, dist_eq_norm] at this
  exact this

theorem Prove2MeLiTinyGrowth.arc_t (T x : ℝ) (hT : 1 ≤ T)
    (hx : x ∈ Set.Icc (2 * Real.arctan (1 / (2 * (2 * T)))) (2 * Real.arctan (1 / (2 * T)))) :
    0 < x ∧ x < Real.pi ∧ T ≤ Real.cos (x / 2) / (2 * Real.sin (x / 2)) ∧
      Real.cos (x / 2) / (2 * Real.sin (x / 2)) ≤ 2 * T := by
  obtain ⟨h1, h2⟩ := hx
  have hTp : 0 < T := by linarith
  have ha1 : 0 < Real.arctan (1 / (2 * (2 * T))) := Real.arctan_pos.mpr (by positivity)
  have ha2 : Real.arctan (1 / (2 * T)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hx0 : 0 < x := by linarith
  have hxpi : x < Real.pi := by linarith
  have hlo : Real.arctan (1 / (2 * (2 * T))) ≤ x / 2 := by linarith
  have hhi : x / 2 ≤ Real.arctan (1 / (2 * T)) := by linarith
  have hneg : -(Real.pi / 2) < Real.arctan (1 / (2 * (2 * T))) := Real.neg_pi_div_two_lt_arctan _
  have htan1 : 1 / (2 * (2 * T)) ≤ Real.tan (x / 2) := by
    have := Real.strictMonoOn_tan.monotoneOn
      (a := Real.arctan (1 / (2 * (2 * T)))) (b := x / 2)
      ⟨hneg, by linarith⟩ ⟨by linarith, by linarith⟩ hlo
    rwa [Real.tan_arctan] at this
  have htan2 : Real.tan (x / 2) ≤ 1 / (2 * T) := by
    have := Real.strictMonoOn_tan.monotoneOn
      (a := x / 2) (b := Real.arctan (1 / (2 * T)))
      ⟨by linarith, by linarith⟩ ⟨by linarith, ha2⟩ hhi
    rwa [Real.tan_arctan] at this
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (x / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.tan_eq_sin_div_cos] at htan1 htan2
  refine ⟨hx0, hxpi, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    rw [div_le_div_iff₀ hc (by positivity)] at htan2
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    rw [div_le_div_iff₀ (by positivity) hc] at htan1
    nlinarith

theorem Prove2MeLiTinyGrowth.fB_incr (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (T θ h : ℝ)
    (hT : Real.exp 18 ≤ T) (h0 : 0 ≤ h)
    (hseg : Set.Icc θ (θ + h) ⊆
      Set.Icc (2 * Real.arctan (1 / (2 * (2 * T)))) (2 * Real.arctan (1 / (2 * T))))
    (hz : ∀ y ∈ Set.Icc θ (θ + h),
      riemannZeta (1/2 + ((Real.cos (y / 2) / (2 * Real.sin (y / 2)) : ℝ) : ℂ) *
        Complex.I) ≠ 0) :
    T ^ 2 * Real.log T / 4 * h ≤ (fB (θ + h)).im - (fB θ).im := by
  have hT1 : 1 ≤ T := le_trans (by have := Real.add_one_le_exp 18; linarith) hT
  have := incr_of_deriv (fun x => (fB x).im) θ (θ + h) (T ^ 2 * Real.log T / 4) (by linarith) ?_
  · simpa using this
  intro y hy
  obtain ⟨hy0, hypi, hty, -⟩ := arc_t T y hT1 (hseg hy)
  have hs : Real.sin (y / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hT2 : 2 ≤ T := le_trans (by have := Real.add_one_le_exp 18; linarith) hT
  obtain ⟨v, hv, hvle⟩ := fB_slope D hD y (good_of_zeta_ne y hs (hz y hy)) hs
    (by linarith) (hz y hy)
  exact ⟨v, hv, (slope_numeric T _ hT hty).trans hvle⟩

theorem Prove2MeLiTinyGrowth.zero_free_starts' (a b h η : ℝ) (Z : Finset ℝ) (hη : 0 ≤ η)
    (hh : 0 ≤ h) :
    ENNReal.ofReal ((b - a) - Z.card * (h + 2 * η)) ≤
      MeasureTheory.volume (Set.Icc a b \ ⋃ z ∈ Z, Set.Ioo (z - h - η) (z + η)) := by
  have h1 := zero_free_starts a b (h + 2 * η) (Z.image (fun z => z + η))
  refine le_trans ?_ (h1.trans (MeasureTheory.measure_mono ?_))
  · have hc : ((Z.image (fun z => z + η)).card : ℝ) ≤ Z.card := by
      exact_mod_cast Finset.card_image_le
    calc ENNReal.ofReal ((b - a) - Z.card * (h + 2 * η))
        ≤ ENNReal.ofReal ((b - a) - ((Z.image (fun z => z + η)).card : ℝ) * (h + 2 * η)) := by
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ h + 2 * η := by linarith
          nlinarith
      _ = ENNReal.ofReal (b - a) - ENNReal.ofReal
            (((Z.image (fun z => z + η)).card : ℝ) * (h + 2 * η)) :=
          ENNReal.ofReal_sub _ (by positivity)
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  · intro x ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    simp only [Set.mem_iUnion, not_exists] at hx2 ⊢
    intro z hz hxz
    exact hx2 (z + η) (Finset.mem_image_of_mem _ hz) ⟨by linarith [hxz.1], by linarith [hxz.2]⟩

theorem Prove2MeLiTinyGrowth.vol_numeric (C₀ T κ h a b c V : ℝ) (hC₀ : 0 < C₀)
    (hκ : κ = 1 / (40 * C₀)) (hT1 : 1 ≤ T) (hlog : 18 ≤ Real.log T)
    (hTbig : 30 * κ ≤ T * Real.log T) (hh : h = κ / (T ^ 2 * Real.log T))
    (hcard : c ≤ C₀ * T * Real.log T) (harc : 1 / (5 * T) ≤ b - a)
    (hV : (b - h - a) - c * (h + 2 * (h / 2)) ≤ V) : 1 / (10 * T) ≤ V := by
  have hTpos : 0 < T := by linarith
  have hL : 0 < Real.log T := by linarith
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have h1 : h ≤ 1 / (30 * T) := by
    rw [hh, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : c * (2 * h) ≤ 1 / (20 * T) := by
    have : c * (2 * h) ≤ C₀ * T * Real.log T * (2 * h) := by
      apply mul_le_mul_of_nonneg_right hcard; rw [hh]; positivity
    refine this.trans (le_of_eq ?_)
    rw [hh, hκ]; field_simp; ring
  have h3 : 1 / (10 * T) + 1 / (30 * T) + 1 / (20 * T) ≤ 1 / (5 * T) := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  nlinarith

theorem Prove2MeLiTinyGrowth.lower_core (D : ℝ) (hD : ∀ n, ‖coef n‖ ≤ D) (C₀ T : ℝ)
    (hC₀ : 0 < C₀)
    (hT : Real.exp 18 ≤ T) (hTbig : 30 * (1 / (40 * C₀)) ≤ T * Real.log T) (Z : Finset ℝ)
    (hZ : ∀ θ ∈ Set.Icc (2 * Real.arctan (1 / (2 * (2 * T)))) (2 * Real.arctan (1 / (2 * T))),
      riemannZeta (1/2 + ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ) *
        Complex.I) = 0 → θ ∈ Z) (hcard : (Z.card : ℝ) ≤ C₀ * T * Real.log T) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (1 / (40 * C₀)) ^ 2 / (200 * T) ≤
      transMod r ((1 / (40 * C₀)) / (T ^ 2 * Real.log T)) := by
  set κ : ℝ := 1 / (40 * C₀) with hκ
  have hκpos : 0 < κ := by positivity
  have hT1 : 1 ≤ T := le_trans (by have := Real.add_one_le_exp 18; linarith) hT
  have hTpos : 0 < T := by linarith
  have hlog : 18 ≤ Real.log T := by
    rw [← Real.log_exp 18]; exact Real.log_le_log (Real.exp_pos _) hT
  set h : ℝ := κ / (T ^ 2 * Real.log T) with hh
  have hhpos : 0 < h := by positivity
  set a := 2 * Real.arctan (1 / (2 * (2 * T))) with ha
  set b := 2 * Real.arctan (1 / (2 * T)) with hb
  set E : Set ℝ := Set.Icc a (b - h) \ ⋃ z ∈ Z, Set.Ioo (z - h - h / 2) (z + h / 2) with hE
  have hEc : IsCompact E := by
    apply isCompact_Icc.diff
    exact isOpen_biUnion (fun z _ => isOpen_Ioo)
  have hEseg : ∀ θ ∈ E, Set.Icc θ (θ + h) ⊆ Set.Icc a b := by
    intro θ hθ y hy
    exact ⟨by linarith [hθ.1.1, hy.1], by linarith [hθ.1.2, hy.2]⟩
  have hEz : ∀ θ ∈ E, ∀ y ∈ Set.Icc θ (θ + h),
      riemannZeta (1/2 + ((Real.cos (y / 2) / (2 * Real.sin (y / 2)) : ℝ) : ℂ) *
        Complex.I) ≠ 0 := by
    intro θ hθ y hy hzero
    have hyZ := hZ y (hEseg θ hθ hy) hzero
    apply hθ.2
    simp only [Set.mem_iUnion]
    exact ⟨y, hyZ, by linarith [hy.2], by linarith [hy.1]⟩
  have hgood : ∀ θ ∈ E, ∀ y ∈ Set.Icc θ (θ + h), y ∈ goodSet := by
    intro θ hθ y hy
    obtain ⟨hy0, hypi, -, -⟩ := arc_t T y hT1 (hEseg θ hθ hy)
    exact good_of_zeta_ne y (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      (hEz θ hθ y hy)
  set K : Set ℝ := E ∪ (fun x => x + h) '' E with hK
  have hKc : IsCompact K := hEc.union (hEc.image (by fun_prop))
  have hKg : K ⊆ goodSet := by
    rintro y (hy | ⟨θ, hθ, rfl⟩)
    · exact hgood y hy y ⟨le_rfl, by linarith⟩
    · exact hgood θ hθ _ ⟨by linarith, le_rfl⟩
  obtain ⟨r, hr0, hr1, hr⟩ := uniform_close D hD K hKc hKg (κ / 80) (by positivity)
  refine ⟨r, hr0, hr1, ?_⟩
  have hinc : ∀ θ ∈ E, 9 * κ / 40 ≤ (Fr r (θ + h)).im - (Fr r θ).im := by
    intro θ hθ
    have h1 := fB_incr D hD T θ h hT hhpos.le (hEseg θ hθ) (hEz θ hθ)
    have h2 : T ^ 2 * Real.log T / 4 * h = κ / 4 := by
      rw [hh]; field_simp
    have e1 := hr θ (Or.inl hθ)
    have e2 := hr (θ + h) (Or.inr ⟨θ, hθ, rfl⟩)
    have i1 := (Complex.abs_im_le_norm (Fr r θ - fB θ)).trans e1.le
    have i2 := (Complex.abs_im_le_norm (Fr r (θ + h) - fB (θ + h))).trans e2.le
    rw [Complex.sub_im, abs_le] at i1 i2
    linarith
  have hEsub : E ⊆ Set.Ioc (-Real.pi) Real.pi := by
    intro θ hθ
    obtain ⟨h0, hpi, -, -⟩ := arc_t T θ hT1 (hEseg θ hθ ⟨le_rfl, by linarith⟩)
    exact ⟨by linarith [Real.pi_pos], hpi.le⟩
  have hmain := transMod_ge_of_im D hD r hr0 hr1 h E hEc.isClosed.measurableSet hEsub
    (9 * κ / 40) (by positivity) hinc
  have hvol : 1 / (10 * T) ≤ (MeasureTheory.volume E).toReal := by
    have hm := zero_free_starts' a (b - h) h (h / 2) Z (by positivity) hhpos.le
    have hfin : MeasureTheory.volume E ≠ ⊤ := hEc.measure_lt_top.ne
    have hV := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hm
    exact vol_numeric C₀ T κ h a b Z.card _ hC₀ hκ hT1 hlog hTbig hh hcard
      (arc_length T hT1) hV
  calc κ ^ 2 / (200 * T) ≤ (9 * κ / 40) ^ 2 * (1 / (10 * T)) := by
        rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
    _ ≤ (9 * κ / 40) ^ 2 * (MeasureTheory.volume E).toReal := by gcongr
    _ ≤ _ := hmain

theorem Prove2MeLiTinyGrowth.div_ge_one (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R))
    (hc : f c ≠ 0) (hR : 0 ≤ R) (u : ℂ) (hu : u ∈ Metric.closedBall c R) (hfu : f u = 0) :
    1 ≤ MeromorphicOn.divisor f (Metric.closedBall c R) u := by
  rw [MeromorphicOn.divisor_apply hf.meromorphicOn hu, (hf u hu).meromorphicOrderAt_eq]
  have htop : analyticOrderAt f u ≠ ⊤ := by
    intro h
    rw [analyticOrderAt_eq_top] at h
    have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall c R).isPreconnected hu h (Metric.mem_closedBall_self hR)
    exact hc this
  have h0 : analyticOrderAt f u ≠ 0 := by
    rw [Ne, analyticOrderAt_eq_zero, not_or, not_not, not_not]; exact ⟨hf u hu, hfu⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn] at h0 ⊢
  have : n ≠ 0 := by rintro rfl; exact h0 rfl
  simp
  omega

/-- Jensen-type zero counting: zeros in `closedBall c r` of `f` analytic on
`closedBall c R`, with `|f| ≤ M` on the circle. -/
theorem Prove2MeLiTinyGrowth.jensen_count (f : ℂ → ℂ) (c : ℂ) (R r M : ℝ) (hr : 0 < r)
    (hrR : r < R) (hM1 : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall c R)) (hc : f c ≠ 0)
    (hM : ∀ z ∈ Metric.sphere c R, ‖f z‖ ≤ M) (S : Finset ℂ)
    (hS : ∀ u ∈ S, u ∈ Metric.closedBall c r ∧ f u = 0) :
    (S.card : ℝ) * Real.log (R / r) ≤ Real.log M - Real.log ‖f c‖ := by
  have hR : 0 < R := hr.trans hrR
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall c |R|) := by rwa [abs_of_pos hR]
  have hJ := AnalyticOnNhd.circleAverage_log_norm hR.ne' hf' hc
  rw [abs_of_pos hR] at hJ
  set D := MeromorphicOn.divisor f (Metric.closedBall c R) with hD
  have hint : CircleIntegrable (fun x => Real.log ‖f x‖) c R :=
    MeromorphicOn.circleIntegrable_log_norm (fun z hz =>
      (hf z (Metric.sphere_subset_closedBall (by rwa [abs_of_pos hR] at hz))).meromorphicAt)
  have hle : Real.circleAverage (fun x => Real.log ‖f x‖) c R ≤ Real.log M := by
    apply Real.circleAverage_mono_on_of_le_circle hint
    intro z hz
    rw [abs_of_pos hR] at hz
    by_cases h0 : ‖f z‖ = 0
    · simp only [h0, Real.log_zero]; exact Real.log_nonneg hM1
    · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) (hM z hz)
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  set g : ℂ → ℝ := fun u => (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹) with hg
  have hgnn : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : D u = 0
    · simp [hg, hu]
    · have hu' : u ∈ Metric.closedBall c R := D.supportWithinDomain hu
      have h0 : (0:ℝ) ≤ D u := by
        exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u)
      apply mul_nonneg h0
      by_cases hcu : ‖c - u‖ = 0
      · simp [hcu]
      · apply Real.log_nonneg
        have hpos : 0 < ‖c - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcu)
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hu'
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
  have hsupp : Function.support g ⊆ ↑(hfin.toFinset ∪ S) := by
    intro u hu
    simp only [Function.mem_support, hg] at hu
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
    left; intro h; apply hu; simp [h]
  rw [finsum_eq_sum_of_support_subset g hsupp] at hJ
  have hsub : ∑ u ∈ S, g u ≤ ∑ u ∈ hfin.toFinset ∪ S, g u :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun u _ _ => hgnn u)
  have hS2 : (S.card : ℝ) * Real.log (R / r) ≤ ∑ u ∈ S, g u := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨hur, hfu⟩ := hS u hu
    have hD1 : (1:ℝ) ≤ D u := by
      exact_mod_cast div_ge_one f c R hf hc hR.le u
        (Metric.closedBall_subset_closedBall hrR.le hur) hfu
    have hcu : 0 < ‖c - u‖ := by
      rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hc hfu
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub] at hur
    have hl : Real.log (R / r) ≤ Real.log (R * ‖c - u‖⁻¹) := by
      rw [← div_eq_mul_inv]
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_left hR.le hcu hur
    have hl0 : 0 ≤ Real.log (R / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
    calc Real.log (R / r) = 1 * Real.log (R / r) := (one_mul _).symm
      _ ≤ (D u : ℝ) * Real.log (R * ‖c - u‖⁻¹) := by
        apply mul_le_mul hD1 hl hl0 (by linarith)
  linarith

theorem Prove2MeLiTinyGrowth.cpow_diff (s : ℂ) (hs : 0 < s.re) (a x : ℝ) (ha : 1 ≤ a)
    (hx : a ≤ x) (hx2 : x ≤ a + 1) :
    ‖(a:ℂ)^(-s) - (x:ℂ)^(-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
  have hs0 : -s ≠ 0 := by intro h; rw [neg_eq_zero] at h; rw [h] at hs; simp at hs
  have hder : ∀ y ∈ Set.Icc a (a + 1), HasDerivWithinAt (fun y : ℝ => (y:ℂ)^(-s))
      (-s * (y:ℂ)^(-s - 1)) (Set.Icc a (a + 1)) y := by
    intro y hy
    exact (hasDerivAt_ofReal_cpow_const (by linarith [hy.1]) hs0).hasDerivWithinAt
  have hbd : ∀ y ∈ Set.Icc a (a + 1), ‖-s * (y:ℂ)^(-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro y hy
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1])]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by linarith)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc a (a + 1))
    (x := x) (y := a) ⟨hx, hx2⟩ ⟨le_rfl, by linarith⟩
  refine this.trans ?_
  have h1 : ‖a - x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h2 : 0 ≤ ‖s‖ * a ^ (-s.re - 1) := by positivity
  nlinarith

theorem Prove2MeLiTinyGrowth.term_bound (s : ℂ) (hs : 0 < s.re) (hs1 : s ≠ 1) (a : ℝ)
    (ha : 1 ≤ a) :
    ‖(a:ℂ)^(-s) - ((((a + 1 : ℝ) : ℂ))^(1 - s) - (a:ℂ)^(1 - s)) / (1 - s)‖ ≤
      ‖s‖ * a ^ (-s.re - 1) := by
  have hI := integral_cpow (a := a) (b := a + 1) (r := -s) (Or.inr ⟨by
    intro h; apply hs1; linear_combination -h, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)
  rw [show -s + 1 = 1 - s by ring] at hI
  rw [← hI]
  have hint : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) MeasureTheory.volume a (a + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr (by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]))
  have hc : (a:ℂ)^(-s) = ∫ x in a..(a + 1), (a:ℂ)^(-s) := by
    simp
  rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const hint]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := ‖s‖ * a ^ (-s.re - 1)) (f := fun x : ℝ => (a:ℂ)^(-s) - (x:ℂ)^(-s)) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact cpow_diff s hs a x ha hx.1.le hx.2)
  simpa using this

/-- Polynomial growth of `ζ` in the strip `1/10 ≤ Re s ≤ 4`. -/
noncomputable def Prove2MeLiTinyGrowth.termA (s : ℂ) (n : ℕ) : ℂ :=
  (((n:ℝ) + 1 : ℝ) : ℂ)^(-s) -
    (((((n:ℝ) + 1) + 1 : ℝ) : ℂ)^(1 - s) - (((n:ℝ) + 1 : ℝ) : ℂ)^(1 - s)) / (1 - s)

theorem Prove2MeLiTinyGrowth.termA_diff (n : ℕ) (U : Set ℂ) (hU : ∀ z ∈ U, z ≠ 1) :
    DifferentiableOn ℂ (fun z => termA z n) U := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold termA
  have h1 : (1:ℂ) - z ≠ 0 := sub_ne_zero.mpr (hU z hz).symm
  have hp : ∀ x : ℝ, 0 < x → ((x:ℂ)) ≠ 0 := fun x hx => by exact_mod_cast hx.ne'
  apply DifferentiableAt.sub
  · apply DifferentiableAt.const_cpow (by fun_prop)
    left; exact hp _ (by positivity)
  · apply DifferentiableAt.div _ (by fun_prop) h1
    apply DifferentiableAt.sub
    · apply DifferentiableAt.const_cpow (by fun_prop); left; exact hp _ (by positivity)
    · apply DifferentiableAt.const_cpow (by fun_prop); left; exact hp _ (by positivity)

/-- The case `Re s > 1`: `Σ n^{-s} = ζ(s)` and the telescoping part sums to `1/(s-1)`. -/
theorem Prove2MeLiTinyGrowth.series_eq_gt_one (s : ℂ) (hs : 1 < s.re) :
    HasSum (termA s) (riemannZeta s - 1 / (s - 1)) := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have h1s : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  set p : ℕ → ℂ := fun n => (((n:ℝ) + 1 : ℝ) : ℂ)^(-s) with hp
  set b : ℕ → ℂ := fun n => (((n:ℝ) + 1 : ℝ) : ℂ)^(1 - s) with hb
  have hpz : HasSum p (riemannZeta s) := by
    have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
      (Complex.summable_one_div_nat_cpow).mpr hs
    have := (hasSum_nat_add_iff' 1).mpr (zeta_eq_tsum_one_div_nat_cpow hs ▸ hsum.hasSum)
    have hfun : p = fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s := by
      ext n; simp [hp, Complex.cpow_neg]
    have hval : riemannZeta s - ∑ i ∈ Finset.range 1, 1 / (i:ℂ)^s = riemannZeta s := by
      simp [Complex.zero_cpow hs0]
    rw [hfun]; rw [hval] at this; exact this
  have hterm : ∀ n, termA s n = p n - (b (n + 1) - b n) / (1 - s) := by
    intro n; simp [termA, hp, hb]
  have hsA : Summable (termA s) := by
    have hK := (Real.summable_nat_rpow (p := -s.re - 1)).mpr (by linarith)
    have hK' : Summable (fun n : ℕ => ‖s‖ * ((n:ℝ) + 1) ^ (-s.re - 1)) := by
      apply Summable.mul_left; exact_mod_cast (summable_nat_add_iff 1).mpr hK
    refine Summable.of_norm_bounded hK' (fun n => ?_)
    exact term_bound s (by linarith) hs1 ((n:ℝ) + 1) (by linarith [n.cast_nonneg (α := ℝ)])
  have hD : Summable (fun n => b (n + 1) - b n) := by
    have : (fun n => b (n + 1) - b n) = fun n => (1 - s) * (p n - termA s n) := by
      ext n; rw [hterm n]; field_simp; ring
    rw [this]; exact (hpz.summable.sub hsA).mul_left _
  have hlim : Filter.Tendsto b Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : (fun n : ℕ => ‖b n‖) = fun n : ℕ => ((n:ℝ) + 1) ^ (-(s.re - 1)) := by
      ext n
      rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 1; simp
    rw [h1]
    have h2 : Filter.Tendsto (fun n : ℕ => (n:ℝ) + 1) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_neg_atTop (by linarith)).comp h2
  have hDsum : HasSum (fun n => b (n + 1) - b n) (-1) := by
    have h1 := hD.hasSum.tendsto_sum_nat
    simp only [Finset.sum_range_sub] at h1
    have h2 : Filter.Tendsto (fun n => b n - b 0) Filter.atTop (nhds (0 - b 0)) :=
      hlim.sub_const _
    have hb0 : b 0 = 1 := by simp [hb]
    have := tendsto_nhds_unique h1 h2
    rw [hb0, zero_sub] at this
    rw [← this]
    exact hD.hasSum
  have hfun2 : termA s = fun n => p n - (b (n + 1) - b n) / (1 - s) := funext hterm
  have hv : riemannZeta s - 1 / (s - 1) = riemannZeta s - (-1) / (1 - s) := by
    congr 1; rw [div_eq_div_iff (sub_ne_zero.mpr hs1) h1s]; ring
  rw [hfun2, hv]
  exact hpz.sub (hDsum.div_const (1 - s))

/-- `ζ(s) - 1/(s-1) = Σ termA s n` on `Re s > 0`, `Im s > 1` (analytic continuation). -/
theorem Prove2MeLiTinyGrowth.series_eq (s : ℂ) (hs : 0 < s.re) (hi : 1 < s.im) :
    HasSum (termA s) (riemannZeta s - 1 / (s - 1)) := by
  set σ := s.re with hσ
  set R0 := s.re + 2
  set Y := s.im + 1
  set U : Set ℂ := {z | σ / 2 < z.re ∧ z.re < R0 ∧ 1 < z.im ∧ z.im < Y} with hU
  have hUo : IsOpen U := by
    apply IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
    apply IsOpen.inter (isOpen_lt Complex.continuous_re continuous_const)
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hUc : Convex ℝ U := by
    have := ((convex_halfSpace_re_gt (σ / 2)).inter (convex_halfSpace_re_lt R0)).inter
      ((convex_halfSpace_im_gt 1).inter (convex_halfSpace_im_lt Y))
    convert this using 1
    ext z; simp [hU, and_assoc]
  have hU1 : ∀ z ∈ U, z ≠ 1 := by
    intro z hz h; rw [h] at hz; simp [hU] at hz; linarith [hz.2.2.1]
  have hsU : s ∈ U := ⟨by linarith, by linarith, hi, by linarith⟩
  have hsumm : Summable (fun n : ℕ => (R0 + Y) * ((n:ℝ) + 1) ^ (-(σ / 2) - 1)) := by
    apply Summable.mul_left
    have := (Real.summable_nat_rpow (p := -(σ/2) - 1)).mpr (by linarith)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  have hbd : ∀ n : ℕ, ∀ z ∈ U, ‖termA z n‖ ≤ (R0 + Y) * ((n:ℝ) + 1) ^ (-(σ / 2) - 1) := by
    intro n z hz
    obtain ⟨h1, h2, h3, h4⟩ := hz
    refine (term_bound z (by linarith) (hU1 z ⟨h1, h2, h3, h4⟩) ((n:ℝ) + 1)
      (by linarith [n.cast_nonneg (α := ℝ)])).trans ?_
    apply mul_le_mul
    · have := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this; linarith
    · apply Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)])
      linarith
    · positivity
    · linarith
  have hf : DifferentiableOn ℂ (fun z => ∑' n, termA z n) U :=
    Complex.differentiableOn_tsum_of_summable_norm hsumm (fun n => termA_diff n U hU1) hUo hbd
  have hg : DifferentiableOn ℂ (fun z => riemannZeta z - 1 / (z - 1)) U := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hz1 := hU1 z hz
    apply DifferentiableAt.sub (differentiableAt_riemannZeta hz1)
    exact (differentiableAt_const _).div (by fun_prop) (sub_ne_zero.mpr hz1)
  set z₀ : ℂ := ⟨s.re + 3/2, s.im⟩ with hz₀
  have hz₀U : z₀ ∈ U := ⟨by simp [hz₀]; linarith, by simp [hz₀, R0]; norm_num,
    by simp [hz₀]; linarith, by simp [hz₀, Y]⟩
  have hev : (fun z => ∑' n, termA z n) =ᶠ[nhds z₀] (fun z => riemannZeta z - 1 / (z - 1)) := by
    have hop : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hop.mem_nhds (show 1 < z₀.re by simp [hz₀]; linarith)] with z hz
    exact (series_eq_gt_one z hz).tsum_eq
  have heq := (hf.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hUo)
    hUc.isPreconnected hz₀U hev hsU
  have hsum : Summable (termA s) :=
    Summable.of_norm_bounded hsumm (fun n => hbd n s hsU)
  have heq' : ∑' n, termA s n = riemannZeta s - 1 / (s - 1) := heq
  rw [← heq']
  exact hsum.hasSum

theorem Prove2MeLiTinyGrowth.zeta_growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1/10 ≤ s.re →
    s.re ≤ 4 → 2 ≤ s.im → ‖riemannZeta s‖ ≤ C * s.im ^ 2 := by
  have hKs : Summable (fun n : ℕ => ((n:ℝ) + 1) ^ (-(11:ℝ)/10)) := by
    have := (Real.summable_nat_rpow (p := -(11:ℝ)/10)).mpr (by norm_num)
    exact_mod_cast (summable_nat_add_iff 1).mpr this
  set K := ∑' n : ℕ, ((n:ℝ) + 1) ^ (-(11:ℝ)/10) with hK
  have hK0 : 0 ≤ K := tsum_nonneg (fun n => by positivity)
  refine ⟨1 + 3 * K, by linarith, fun s h1 h2 h3 => ?_⟩
  have hs1 : s ≠ 1 := by intro h; rw [h] at h3; norm_num at h3
  have hser := series_eq s (by linarith) (by linarith)
  have hbound : ∀ n, ‖termA s n‖ ≤ ‖s‖ * ((n:ℝ) + 1) ^ (-(11:ℝ)/10) := by
    intro n
    refine (term_bound s (by linarith) hs1 ((n:ℝ) + 1)
      (by linarith [n.cast_nonneg (α := ℝ)])).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [n.cast_nonneg (α := ℝ)])
    linarith
  have hnorm : ‖riemannZeta s - 1 / (s - 1)‖ ≤ ‖s‖ * K := by
    have := hser.norm_le_of_bounded (hKs.hasSum.mul_left ‖s‖) hbound
    exact this
  have hsn : ‖s‖ ≤ s.re + s.im := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rwa [abs_of_pos (by linarith), abs_of_pos (by linarith)] at this
  have hinv : ‖1 / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    apply div_le_one_of_le₀ _ (norm_nonneg _)
    have := Complex.abs_im_le_norm (s - 1)
    simp at this
    rw [abs_of_pos (by linarith)] at this
    linarith
  have htri : ‖riemannZeta s‖ ≤ ‖riemannZeta s - 1 / (s - 1)‖ + ‖1 / (s - 1)‖ := by
    have := norm_add_le (riemannZeta s - 1 / (s - 1)) (1 / (s - 1))
    simpa using this
  have : ‖s‖ * K ≤ 3 * s.im * K := by
    apply mul_le_mul_of_nonneg_right _ hK0; linarith
  have him : s.im ≤ s.im ^ 2 := by nlinarith
  have him1 : 1 ≤ s.im ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left him hK0]

theorem Prove2MeLiTinyGrowth.zeta_sub_one_re_two (s : ℂ) (hs : s.re = 2) :
    ‖riemannZeta s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  have hb : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    simpa [Finset.sum_range_succ] using this
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) :=
    (Complex.summable_one_div_nat_cpow).mpr h1
  have ha : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℂ) ^ s) (riemannZeta s - 1) := by
    have := (hasSum_nat_add_iff' 2).mpr (zeta_eq_tsum_one_div_nat_cpow h1 ▸ hsum.hasSum)
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
    simpa [Finset.sum_range_succ, Complex.zero_cpow hs0] using this
  refine ha.norm_le_of_bounded hb (fun n => ?_)
  rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (by omega), hs]
  norm_num

theorem Prove2MeLiTinyGrowth.zeta_two_lower (s : ℂ) (hs : s.re = 2) :
    3/10 ≤ ‖riemannZeta s‖ := by
  have h := zeta_sub_one_re_two s hs
  have h2 : ‖(1:ℂ)‖ ≤ ‖riemannZeta s - 1‖ + ‖riemannZeta s‖ := by
    have := norm_sub_le (riemannZeta s) (riemannZeta s - 1)
    rw [sub_sub_cancel] at this; linarith [norm_sub_rev (riemannZeta s) (riemannZeta s - 1)]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  rw [norm_one] at h2
  nlinarith

/-- Zeros of `ζ(1/2+it)` in a unit window around `t₀`. -/
theorem Prove2MeLiTinyGrowth.zeta_window : ∃ C : ℝ, 1 ≤ C ∧ ∀ t₀ : ℝ, 10 ≤ t₀ →
    ∀ S : Finset ℝ,
    (∀ t ∈ S, |t - t₀| ≤ 1/2 ∧ riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0) →
    (S.card : ℝ) * Real.log (19/16) ≤ Real.log (C * (t₀ + 2) ^ 2) - Real.log (3/10) := by
  obtain ⟨C, hC1, hC⟩ := zeta_growth
  refine ⟨C, hC1, fun t₀ ht₀ S hS => ?_⟩
  set c : ℂ := 2 + (t₀ : ℂ) * Complex.I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = t₀ := by simp [hc]
  have hinj : Function.Injective (fun t : ℝ => (1/2 : ℂ) + (t : ℂ) * Complex.I) := by
    intro a b h
    have := congrArg Complex.im h
    simpa using this
  have hcard : ((S.image (fun t : ℝ => (1/2 : ℂ) + (t : ℂ) * Complex.I)).card) = S.card :=
    Finset.card_image_of_injective _ hinj
  have hana : AnalyticOnNhd ℂ riemannZeta (Metric.closedBall c (19/10)) := by
    have hop : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
      fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
    refine (hd.analyticOnNhd hop).mono ?_
    intro z hz h1
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 := (Complex.abs_im_le_norm (z - c)).trans hz
    rw [Complex.sub_im, hcim, h1, Complex.one_im, abs_le] at h2
    linarith
  have hJ := jensen_count riemannZeta c (19/10) (8/5) (C * (t₀ + 2) ^ 2)
    (by norm_num) (by norm_num) (by nlinarith) hana ?_ ?_
    (S.image (fun t : ℝ => (1/2 : ℂ) + (t : ℂ) * Complex.I)) ?_
  · rw [hcard] at hJ
    have h3 := zeta_two_lower c hcre
    have : Real.log (3/10) ≤ Real.log ‖riemannZeta c‖ := Real.log_le_log (by norm_num) h3
    have e : (19:ℝ)/10/(8/5) = 19/16 := by norm_num
    rw [e] at hJ
    linarith
  · intro h; have := zeta_two_lower c hcre; rw [h] at this; norm_num at this
  · intro z hz
    rw [mem_sphere_iff_norm] at hz
    have h2 := (Complex.abs_im_le_norm (z - c)).trans hz.le
    have h3 := (Complex.abs_re_le_norm (z - c)).trans hz.le
    rw [Complex.sub_im, hcim, abs_le] at h2
    rw [Complex.sub_re, hcre, abs_le] at h3
    refine (hC z (by linarith) (by linarith) (by linarith)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ht1, ht2⟩ := hS t ht
    refine ⟨?_, ht2⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖(1/2 : ℂ) + (t : ℂ) * Complex.I - c‖ ^ 2 ≤ (8/5) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hc]
      rw [abs_le] at ht1
      nlinarith
    nlinarith [norm_nonneg ((1/2 : ℂ) + (t : ℂ) * Complex.I - c)]

theorem Prove2MeLiTinyGrowth.theta_of_t (θ : ℝ) (h0 : 0 < θ) (hpi : θ < Real.pi) :
    2 * Real.arctan (1 / (2 * (Real.cos (θ / 2) / (2 * Real.sin (θ / 2))))) = θ := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have : 1 / (2 * (Real.cos (θ / 2) / (2 * Real.sin (θ / 2)))) = Real.tan (θ / 2) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  rw [this, Real.arctan_tan (by linarith) (by linarith)]
  ring

theorem Prove2MeLiTinyGrowth.tnum (C T : ℝ) (hC : 1 ≤ C) (hT : C ≤ T) (hT10 : 10 ≤ T) :
    (T + 2) * (Real.log (C * (2 * T + 3) ^ 2) - Real.log (3 / 10)) ≤
      12 * T * Real.log T := by
  have hTp : 0 < T := by linarith
  have hlC : Real.log C ≤ Real.log T := Real.log_le_log (by linarith) hT
  have hl2 : Real.log (2 * T + 3) ≤ 2 * Real.log T := by
    rw [← Real.log_rpow hTp]; apply Real.log_le_log (by linarith); norm_num; nlinarith
  have hl3 : -Real.log (3 / 10) ≤ Real.log T := by
    rw [← Real.log_inv]; apply Real.log_le_log (by norm_num); norm_num; linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  push_cast
  nlinarith

/-- Zeros of `ζ(1/2+it)`, `t ∈ [T,2T]`: at most `C₀ T log T` (by unit windows). -/
theorem Prove2MeLiTinyGrowth.t_count : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ T₁ : ℝ, 1 ≤ T₁ ∧ ∀ T ≥ T₁,
    ∀ S : Finset ℝ,
    (∀ t ∈ S, t ∈ Set.Icc T (2 * T) ∧ riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0) →
    (S.card : ℝ) ≤ C₀ * T * Real.log T := by
  obtain ⟨C, hC1, hW⟩ := zeta_window
  have hL : 0 < Real.log (19/16) := Real.log_pos (by norm_num)
  refine ⟨12 / Real.log (19/16), by positivity, max 10 C, by
    exact le_trans (by norm_num) (le_max_left _ _), fun T hT S hS => ?_⟩
  have hT10 : 10 ≤ T := le_trans (le_max_left _ _) hT
  have hTC : C ≤ T := le_trans (le_max_right _ _) hT
  set N := ⌈T⌉₊ with hN
  set B : ℝ := (Real.log (C * (2 * T + 3) ^ 2) - Real.log (3 / 10)) / Real.log (19/16) with hB
  have hsub : S ⊆ (Finset.range (N + 1)).biUnion
      (fun k : ℕ => S.filter (fun t => |t - (T + k)| ≤ 1/2)) := by
    intro t ht
    obtain ⟨⟨h1, h2⟩, -⟩ := hS t ht
    rw [Finset.mem_biUnion]
    have hnn : 0 ≤ t - T + 1/2 := by linarith
    refine ⟨⌊t - T + 1/2⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hfl := Nat.floor_le hnn
      have hNc := Nat.le_ceil T
      have : (⌊t - T + 1/2⌋₊ : ℝ) < (N : ℝ) + 1 := by linarith
      exact_mod_cast this
    · rw [Finset.mem_filter]
      refine ⟨ht, ?_⟩
      have hfl := Nat.floor_le hnn
      have hlt := Nat.lt_floor_add_one (t - T + 1/2)
      rw [abs_le]; constructor <;> linarith
  have hk : ∀ k ∈ Finset.range (N + 1),
      ((S.filter (fun t => |t - (T + k)| ≤ 1/2)).card : ℝ) ≤ B := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hkN : (k : ℝ) ≤ T + 1 := by
      have : (k : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp hk
      linarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := hW (T + k) (by linarith) (S.filter (fun t => |t - (T + k)| ≤ 1/2)) (by
      intro t ht
      rw [Finset.mem_filter] at ht
      exact ⟨ht.2, (hS t ht.1).2⟩)
    rw [hB, le_div_iff₀ hL]
    refine this.trans ?_
    have : Real.log (C * (T + k + 2) ^ 2) ≤ Real.log (C * (2 * T + 3) ^ 2) := by
      apply Real.log_le_log (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    linarith
  have hcard : (S.card : ℝ) ≤ (N + 1) * B := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range (N + 1))
      (t := fun k : ℕ => S.filter (fun t => |t - (T + k)| ≤ 1/2))
    have h3 : (S.card : ℝ) ≤ ∑ k ∈ Finset.range (N + 1),
        ((S.filter (fun t => |t - (T + k)| ≤ 1/2)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    refine h3.trans ?_
    have := Finset.sum_le_sum hk
    simpa using this
  have hB0 : 0 ≤ B := by
    have := hk 0 (by simp)
    exact le_trans (Nat.cast_nonneg _) this
  have hN1 : (N : ℝ) + 1 ≤ T + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ T by linarith)]
  have hnum := tnum C T hC1 hTC hT10
  calc (S.card : ℝ) ≤ (N + 1) * B := hcard
    _ ≤ (T + 2) * B := by gcongr
    _ = (T + 2) * (Real.log (C * (2 * T + 3) ^ 2) - Real.log (3 / 10)) /
          Real.log (19/16) := by
        rw [hB]; ring
    _ ≤ 12 * T * Real.log T / Real.log (19/16) := by gcongr
    _ = 12 / Real.log (19/16) * T * Real.log T := by ring

/-- Zero counting (classical `N(2T) ≪ T log T`), in angular form. -/
theorem Prove2MeLiTinyGrowth.zero_count : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ T₁ : ℝ, ∀ T ≥ T₁,
    ∃ Z : Finset ℝ, (∀ θ ∈ Set.Icc (2 * Real.arctan (1 / (2 * (2 * T))))
        (2 * Real.arctan (1 / (2 * T))),
      riemannZeta (1/2 + ((Real.cos (θ / 2) / (2 * Real.sin (θ / 2)) : ℝ) : ℂ) *
        Complex.I) = 0 → θ ∈ Z) ∧ (Z.card : ℝ) ≤ C₀ * T * Real.log T := by
  obtain ⟨C₀, hC₀, T₁, hT₁1, hT₁⟩ := t_count
  refine ⟨C₀, hC₀, T₁, fun T hT => ?_⟩
  set Zt : Set ℝ := {t | t ∈ Set.Icc T (2 * T) ∧ riemannZeta (1/2 + (t : ℂ) * Complex.I) = 0}
    with hZt
  have hfin : Zt.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (⌈C₀ * T * Real.log T⌉₊ + 1)
    have := hT₁ T hT S (fun t ht => hS ht)
    rw [hcard] at this
    push_cast at this
    have := Nat.le_ceil (C₀ * T * Real.log T)
    linarith
  refine ⟨hfin.toFinset.image (fun t => 2 * Real.arctan (1 / (2 * t))), ?_, ?_⟩
  · intro θ hθ hz
    obtain ⟨h0, hpi, hlo, hhi⟩ := arc_t T θ (by linarith) hθ
    rw [Finset.mem_image]
    refine ⟨_, ?_, theta_of_t θ h0 hpi⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨hlo, hhi⟩, hz⟩
  · refine le_trans ?_
      (hT₁ T hT hfin.toFinset (fun t ht => (Set.Finite.mem_toFinset hfin).mp ht))
    exact_mod_cast Finset.card_image_le

/-- Sections 1-3 ((8)-(24)): the deep lower bound. Under the coefficient bound `F` is
analytic in the disk, its boundary argument has slope `≫ T² log T` on zero-free arcs,
and by `N(2T) ≪ T log T` a set of measure `≫ 1/T` of segments of length `h_T` are zero
free, giving `M(h_T) ≥ κ²/(160 T)`; by Fatou the same holds for some `r < 1` up to a
constant loss. -/
theorem Prove2MeLiTinyGrowth.transMod_lower (A : ℝ)
    (hA : ∀ n : ℕ, 1 ≤ n → ‖coef n‖ ≤ A * (n : ℝ) ^ (-(3 : ℝ) / 4)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 1 < T ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      κ ^ 2 / (200 * T) ≤ transMod r (κ / (T ^ 2 * Real.log T)) := by
  set D : ℝ := max |A| ‖coef 0‖ with hD
  have hcD : ∀ n, ‖coef n‖ ≤ D := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact le_max_right _ _
    · have h1 := hA n hn
      have h2 : (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
      have h3 : 0 ≤ (n : ℝ) ^ (-(3 : ℝ) / 4) := by positivity
      have : A * (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ |A| := by
        calc A * (n : ℝ) ^ (-(3 : ℝ) / 4) ≤ |A| * (n : ℝ) ^ (-(3 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right (le_abs_self A) h3
          _ ≤ |A| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg A)
          _ = |A| := mul_one _
      exact (h1.trans this).trans (le_max_left _ _)
  obtain ⟨C₀, hC₀, T₁, hT₁⟩ := zero_count
  refine ⟨1 / (40 * C₀), by positivity, fun T₀ => ?_⟩
  set T : ℝ := max (max T₀ T₁) (max (Real.exp 18) (30 * (1 / (40 * C₀)) + 1)) with hTdef
  have hTe : Real.exp 18 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTk : 30 * (1 / (40 * C₀)) + 1 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT1 : 1 + 18 ≤ T := le_trans (Real.add_one_le_exp 18) hTe |>.trans' (by linarith)
  have hlog : 18 ≤ Real.log T := by
    rw [← Real.log_exp 18]; exact Real.log_le_log (Real.exp_pos _) hTe
  obtain ⟨Z, hZ, hcard⟩ := hT₁ T (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨T, le_trans (le_max_left _ _) (le_max_left _ _), by linarith, ?_⟩
  exact lower_core D hcD C₀ T hC₀ hTe (by nlinarith) Z hZ hcard

/-- The two bounds are incompatible. -/
theorem Prove2MeLiTinyGrowth.no_coef_bound (A : ℝ) :
    ¬ (∀ n : ℕ, 1 ≤ n → ‖coef n‖ ≤ A * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by
  intro hA
  obtain ⟨K, hK⟩ := transMod_upper A hA
  obtain ⟨κ, hκ, hlow⟩ := transMod_lower A hA
  set x : ℝ := 200 * (|K| + 1) * Real.sqrt κ / κ ^ 2 with hx
  set L : ℝ := x ^ 2 + 2 * κ + 1 with hL
  obtain ⟨T, hT, hT1, r, hr0, hr1, hlowT⟩ := hlow (Real.exp L)
  have hlogT : L ≤ Real.log T := by
    rw [← Real.log_exp L]
    exact Real.log_le_log (Real.exp_pos _) hT
  have hTpos : 0 < T := by linarith
  have hlogpos : 0 < Real.log T := by
    have : 0 < L := by positivity
    linarith
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hden : 0 < T ^ 2 * Real.log T := by positivity
  have hbig : 2 * κ < T ^ 2 * Real.log T := by nlinarith
  have hhpos : 0 < κ / (T ^ 2 * Real.log T) := by positivity
  have hhlt : κ / (T ^ 2 * Real.log T) < 1 / 2 := by
    rw [div_lt_iff₀ hden]; linarith
  have hup := hK r hr0 hr1 _ hhpos hhlt
  have hsq : Real.sqrt (κ / (T ^ 2 * Real.log T)) =
      Real.sqrt κ / (T * Real.sqrt (Real.log T)) := by
    rw [Real.sqrt_div hκ.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hTpos.le]
  rw [hsq] at hup
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hsl : 0 < Real.sqrt (Real.log T) := Real.sqrt_pos.mpr hlogpos
  have hxle : x ≤ Real.sqrt (Real.log T) := by
    have h1 : x ≤ Real.sqrt L := by
      rw [show x = Real.sqrt (x ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by linarith)
    exact h1.trans (Real.sqrt_le_sqrt hlogT)
  have hkey : 200 * (|K| + 1) * Real.sqrt κ ≤ κ ^ 2 * Real.sqrt (Real.log T) := by
    have : x * κ ^ 2 = 200 * (|K| + 1) * Real.sqrt κ := by
      rw [hx]; field_simp
    have hk2 : 0 < κ ^ 2 := by positivity
    nlinarith
  have hfin : K * (Real.sqrt κ / (T * Real.sqrt (Real.log T))) < κ ^ 2 / (200 * T) := by
    have hTs : 0 < T * Real.sqrt (Real.log T) := by positivity
    have e1 : K * (Real.sqrt κ / (T * Real.sqrt (Real.log T))) ≤
        |K| * (Real.sqrt κ / (T * Real.sqrt (Real.log T))) := by
      apply mul_le_mul_of_nonneg_right (le_abs_self K); positivity
    have e2 : |K| * (Real.sqrt κ / (T * Real.sqrt (Real.log T))) < κ ^ 2 / (200 * T) := by
      rw [mul_div_assoc', div_lt_div_iff₀ hTs (by positivity)]
      have : 0 ≤ |K| := abs_nonneg K
      nlinarith
    linarith
  linarith

/-- Step A: an eventual bound can be made uniform. -/
theorem Prove2MeLiTinyGrowth.uniform_of_eventual (C : ℝ) (hC : 0 < C) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → 0 < n → ‖tiny n‖ ≤ C * (n : ℝ)^((1 : ℝ)/4)) :
    ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → ‖tiny n‖ ≤ A * (n : ℝ)^((1 : ℝ)/4) := by
  refine ⟨C + ∑ k ∈ Finset.range N, ‖tiny k‖, ?_⟩
  intro n hn
  have hS : 0 ≤ ∑ k ∈ Finset.range N, ‖tiny k‖ :=
    Finset.sum_nonneg (fun k _ => norm_nonneg _)
  have hpow : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  rcases le_or_gt N n with hNn | hNn
  · have := h n hNn hn
    nlinarith
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hNn
    have := Finset.single_le_sum (f := fun k => ‖tiny k‖) (fun k _ => norm_nonneg _) hmem
    have : ‖tiny n‖ ≤ C + ∑ k ∈ Finset.range N, ‖tiny k‖ := by linarith
    nlinarith

/-- Key analytic fact (Section 1-4 of WRITTEN_PROOF.md): `tiny n` is not eventually
`O(n^{1/4})`. -/
theorem Prove2MeLiTinyGrowth.no_eventual_quarter_bound (C : ℝ) (hC : 0 < C) (N : ℕ) :
    ¬ (∀ n : ℕ, N ≤ n → 0 < n → ‖tiny n‖ ≤ C * (n : ℝ)^((1 : ℝ)/4)) := by
  intro h
  obtain ⟨A, hA⟩ := uniform_of_eventual C hC N h
  apply no_coef_bound A
  intro n hn
  have h1 := hA n hn
  rw [tiny_eq_coef, norm_mul, Complex.norm_natCast] at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [← Real.rpow_one_add' hn'.le (by norm_num)]
    norm_num
  rw [key] at h1
  have : (n : ℝ) * ‖coef n‖ ≤ (n : ℝ) * (A * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by linarith
  exact le_of_mul_le_mul_left this hn'

end Prove2MeLiTinyGrowth.Proof_unbounded_quarter_power_ratio

open Prove2MeLiTinyGrowth.Proof_unbounded_quarter_power_ratio

theorem Prove2MeLiTinyGrowth.unbounded_quarter_power_ratio :
    ∀ C : ℝ, 0 < C → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
      C * (n : ℝ)^((1 : ℝ)/4) < ‖tiny n‖ := by
  intro C hC N
  by_contra h
  push_neg at h
  exact Prove2MeLiTinyGrowth.no_eventual_quarter_bound C hC N h
