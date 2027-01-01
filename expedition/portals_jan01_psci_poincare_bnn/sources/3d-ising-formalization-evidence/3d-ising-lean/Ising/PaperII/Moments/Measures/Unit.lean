import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAB: the formal unit `g(x) = exp(-∑ b_n x^n/n)` and the sign of its coefficients

Generic algebra behind tex 3959-3971 of `cubic_ising_onsager.tex`. For a real sequence
`b_1, b_2, …` the formal normalised unit is `g(x) = exp(-∑_{n ≥ 1} b_n x^n/n) = 1 - ∑ u_n x^n`
(`exAB_unit`, `exAB_u`).

* `exAB_unit_rec`, `exAB_u_rec`: the recursion `n u_n = b_n - ∑_{j=1}^{n-1} b_{n-j} u_j`
  obtained by differentiating.
* `exAB_u_nonneg_of_logConvex`: if `b_n = M_n/2` for a nonnegative log-convex sequence `M` with
  `M_0 = 1`, then `u_n ≥ 0` for all `n ≥ 1` (the paper's induction).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries

/-- The formal series `∑_{n ≥ 1} b_n x^n / n`. Its constant coefficient is `b_0/0 = 0`, whatever
`b 0` is. -/
noncomputable def exAB_logSeries (b : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun n ↦ b n / n

/-- The formal normalised unit `g(x) = exp(-∑_{n ≥ 1} b_n x^n / n)` (tex 3960-3962): the formal
exponential series with `-∑ b_n x^n/n` substituted. -/
noncomputable def exAB_unit (b : ℕ → ℝ) : PowerSeries ℝ :=
  (PowerSeries.exp ℝ).subst (-exAB_logSeries b)

/-- The coefficients `u_n` in `g(x) = 1 - ∑_{n ≥ 1} u_n x^n` (tex 3960-3962): `u_n = -[x^n] g`.
The value at `n = 0` is `-1` and is not used. -/
noncomputable def exAB_u (b : ℕ → ℝ) (n : ℕ) : ℝ := -coeff n (exAB_unit b)

/-- The series `∑_{n ≥ 1} b_n x^n/n` has no constant term. -/
theorem exAB_logSeries_constantCoeff (b : ℕ → ℝ) : constantCoeff (exAB_logSeries b) = 0 := by
  simp [exAB_logSeries]

/-- `g(0) = 1`. -/
theorem exAB_unit_coeff_zero (b : ℕ → ℝ) : coeff 0 (exAB_unit b) = 1 := by
  have h : constantCoeff (-exAB_logSeries b) = 0 := by
    rw [map_neg, exAB_logSeries_constantCoeff, neg_zero]
  have h2 := constantCoeff_subst_of_constantCoeff_zero h (PowerSeries.exp ℝ)
  rw [coeff_zero_eq_constantCoeff_apply]
  exact h2.trans (by simp)

/-- The derivative of `∑ b_n x^n/n` is `∑ b_{n+1} x^n`. -/
theorem exAB_logSeries_derivative (b : ℕ → ℝ) :
    derivative (exAB_logSeries b) = PowerSeries.mk fun n ↦ b (n + 1) := by
  ext n
  rw [coeff_derivative, exAB_logSeries, coeff_mk, coeff_mk]
  push_cast
  field_simp

/-- **The differential equation of the unit.** `g' = -(∑_{n ≥ 0} b_{n+1} x^n) g`, i.e.
`x g' = -(∑_{n ≥ 1} b_n x^n) g`. -/
theorem exAB_unit_derivative (b : ℕ → ℝ) :
    derivative (exAB_unit b) = -(exAB_unit b * PowerSeries.mk fun n ↦ b (n + 1)) := by
  have hs : HasSubst (-exAB_logSeries b) := HasSubst.of_constantCoeff_zero' (by
    rw [map_neg, exAB_logSeries_constantCoeff, neg_zero])
  have h := derivative_subst (f := PowerSeries.exp ℝ) hs
  rw [derivative_exp, map_neg, exAB_logSeries_derivative, mul_neg] at h
  exact h

/-- **Coefficient recursion of the unit.** For `n ≥ 1`,
`n g_n = -∑_{j=1}^{n} b_j g_{n-j}`. -/
theorem exAB_unit_rec (b : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * coeff n (exAB_unit b) =
      -∑ j ∈ Finset.Icc 1 n, b j * coeff (n - j) (exAB_unit b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := congrArg (coeff m) (exAB_unit_derivative b)
  rw [coeff_derivative, map_neg, coeff_mul] at h
  rw [mul_comm, Nat.cast_add_one, h, neg_inj]
  refine Finset.sum_nbij' (fun ij ↦ ij.2 + 1) (fun j ↦ (m + 1 - j, j - 1)) ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    simp only [Finset.mem_Icc]
    omega
  · intro j hj
    have := Finset.mem_Icc.1 hj
    simp only [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  · intro ij hij
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    exact Prod.ext (by show m + 1 - (ij.2 + 1) = ij.1; omega)
      (by show ij.2 + 1 - 1 = ij.2; omega)
  · intro j hj
    have := Finset.mem_Icc.1 hj
    show j - 1 + 1 = j
    omega
  · intro ij hij
    have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have h2 : m + 1 - (ij.2 + 1) = ij.1 := by omega
    rw [coeff_mk, h2, mul_comm]

/-- **The recursion for `u_n` (tex 3964-3966).** For `n ≥ 1`,
`n u_n = b_n - ∑_{j=1}^{n-1} b_{n-j} u_j`. -/
theorem exAB_u_rec (b : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * exAB_u b n = b n - ∑ j ∈ Finset.Ico 1 n, b (n - j) * exAB_u b j := by
  have h := exAB_unit_rec b n hn
  have hsplit : ∑ j ∈ Finset.Icc 1 n, b j * coeff (n - j) (exAB_unit b) =
      ∑ j ∈ Finset.Ico 1 n, b j * coeff (n - j) (exAB_unit b) + b n := by
    have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_Ico_succ_top hn, Nat.sub_self, exAB_unit_coeff_zero, mul_one]
  have hrefl : ∑ j ∈ Finset.Ico 1 n, b (n - j) * exAB_u b j =
      ∑ j ∈ Finset.Ico 1 n, b j * exAB_u b (n - j) := by
    have h1 := Finset.sum_Ico_reflect (fun j ↦ b j * exAB_u b (n - j)) 1
      (show n ≤ n + 1 from Nat.le_succ n)
    rw [show n + 1 - n = 1 from by omega, show n + 1 - 1 = n from by omega] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_Ico.1 hj
    rw [show n - (n - j) = j from by omega]
  rw [hrefl]
  simp only [exAB_u, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [hsplit] at h
  linarith

/-- If `b_n = 0` for all `n ≥ 1` then `u_n = 0` for all `n ≥ 1` (the unit is `1`). -/
theorem exAB_u_eq_zero (b : ℕ → ℝ) (hb : ∀ n : ℕ, 1 ≤ n → b n = 0) (n : ℕ) (hn : 1 ≤ n) :
    exAB_u b n = 0 := by
  have h := exAB_u_rec b n hn
  have hz : ∑ j ∈ Finset.Ico 1 n, b (n - j) * exAB_u b j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have := Finset.mem_Ico.1 hj
    rw [hb (n - j) (by omega), zero_mul]
  rw [hz, hb n hn, sub_zero] at h
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.1 h).resolve_left hn0

/-- A nonnegative log-convex sequence with `M_1 = 0` vanishes in all positive degrees
(tex 3963). -/
theorem exAB_logConvex_zero (M : ℕ → ℝ) (hlc : ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2))
    (h1 : M 1 = 0) (n : ℕ) (hn : 1 ≤ n) : M n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact h1
  | succ k hk ih =>
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := hlc (j + 1)
    rw [ih, zero_mul] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h (sq_nonneg _))

/-- A nonnegative log-convex sequence with `M_0 = 1` and `M_1 > 0` is positive (tex 3963,
"otherwise all `M_n > 0`"). -/
theorem exAB_logConvex_pos (M : ℕ → ℝ) (h0 : M 0 = 1) (hnn : ∀ n : ℕ, 0 ≤ M n)
    (hlc : ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2)) (h1 : 0 < M 1) (n : ℕ) : 0 < M n := by
  have key : ∀ k : ℕ, 0 < M k ∧ 0 < M (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [h0]; exact one_pos, h1⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rcases (hnn (j + 2)).lt_or_eq with h | h
      · exact h
      · have h2 := hlc j
        rw [← h, mul_zero] at h2
        exact absurd h2 (not_le.2 (by have := ih.2; positivity))
  exact (key n).1

/-- Monotonicity of the ratios `M_{k+1}/M_k` of a positive log-convex sequence, in product form:
`M_{a+1} M_c ≤ M_{c+1} M_a` for `a ≤ c` (tex 3967). -/
theorem exAB_logConvex_ratio (M : ℕ → ℝ) (hpos : ∀ n : ℕ, 0 < M n)
    (hlc : ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2)) (a c : ℕ) (hac : a ≤ c) :
    M (a + 1) * M c ≤ M (c + 1) * M a := by
  have hmono : Monotone fun k : ℕ ↦ M (k + 1) / M k := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [div_le_div_iff₀ (hpos k) (hpos (k + 1))]
    have := hlc k
    nlinarith [this]
  have h := hmono hac
  rwa [div_le_div_iff₀ (hpos a) (hpos c)] at h

/-- **Nonnegativity of the `u_n` (tex 3963-3971).** Let `M` be a nonnegative sequence with
`M_0 = 1` which is log-convex, `M_{n+1}² ≤ M_n M_{n+2}` (for the moments of a probability
measure on `[0,1]` this is Cauchy-Schwarz), and put `b_n = M_n/2`. Then the coefficients of
`g(x) = exp(-∑ b_n x^n/n) = 1 - ∑ u_n x^n` satisfy `u_n ≥ 0` for all `n ≥ 1`. The proof is the
paper's: if `M_1 = 0` all `b_n` vanish; otherwise the ratios `M_n/M_{n-1}` are nondecreasing and
`n u_n ≥ ((n-1) b_n/b_{n-1} - b_1) u_{n-1} ≥ 0`. -/
theorem exAB_u_nonneg_of_logConvex (M : ℕ → ℝ) (h0 : M 0 = 1) (hnn : ∀ n : ℕ, 0 ≤ M n)
    (hlc : ∀ n : ℕ, M (n + 1) ^ 2 ≤ M n * M (n + 2)) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ exAB_u (fun k ↦ M k / 2) n := by
  rcases (hnn 1).lt_or_eq with h1 | h1
  swap
  · refine (exAB_u_eq_zero _ (fun k hk ↦ ?_) n hn).ge
    rw [exAB_logConvex_zero M hlc h1.symm k hk, zero_div]
  have hpos := exAB_logConvex_pos M h0 hnn hlc h1
  have hratio := exAB_logConvex_ratio M hpos hlc
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h := exAB_u_rec (fun k ↦ M k / 2) 1 le_rfl
      simp only [Nat.cast_one, one_mul, Finset.Ico_self, Finset.sum_empty, sub_zero] at h
      rw [h]
      exact div_nonneg (hnn 1) (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      set b : ℕ → ℝ := fun k ↦ M k / 2 with hb
      have hu1 : 0 ≤ exAB_u b (m + 1) := ih (m + 1) (by omega) (by omega)
      have hrec2 := exAB_u_rec b (m + 2) (by omega)
      have hrec1 := exAB_u_rec b (m + 1) (by omega)
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
        show m + 2 - (m + 1) = 1 from by omega] at hrec2
      have hsum : b (m + 1) * ∑ j ∈ Finset.Ico 1 (m + 1), b (m + 2 - j) * exAB_u b j ≤
          b (m + 2) * ∑ j ∈ Finset.Ico 1 (m + 1), b (m + 1 - j) * exAB_u b j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj2 := Finset.mem_Ico.1 hj
        have huj : 0 ≤ exAB_u b j := ih j (by omega) hj2.1
        have hr := hratio (m + 1 - j) (m + 1) (by omega)
        rw [show m + 1 - j + 1 = m + 2 - j from by omega] at hr
        have hbb : b (m + 1) * b (m + 2 - j) ≤ b (m + 2) * b (m + 1 - j) := by
          simp only [hb]
          nlinarith [hr]
        calc b (m + 1) * (b (m + 2 - j) * exAB_u b j)
            = b (m + 1) * b (m + 2 - j) * exAB_u b j := by ring
          _ ≤ b (m + 2) * b (m + 1 - j) * exAB_u b j := mul_le_mul_of_nonneg_right hbb huj
          _ = b (m + 2) * (b (m + 1 - j) * exAB_u b j) := by ring
      have hb1 : 0 < b (m + 1) := by
        simp only [hb]
        exact div_pos (hpos _) (by norm_num)
      have hr0 := hratio 0 (m + 1) (by omega)
      rw [h0, mul_one, zero_add] at hr0
      have hcoef : 0 ≤ ((m : ℝ) + 1) * b (m + 2) - b 1 * b (m + 1) := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h2 : 0 ≤ M (m + 2) := hnn _
        simp only [hb]
        nlinarith [hr0, mul_nonneg hm h2]
      have hmain : 0 ≤ b (m + 1) * (((m + 2 : ℕ) : ℝ) * exAB_u b (m + 2)) := by
        have hprod := mul_nonneg hcoef hu1
        push_cast at hrec1 hrec2 ⊢
        have e1 := congrArg (fun z ↦ b (m + 2) * z) hrec1
        have e2 := congrArg (fun z ↦ b (m + 1) * z) hrec2
        linarith [hsum, hprod, e1, e2]
      have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h3 := nonneg_of_mul_nonneg_right hmain hb1
      exact nonneg_of_mul_nonneg_right h3 hpos2

end Ising3D
