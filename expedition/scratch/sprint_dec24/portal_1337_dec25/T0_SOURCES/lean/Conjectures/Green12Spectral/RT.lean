import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite-dimensional Riesz–Thorin interpolation (`ℓ^∞ ∩ ℓ² → ℓ^5`)

Let `K` be a real matrix with `∑ᵢ |Kᵢⱼ| ≤ A` for every column `j` (the `ℓ^∞ → ℓ^∞` bound) and
`∑ⱼ (∑ᵢ cᵢ Kᵢⱼ)² ≤ B² ∑ᵢ cᵢ²` (the `ℓ² → ℓ²` bound).  Then for positive `σ`,
`∑ⱼ |∑ᵢ σᵢ Kᵢⱼ|^5 ≤ A³ B² ∑ᵢ σᵢ^5`.  We prove it with Hadamard's three lines theorem.
-/

open Finset Complex
open scoped BigOperators

namespace Green12Spectral

section rt

/-- The sign of a real number as a real number. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem sgn_mul_self (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split_ifs with h1 h2
  · rw [abs_of_pos h1]; ring
  · rw [abs_of_neg h2]; ring
  · have : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [this]

theorem abs_sgn_le (x : ℝ) : |sgn x| ≤ 1 := by
  unfold sgn
  split_ifs <;> simp

theorem sgn_eq_zero {x : ℝ} (h : x = 0) : sgn x = 0 := by
  simp [sgn, h]

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Core of the three lines argument, after normalisation. -/
theorem rt_core (K : I → J → ℝ) (α : I → ℝ) (β : J → ℝ) (sg : J → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ j, 0 ≤ β j) (hsg : ∀ j, |sg j| ≤ 1)
    (hsg0 : ∀ j, β j = 0 → sg j = 0)
    (hα5 : ∑ i, α i ^ 5 = 1) (hβ5 : ∑ j, β j ^ 5 = 1)
    (A B : ℝ) (hB : 0 ≤ B)
    (ha : ∀ j, ∑ i, |K i j| ≤ A)
    (hb : ∀ c : I → ℝ, ∑ j, (∑ i, c i * K i j) ^ 2 ≤ B ^ 2 * ∑ i, c i ^ 2) :
    |∑ j, sg j * β j ^ 4 * ∑ i, K i j * α i| ≤ A ^ ((3 : ℝ) / 5) * B ^ ((2 : ℝ) / 5) := by
  classical
  have hα1 : ∀ i, α i ≤ 1 := by
    intro i
    have : α i ^ 5 ≤ 1 := by
      rw [← hα5]
      exact Finset.single_le_sum (f := fun i => α i ^ 5) (fun i _ => pow_nonneg (hα i) 5)
        (Finset.mem_univ i)
    by_contra h
    push Not at h
    have := one_lt_pow₀ h (n := 5) (by norm_num)
    linarith
  have hβ1 : ∀ j, β j ≤ 1 := by
    intro j
    have : β j ^ 5 ≤ 1 := by
      rw [← hβ5]
      exact Finset.single_le_sum (f := fun j => β j ^ 5) (fun j _ => pow_nonneg (hβ j) 5)
        (Finset.mem_univ j)
    by_contra h
    push Not at h
    have := one_lt_pow₀ h (n := 5) (by norm_num)
    linarith
  -- the holomorphic family
  let c : I → ℂ → ℂ := fun i z =>
    (if α i = 0 then (0 : ℂ) else 1) * Complex.exp ((5 / 2 : ℂ) * z * (Real.log (α i) : ℂ))
  let ec : I → ℝ → ℝ := fun i r =>
    if α i = 0 then 0 else Real.exp ((5 / 2) * r * Real.log (α i))
  let d : J → ℂ → ℂ := fun j z =>
    (sg j : ℂ) * Complex.exp (5 * (1 - z / 2) * (Real.log (β j) : ℂ))
  let Y : J → ℂ → ℂ := fun j z => ∑ i, (K i j : ℂ) * c i z
  let F : ℂ → ℂ := fun z => ∑ j, d j z * Y j z
  let e : J → ℝ → ℝ := fun j r =>
    if β j = 0 then 0 else Real.exp (5 * (1 - r / 2) * Real.log (β j))
  have hcnorm : ∀ i z, ‖c i z‖ ≤ ec i z.re := by
    intro i z
    simp only [c, ec, norm_mul, Complex.norm_exp]
    by_cases h0 : α i = 0
    · simp [h0]
    · simp only [h0, ite_false, norm_one, one_mul]
      refine le_of_eq ?_
      congr 1
      simp [Complex.mul_re]
  have hdnorm : ∀ j z, ‖d j z‖ ≤ e j z.re := by
    intro j z
    simp only [d, e, norm_mul, Complex.norm_exp]
    by_cases h0 : β j = 0
    · simp [h0, hsg0 j h0]
    · simp only [h0, ite_false]
      have : (5 * (1 - z / 2) * (Real.log (β j) : ℂ)).re = 5 * (1 - z.re / 2) * Real.log (β j) := by
        simp [Complex.mul_re]
      rw [this]
      have h1 : ‖(sg j : ℂ)‖ ≤ 1 := by simpa using hsg j
      calc ‖(sg j : ℂ)‖ * Real.exp (5 * (1 - z.re / 2) * Real.log (β j))
          ≤ 1 * Real.exp (5 * (1 - z.re / 2) * Real.log (β j)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := one_mul _
  have hlogα : ∀ i, Real.log (α i) ≤ 0 := by
    intro i
    by_cases h0 : α i = 0
    · simp [h0]
    · exact Real.log_nonpos (hα i) (hα1 i)
  have hlogβ : ∀ j, Real.log (β j) ≤ 0 := by
    intro j
    by_cases h0 : β j = 0
    · simp [h0]
    · exact Real.log_nonpos (hβ j) (hβ1 j)
  have hcle : ∀ i z, 0 ≤ z.re → ‖c i z‖ ≤ 1 := by
    intro i z hz
    refine (hcnorm i z).trans ?_
    simp only [ec]
    split_ifs with h0
    · norm_num
    · rw [Real.exp_le_one_iff]
      have := hlogα i
      nlinarith
  have hc1 : ∀ i z, z.re = 1 → ‖c i z‖ ^ 2 ≤ α i ^ 5 := by
    intro i z hz
    have h1 := hcnorm i z
    rw [hz] at h1
    have h2 : ec i 1 ^ 2 = α i ^ 5 := by
      simp only [ec]
      split_ifs with h0
      · simp [h0]
      · have hpos : 0 < α i := lt_of_le_of_ne (hα i) (Ne.symm h0)
        rw [sq, ← Real.exp_add]
        have : (5 / 2 * 1 * Real.log (α i) + 5 / 2 * 1 * Real.log (α i)) =
            (5 : ℕ) * Real.log (α i) := by
          push_cast; ring
        rw [this, Real.exp_nat_mul, Real.exp_log hpos]
    rw [← h2]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hele : ∀ j r, 0 ≤ r → r ≤ 1 → e j r ≤ 1 := by
    intro j r hr0 hr1
    simp only [e]
    split_ifs with h0
    · norm_num
    · rw [Real.exp_le_one_iff]
      have := hlogβ j
      have : 0 ≤ 5 * (1 - r / 2) := by nlinarith
      nlinarith
  have hele0 : ∀ j, e j 0 = β j ^ 5 := by
    intro j
    simp only [e]
    split_ifs with h0
    · simp [h0]
    · have hpos : 0 < β j := lt_of_le_of_ne (hβ j) (Ne.symm h0)
      have : 5 * (1 - (0 : ℝ) / 2) * Real.log (β j) = (5 : ℕ) * Real.log (β j) := by
        push_cast; ring
      rw [this, Real.exp_nat_mul, Real.exp_log hpos]
  have hele1 : ∀ j, e j 1 ^ 2 = β j ^ 5 := by
    intro j
    simp only [e]
    split_ifs with h0
    · simp [h0]
    · have hpos : 0 < β j := lt_of_le_of_ne (hβ j) (Ne.symm h0)
      rw [sq, ← Real.exp_add]
      have : 5 * (1 - (1 : ℝ) / 2) * Real.log (β j) + 5 * (1 - (1 : ℝ) / 2) * Real.log (β j)
          = (5 : ℕ) * Real.log (β j) := by
        push_cast; ring
      rw [this, Real.exp_nat_mul, Real.exp_log hpos]
  have hene : ∀ j r, 0 ≤ e j r := by
    intro j r
    simp only [e]
    split_ifs
    · exact le_refl _
    · exact (Real.exp_pos _).le
  -- bound on Y
  have hYle : ∀ j z, 0 ≤ z.re → ‖Y j z‖ ≤ ∑ i, |K i j| := by
    intro j z hz
    simp only [Y]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |K i j| * ‖c i z‖ ≤ |K i j| * 1 :=
          mul_le_mul_of_nonneg_left (hcle i z hz) (abs_nonneg _)
      _ = _ := mul_one _
  have hFbdd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ ∑ j, ∑ i, |K i j| := by
    intro z hz0 hz1
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [norm_mul]
    calc ‖d j z‖ * ‖Y j z‖ ≤ 1 * ∑ i, |K i j| := by
          refine mul_le_mul ?_ (hYle j z hz0) (norm_nonneg _) zero_le_one
          exact (hdnorm j z).trans (hele j z.re hz0 hz1)
      _ = _ := one_mul _
  -- line Re z = 0
  have hline0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ A := by
    intro z hz
    have h1 : ‖F z‖ ≤ ∑ j, β j ^ 5 * A := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg (hβ j) 5)
      · exact (hdnorm j z).trans (by rw [hz, hele0 j])
      · exact (hYle j z hz.ge).trans (ha j)
    rw [← Finset.sum_mul, hβ5, one_mul] at h1
    exact h1
  -- line Re z = 1
  have hline1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ B := by
    intro z hz
    have h1 : ‖F z‖ ≤ ∑ j, e j 1 * ‖Y j z‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hdnorm j z).trans (by rw [hz])) (norm_nonneg _)
    have h2 : (∑ j, e j 1 * ‖Y j z‖) ^ 2 ≤ (∑ j, e j 1 ^ 2) * ∑ j, ‖Y j z‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ∑ j, ‖Y j z‖ ^ 2 ≤ B ^ 2 := by
      have hre := hb (fun i => (c i z).re)
      have him := hb (fun i => (c i z).im)
      have e1 : ∀ j, ‖Y j z‖ ^ 2 = (∑ i, (c i z).re * K i j) ^ 2 + (∑ i, (c i z).im * K i j) ^ 2 := by
        intro j
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Y, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]
        have a1 : ∑ i, (K i j * (c i z).re - 0 * (c i z).im) = ∑ i, (c i z).re * K i j :=
          Finset.sum_congr rfl (fun i _ => by ring)
        have a2 : ∑ i, (K i j * (c i z).im + 0 * (c i z).re) = ∑ i, (c i z).im * K i j :=
          Finset.sum_congr rfl (fun i _ => by ring)
        rw [a1, a2]; ring
      simp_rw [e1]
      rw [Finset.sum_add_distrib]
      have e2 : ∑ i, ((c i z).re ^ 2 + (c i z).im ^ 2) ≤ 1 := by
        have : ∀ i, (c i z).re ^ 2 + (c i z).im ^ 2 ≤ α i ^ 5 := by
          intro i
          have := hc1 i z hz
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
          nlinarith
        calc _ ≤ ∑ i, α i ^ 5 := Finset.sum_le_sum (fun i _ => this i)
          _ = 1 := hα5
      have e3 : ∑ i, (c i z).re ^ 2 + ∑ i, (c i z).im ^ 2 ≤ 1 := by
        rw [← Finset.sum_add_distrib]; exact e2
      nlinarith [sq_nonneg B]
    have h4 : ∑ j, e j 1 ^ 2 = 1 := by simp_rw [hele1]; exact hβ5
    rw [h4, one_mul] at h2
    have h5 : (∑ j, e j 1 * ‖Y j z‖) ^ 2 ≤ B ^ 2 := h2.trans h3
    have h6 : ∑ j, e j 1 * ‖Y j z‖ ≤ B :=
      le_of_sq_le_sq (by simpa using h5) hB
    exact h1.trans h6
  -- three lines
  have hdiff : Differentiable ℂ F := by
    simp only [F, d, Y, c]
    fun_prop
  have hmain := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    (f := F) (z := ((2 : ℂ) / 5)) (a := A) (b := B)
    (by simp [Complex.HadamardThreeLines.verticalClosedStrip]; norm_num)
    hdiff.diffContOnCl
    (by
      refine ⟨∑ j, ∑ i, |K i j|, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
        Set.mem_Icc] at hz
      exact hFbdd z hz.1 hz.2)
    (fun z hz => hline0 z hz) (fun z hz => hline1 z hz)
  have hval : F ((2 : ℂ) / 5) =
      ((∑ j, sg j * β j ^ 4 * ∑ i, K i j * α i : ℝ) : ℂ) := by
    have hc2 : ∀ i, c i ((2 : ℂ) / 5) = (α i : ℂ) := by
      intro i
      simp only [c]
      by_cases h0 : α i = 0
      · simp [h0]
      · have hpos : 0 < α i := lt_of_le_of_ne (hα i) (Ne.symm h0)
        have : (5 / 2 : ℂ) * ((2 : ℂ) / 5) * (Real.log (α i) : ℂ) =
            ((Real.log (α i) : ℝ) : ℂ) := by ring
        simp only [h0, ite_false, one_mul]
        rw [this, ← Complex.ofReal_exp, Real.exp_log hpos]
    have hd2 : ∀ j, d j ((2 : ℂ) / 5) = ((sg j * β j ^ 4 : ℝ) : ℂ) := by
      intro j
      simp only [d]
      by_cases h0 : β j = 0
      · simp [h0, hsg0 j h0]
      · have hpos : 0 < β j := lt_of_le_of_ne (hβ j) (Ne.symm h0)
        have : 5 * (1 - (2 : ℂ) / 5 / 2) * (Real.log (β j) : ℂ) =
            ((4 : ℕ) : ℂ) * ((Real.log (β j) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hpos]
        push_cast; ring
    simp only [F, Y, hc2, hd2]
    push_cast
    rfl
  have hre : ((2 : ℂ) / 5).re = (2 : ℝ) / 5 := by simp
  rw [hval, hre, Complex.norm_real, Real.norm_eq_abs] at hmain
  convert hmain using 2
  norm_num

/-- **Interpolation inequality.** -/
theorem rt_ineq (K : I → J → ℝ) (σ : I → ℝ) (hσ : ∀ i, 0 ≤ σ i) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ j, ∑ i, |K i j| ≤ A)
    (hb : ∀ c : I → ℝ, ∑ j, (∑ i, c i * K i j) ^ 2 ≤ B ^ 2 * ∑ i, c i ^ 2) :
    ∑ j, |∑ i, σ i * K i j| ^ 5 ≤ A ^ 3 * B ^ 2 * ∑ i, σ i ^ 5 := by
  classical
  set P : ℝ := ∑ i, σ i ^ 5 with hP
  set t : J → ℝ := fun j => ∑ i, σ i * K i j with ht
  set L5 : ℝ := ∑ j, |t j| ^ 5 with hL5
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun i _ => pow_nonneg (hσ i) 5)
  have hL0 : 0 ≤ L5 := Finset.sum_nonneg (fun j _ => pow_nonneg (abs_nonneg _) 5)
  have hR : 0 ≤ A ^ 3 * B ^ 2 * P := mul_nonneg (mul_nonneg (pow_nonneg hA 3) (sq_nonneg B)) hP0
  rcases hL0.eq_or_lt with hz | hLpos
  · rw [← hz]; exact hR
  have hPpos : 0 < P := by
    rcases hP0.eq_or_lt with hz | h
    · exfalso
      have : ∀ i, σ i ^ 5 = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pow_nonneg (hσ i) 5)).mp hz.symm i
          (Finset.mem_univ i)
      have hI : ∀ i, σ i = 0 := fun i => pow_eq_zero_iff (n := 5) (by norm_num) |>.mp (this i)
      have : L5 = 0 := by
        simp only [hL5, ht, hI]
        exact Finset.sum_eq_zero (fun j _ => by simp)
      linarith
    · exact h
  obtain ⟨m, hm, hm5⟩ : ∃ m : ℝ, 0 < m ∧ m ^ 5 = P :=
    ⟨P ^ ((5 : ℕ)⁻¹ : ℝ), Real.rpow_pos_of_pos hPpos _,
      Real.rpow_inv_natCast_pow hPpos.le (by norm_num)⟩
  obtain ⟨n, hn, hn5⟩ : ∃ n : ℝ, 0 < n ∧ n ^ 5 = L5 :=
    ⟨L5 ^ ((5 : ℕ)⁻¹ : ℝ), Real.rpow_pos_of_pos hLpos _,
      Real.rpow_inv_natCast_pow hLpos.le (by norm_num)⟩
  have key := rt_core K (fun i => σ i / m) (fun j => |t j| / n) (fun j => sgn (t j))
    (fun i => div_nonneg (hσ i) hm.le) (fun j => div_nonneg (abs_nonneg _) hn.le)
    (fun j => abs_sgn_le (t j))
    (fun j h0 => by
      have : t j = 0 := by
        have := (div_eq_zero_iff.mp h0).resolve_right hn.ne'
        exact abs_eq_zero.mp this
      exact sgn_eq_zero this)
    (by
      simp_rw [div_pow, hm5]
      rw [← Finset.sum_div]; exact div_self hPpos.ne')
    (by
      simp_rw [div_pow, hn5]
      rw [← Finset.sum_div]; exact div_self hLpos.ne')
    A B hB ha hb
  have hsum : ∑ j, sgn (t j) * (|t j| / n) ^ 4 * ∑ i, K i j * (σ i / m) = n / m := by
    have h1 : ∀ j, sgn (t j) * (|t j| / n) ^ 4 * ∑ i, K i j * (σ i / m)
        = n * (|t j| / n) ^ 5 / m := by
      intro j
      have e1 : ∑ i, K i j * (σ i / m) = t j / m := by
        simp only [ht]
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [e1]
      have e2 : sgn (t j) * t j = |t j| := sgn_mul_self (t j)
      have e3 : |t j| = n * (|t j| / n) := by field_simp
      calc sgn (t j) * (|t j| / n) ^ 4 * (t j / m)
          = (|t j| / n) ^ 4 * (sgn (t j) * t j) / m := by ring
        _ = (|t j| / n) ^ 4 * |t j| / m := by rw [e2]
        _ = n * (|t j| / n) ^ 5 / m := by field_simp
    simp_rw [h1]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have : ∑ j, (|t j| / n) ^ 5 = 1 := by
      simp_rw [div_pow, hn5]
      rw [← Finset.sum_div]; exact div_self hLpos.ne'
    rw [this]; ring
  rw [hsum, abs_of_pos (div_pos hn hm)] at key
  have h5 : (n / m) ^ 5 ≤ (A ^ ((3 : ℝ) / 5) * B ^ ((2 : ℝ) / 5)) ^ 5 :=
    pow_le_pow_left₀ (div_pos hn hm).le key 5
  have h6 : (A ^ ((3 : ℝ) / 5) * B ^ ((2 : ℝ) / 5)) ^ 5 = A ^ 3 * B ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hA,
      ← Real.rpow_mul hB]
    norm_num
  rw [h6, div_pow, hn5, hm5] at h5
  rw [div_le_iff₀ hPpos] at h5
  exact h5

end rt

end Green12Spectral
