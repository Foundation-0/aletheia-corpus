import AbcConjecture.NumberFields.BinaryForm.NumberField.Assembly
import AbcConjecture.NumberFields.FieldSide.ApproximateUnit
import AbcConjecture.NumberFields.FieldSide.HouseCalculus

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.F

namespace SizesBasic

theorem formEval_zero_one {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) : formEval G 0 1 = G.coeff (Finsupp.single 1 q) := by
  rw [formEval, eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro m hm hne
    have hdeg : m 0 + m 1 = q := by
      have := hG (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
    have h0 : m 0 ≠ 0 := by
      intro h0
      apply hne
      ext j
      fin_cases j <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro h
    simp [notMem_support_iff.mp h]

theorem log_abs_le_lp (s : ℤ) : Real.log |(s : ℝ)| ≤ lp s := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [lp]
  · have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
    rw [lp, max_eq_right this]

theorem lp_eq_log_abs {s : ℤ} (hs : s ≠ 0) : lp s = Real.log |(s : ℝ)| := by
  have : (1 : ℝ) ≤ |(s : ℝ)| := by exact_mod_cast Int.one_le_abs hs
  rw [lp, max_eq_right this]

theorem fieldConst_split (d q r : ℕ) : ∃ P M : ℝ,
    (fieldConst d q r : ℝ) = P + M + bezoutConst d ∧
    2 * q * (d + q + 1) + q + 1 + 3 * (d + q + 1) + 1 ≤ P ∧
    (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤ P ∧
    (d : ℝ) ≤ M ∧ (d : ℝ) * r ≤ M ∧ (d : ℝ) * r ^ 4 ≤ M := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have ha : (1 : ℝ) ≤ q + 1 := by linarith
  have hb : (1 : ℝ) ≤ d + q + 2 := by linarith
  have hab : (0 : ℝ) ≤ (q + 1) ^ 3 * (d + q + 2) := by positivity
  have h6 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 3 := pow_le_pow_right₀ ha (by norm_num)
  have h5 : (q + 1 : ℝ) ^ 3 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb hab
    nlinarith
  have h1 : 8 * (q : ℝ) ^ 2 + 1 ≤ 8 * (q + 1) ^ 2 := by nlinarith
  have h2 : 2 * (q : ℝ) * (d + q + 1) + q + 1 ≤ 2 * (q + 1) * (d + q + 2) := by nlinarith
  have h3 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) ≤ 8 * (q + 1) ^ 2 * (2 * (q + 1) * (d + q + 2)) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h7 : (q + 1 : ℝ) ^ 2 * (d + q + 2) ≤ (q + 1) ^ 3 * (d + q + 2) :=
    mul_le_mul_of_nonneg_right h6 (by positivity)
  have h8 : (q + 1 : ℝ) ^ 2 ≤ (q + 1) ^ 2 * (d + q + 2) := le_mul_of_one_le_right (by positivity) hb
  have h9 : (1 : ℝ) ≤ (q + 1) ^ 2 := one_le_pow₀ ha
  have h10 : (d + q + 2 : ℝ) ≤ (q + 1) * (d + q + 2) := le_mul_of_one_le_left (by positivity) ha
  have h11 : (q + 1 : ℝ) * (d + q + 2) ≤ (q + 1) ^ 2 * (d + q + 2) := by
    have : (q + 1 : ℝ) ≤ (q + 1) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hP5 : (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (d + q + 1) + q + 1) + 8 * q ^ 2 ≤
      100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2 := by
    have : 8 * (q + 1 : ℝ) ^ 2 * (2 * (q + 1) * (d + q + 2)) = 16 * ((q + 1) ^ 3 * (d + q + 2)) := by ring
    nlinarith
  have hr4 : (r : ℝ) ≤ (r + 1) ^ 4 := by
    have h2 : (r + 1 : ℝ) ≤ (r + 1) ^ 4 := by
      calc (r + 1 : ℝ) = (r + 1) ^ 1 := (pow_one _).symm
        _ ≤ (r + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hr4' : (r : ℝ) ^ 4 ≤ (r + 1) ^ 4 := pow_le_pow_left₀ hr (by linarith) 4
  have hr1 : (1 : ℝ) ≤ (r + 1) ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨100 * ((q : ℝ) + 1) ^ 3 * ((d : ℝ) + q + 2) ^ 2, 100 * (d : ℝ) * ((r : ℝ) + 1) ^ 4, ?_, ?_, hP5, ?_, ?_,
    ?_⟩
  · unfold fieldConst
    push_cast
    ring
  · nlinarith [mul_nonneg hq hd, mul_nonneg hq hq]
  · nlinarith [mul_le_mul_of_nonneg_left hr1 hd]
  · nlinarith [mul_le_mul_of_nonneg_left hr4 hd]
  · nlinarith [mul_le_mul_of_nonneg_left hr4' hd]

end SizesBasic

open SizesBasic in
theorem sizesBasic : SizesBasic := by
  intro F _ _ q r G B a b R hq hr hB hR hh
  obtain ⟨P, M, hc, hP1, hP5, hM0, hM1, hM4⟩ := fieldConst_split (finrank ℚ F) q r
  have hL : 1 ≤ lD F := one_le_lD₂
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hbc : (0 : ℝ) ≤ bezoutConst (finrank ℚ F) := Nat.cast_nonneg _
  have hn : (0 : ℝ) < finrank ℚ F + q + 1 := by linarith
  have hqn : (0 : ℝ) ≤ q * (finrank ℚ F + q + 1) := mul_nonneg hq0 hn.le
  have hq2B : (0 : ℝ) ≤ q ^ 2 * B := mul_nonneg (sq_nonneg _) hB
  have hdL : (0 : ℝ) ≤ finrank ℚ F * lD F := mul_nonneg hd (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have hlog2n : Real.log (2 * (finrank ℚ F + q + 1)) ≤ 2 * (finrank ℚ F + q + 1) :=
    Real.log_le_self (by linarith)
  have hlogn : Real.log (finrank ℚ F + q + 1) ≤ finrank ℚ F + q + 1 := Real.log_le_self hn.le
  have hlogq : Real.log (q + 1) ≤ q + 1 := Real.log_le_self (by linarith)
  have hE : (q : ℝ) * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) ≤
      2 * q * (finrank ℚ F + q + 1) + q + 1 := by
    have := mul_le_mul_of_nonneg_left hlog2n hq0
    linarith
  have hcB : (8 * (q : ℝ) ^ 2 + 1) * B ≤ (fieldConst (finrank ℚ F) q r : ℝ) * B := by
    refine mul_le_mul_of_nonneg_right ?_ hB
    rw [hc]
    have : (0 : ℝ) ≤ (8 * q ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q) := by positivity
    linarith
  have ho : (fieldConst (finrank ℚ F) q r : ℝ) * (lD F + B) =
      P * lD F + M * lD F + bezoutConst (finrank ℚ F) * lD F + (fieldConst (finrank ℚ F) q r : ℝ) * B := by
    rw [hc]; ring
  have hPL : P ≤ P * lD F := le_mul_of_one_le_right hP0 hL
  have hML : (finrank ℚ F : ℝ) * lD F ≤ M * lD F := mul_le_mul_of_nonneg_right hM0 (by linarith)
  have hML1 : (finrank ℚ F : ℝ) * r * lD F ≤ M * lD F := mul_le_mul_of_nonneg_right hM1 (by linarith)
  have hML4 : (finrank ℚ F : ℝ) * r ^ 4 * lD F ≤ M * lD F := mul_le_mul_of_nonneg_right hM4 (by linarith)
  have hbcL : 0 ≤ (bezoutConst (finrank ℚ F) : ℝ) * lD F := mul_nonneg hbc (by linarith)
  have hnL : (finrank ℚ F + q + 1 : ℝ) ≤ (finrank ℚ F + q + 1) * lD F := le_mul_of_one_le_right hn.le hL
  have hPL' : (finrank ℚ F + q + 1 + 1 : ℝ) * lD F ≤ P * lD F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hlow : (finrank ℚ F : ℝ) * lD F + Real.log (2 * (finrank ℚ F + q + 1)) <
      (fieldConst (finrank ℚ F) q r : ℝ) * (lD F + B) := by
    linarith
  have hnum : R.num ≠ 0 := by
    intro h0
    have hw := hR.place_lower (Classical.arbitrary (InfinitePlace F))
    rw [h0] at hw
    simp only [map_zero, Real.log_zero] at hw
    linarith
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hnum, mul_ne_zero hR.lead_ne hR.const_ne.2.2.2, ?_, ?_, ?_⟩
  ·
    have := hR.coeff i
    linarith
  ·
    rw [lp_eq_log_abs hR.const_ne.1]
    have := mul_le_mul_of_nonneg_left hR.near_const hr0
    linarith
  ·
    have := hR.split_const
    rw [lp_eq_log_abs hR.const_ne.2.1]
    linarith
  ·
    have h1 := hR.bezout_value
    have h2 := hR.gcd_size
    rw [lp_eq_log_abs hR.const_ne.2.2.1]
    linarith
  ·
    have h1 := (houseCalculus F (formEval (R.form G) 0 1) R.discConst).1
    have h2 : lh (formEval (R.form G) 0 1) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1) := by
      rw [formEval_zero_one hR.homog]
      exact hR.coeff _
    have h3 := hR.disc_size
    have h4 : (8 * (q : ℝ) ^ 2 + 1) * (q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ≤
        (8 * (q : ℝ) ^ 2 + 1) * (2 * q * (finrank ℚ F + q + 1) + q + 1) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    unfold ShearedPointData.discriminant
    linarith
  ·
    have := hR.num_size
    linarith
  ·
    have := hR.den_size
    linarith
  ·
    have hsum := nu_sum_log R.num hnum
    have hmult := nu_sum_mult (F := F)
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcVojtaHyperbolicity.ht ((a : F) / b) - finrank ℚ F * lD F -
        Real.log (2 * (finrank ℚ F + q + 1))) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (R.num : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hR.place_lower w) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, hmult, hsum] at hle
    have h2 := log_abs_le_lp (Algebra.norm ℤ R.num)
    have h3 : (finrank ℚ F : ℝ) * (AbcVojtaHyperbolicity.ht ((a : F) / b) - fieldConst (finrank ℚ F) q r * (lD F + B)) ≤
        (finrank ℚ F : ℝ) * (AbcVojtaHyperbolicity.ht ((a : F) / b) - finrank ℚ F * lD F -
          Real.log (2 * (finrank ℚ F + q + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) hd
    unfold logNorm at hle
    linarith

end AbcNumberFields.BinaryForm
