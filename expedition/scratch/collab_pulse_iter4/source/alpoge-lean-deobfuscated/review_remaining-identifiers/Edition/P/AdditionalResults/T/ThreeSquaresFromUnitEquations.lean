/- Reading edition
For locally integral a and b, if a² − b² is a local unit
then so is a − b. Use this step and the S-unit equation
bound to bound the height of x when each x − eᵢ is a square.
-/

module
public import P.AdditionalResults.E.EffectiveDiophantineBoundStatements
public import P.Consequences.T.ThreeSquaresFromSUnitBounds

@[expose] public section

namespace ReciprocalBoundConsequences

open NumberField IsDedekindDomain Module StatementData ArithmeticResults Polynomial

def threeSquaresConst (c : ℕ → ℕ) (d : ℕ) : ℕ := 28 * c d + 20

theorem threeSquaresConst_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) (d : ℕ) :
    threeSquaresConst c d ≤ threeSquaresConst c' d := by
  unfold threeSquaresConst
  have := h d
  omega

theorem threeSquaresConst_computable {c : ℕ → ℕ} (hc : Computable c) :
    Computable (threeSquaresConst c) := by
  have h : Primrec fun n : ℕ => 28 * n + 20 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 28) Primrec.id) (Primrec.const 20)
  exact h.to_comp.comp hc

variable {F : Type} [Field F] [NumberField F]

private theorem valuation_sub_eq_one_of_sq_sub_sq {v : HeightOneSpectrum (𝓞 F)} {a b e : F}
    (ha : v.valuation F a ≤ 1) (hb : v.valuation F b ≤ 1) (he : v.valuation F e = 1)
    (h : a ^ 2 - b ^ 2 = e) : v.valuation F (a - b) = 1 := by
  have h1 : v.valuation F (a - b) ≤ 1 := Valuation.map_sub_le _ ha hb
  have h2 : v.valuation F (a + b) ≤ 1 := Valuation.map_add_le _ ha hb
  have h3 : v.valuation F (a - b) * v.valuation F (a + b) = 1 := by
    rw [← map_mul, ← he, ← h]; congr 1; ring
  refine le_antisymm h1 ?_
  calc (1 : _) = v.valuation F (a - b) * v.valuation F (a + b) := h3.symm
    _ ≤ v.valuation F (a - b) * 1 := by gcongr
    _ = v.valuation F (a - b) := mul_one _

private theorem valuation_eq_one_of_not_mem_support {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (hWitness : v ∉ valuationSupport x) : v.valuation F x = 1 := by
  by_contra h
  exact hWitness ((mem_valuationSupport_iff hx).mpr h)

theorem three_squares_family_of_unit_equation {c : ℕ → ℕ} (hc : unitEquationFamily c) :
    threeSquaresFamily (threeSquaresConst c) := by
  classical
  intro d F _ _ hd S e₁ e₂ e₃ x α₁ α₂ α₃ _ _ _ h12 h13 h23 hα₁ hα₂ hα₃ hx₁ hx₂ hx₃
  simp only [threeSquaresConst, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  set c₀ : ℝ := (c d : ℝ) with hc0Def2
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  have hDiffNe : ∀ {a b e e' : F}, a ^ 2 = x - e → b ^ 2 = x - e' → e ≠ e' → a - b ≠ 0 := by
    intro a b e e' ha hb hee h
    apply hee
    have : a = b := sub_eq_zero.mp h
    have : x - e = x - e' := by rw [← ha, ← hb, this]
    linear_combination -this
  have hA12 : α₁ - α₂ ≠ 0 := hDiffNe hx₁ hx₂ h12
  have hA13 : α₁ - α₃ ≠ 0 := hDiffNe hx₁ hx₃ h13
  have hA23 : α₂ - α₃ ≠ 0 := hDiffNe hx₂ hx₃ h23
  have hE12 : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr h12
  have hE13 : e₁ - e₃ ≠ 0 := sub_ne_zero.mpr h13
  have hE23 : e₂ - e₃ ≠ 0 := sub_ne_zero.mpr h23
  set T := S ∪ valuationSupport (e₁ - e₂) ∪ valuationSupport (e₁ - e₃) ∪ valuationSupport (e₂ - e₃) with hTDef
  have hunit : ∀ v ∉ T, v.valuation F (α₁ - α₂) = 1 ∧ v.valuation F (α₁ - α₃) = 1 ∧
      v.valuation F (α₂ - α₃) = 1 := by
    intro v hWitness
    simp only [hTDef, Finset.mem_union, not_or] at hWitness
    obtain ⟨⟨⟨hvNotMemS, hvNotMemSupp12⟩, hvNotMemSupp13⟩, hLastPair⟩ := hWitness
    refine ⟨?_, ?_, ?_⟩
    · refine valuation_sub_eq_one_of_sq_sub_sq (hα₁ v hvNotMemS) (hα₂ v hvNotMemS)
        (e := -(e₁ - e₂)) ?_ (by rw [hx₁, hx₂]; ring)
      rw [Valuation.map_neg, valuation_eq_one_of_not_mem_support hE12 hvNotMemSupp12]
    · refine valuation_sub_eq_one_of_sq_sub_sq (hα₁ v hvNotMemS) (hα₃ v hvNotMemS)
        (e := -(e₁ - e₃)) ?_ (by rw [hx₁, hx₃]; ring)
      rw [Valuation.map_neg, valuation_eq_one_of_not_mem_support hE13 hvNotMemSupp13]
    · refine valuation_sub_eq_one_of_sq_sub_sq (hα₂ v hvNotMemS) (hα₃ v hvNotMemS)
        (e := -(e₂ - e₃)) ?_ (by rw [hx₂, hx₃]; ring)
      rw [Valuation.map_neg, valuation_eq_one_of_not_mem_support hE23 hLastPair]
  have hFactor12 : (α₁ - α₂) * (α₁ + α₂) = e₂ - e₁ := by linear_combination hx₁ - hx₂
  have hFactor13 : (α₁ - α₃) * (α₁ + α₃) = e₃ - e₁ := by linear_combination hx₁ - hx₃
  set u := (α₁ - α₂) / (α₁ - α₃) with huDef
  set w := (α₂ - α₃) / (α₁ - α₃) with hwInv
  have hu : IsSUnit T u := by
    refine ⟨div_ne_zero hA12 hA13, fun v hWitness => ?_⟩
    obtain ⟨h1, h2, -⟩ := hunit v hWitness
    rw [huDef, map_div₀, h1, h2, div_one]
  have hw : IsSUnit T w := by
    refine ⟨div_ne_zero hA23 hA13, fun v hWitness => ?_⟩
    obtain ⟨-, h2, h3⟩ := hunit v hWitness
    rw [hwInv, map_div₀, h3, h2, div_one]
  have huw : 1 * u + 1 * w = 1 := by
    rw [huDef, hwInv, one_mul, one_mul, ← add_div, div_eq_one_iff_eq hA13]; ring
  have hcApplied := hc d F hd T 1 1 u w one_ne_zero one_ne_zero hu hw huw
  simp only [ht_one, add_zero] at hcApplied
  have hw' : 1 - u = w := by linear_combination -huw
  have hu0 : u ≠ 0 := hu.1
  have hw0 : w ≠ 0 := hw.1
  have hRatioEq : (e₂ - e₁) / u = (α₁ + α₂) * (α₁ - α₃) := by
    rw [← hFactor12, huDef]; field_simp
  have hSqMulW : (α₁ - α₃) ^ 2 * w = (α₁ - α₃) * (α₂ - α₃) := by
    rw [hwInv]; field_simp
  have hSqEq : (α₁ - α₃) ^ 2 = ((e₂ - e₁) / u - (e₃ - e₁)) / (1 - u) := by
    rw [hw', eq_div_iff hw0, hSqMulW, hRatioEq, ← hFactor13]; ring
  have hAlphaOneEq : α₁ = ((α₁ - α₃) + (e₃ - e₁) / (α₁ - α₃)) / 2 := by
    rw [← hFactor13]; field_simp; ring
  have hXEq : x = α₁ ^ 2 + e₁ := by linear_combination -hx₁
  set t := α₁ - α₃ with htDef
  have L2 : ht (2 : F) = Real.log 2 := by
    have := ht_intCast2 (F := F) 2
    simp only [Int.cast_ofNat] at this
    rw [this]; norm_num
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h21 := ht_sub_le e₂ e₁
  have h31 := ht_sub_le e₃ e₁
  have hq : ht ((e₂ - e₁) / u - (e₃ - e₁)) ≤ ht (e₂ - e₁) + ht u + ht (e₃ - e₁) + Real.log 2 :=
    (ht_sub_le _ _).trans (by linarith [ht_div_le (e₂ - e₁) u])
  have hHtOneSubLe : ht (1 - u) ≤ ht u + Real.log 2 := by
    have := ht_sub_le (1 : F) u; rw [ht_one] at this; linarith
  have hTwoHtTLe : 2 * ht t ≤ ht (e₂ - e₁) + ht (e₃ - e₁) + 2 * ht u + 2 * Real.log 2 := by
    have h := ht_pow t 2
    rw [hSqEq] at h
    have := ht_div_le ((e₂ - e₁) / u - (e₃ - e₁)) (1 - u)
    push_cast at h
    linarith
  have hα : ht α₁ ≤ 2 * ht t + ht (e₃ - e₁) + 2 * Real.log 2 := by
    rw [hAlphaOneEq]
    have a1 := ht_div_le (t + (e₃ - e₁) / t) 2
    have a2 := ht_add_le t ((e₃ - e₁) / t)
    have a3 := ht_div_le (e₃ - e₁) t
    linarith
  have hHtXLe : ht x ≤ 2 * ht α₁ + ht e₁ + Real.log 2 := by
    rw [hXEq]
    have hHtSumLe := ht_add_le (α₁ ^ 2) e₁
    have hHtPow := ht_pow α₁ 2
    push_cast at hHtPow
    linarith
  have hT : normalizedLogNormSum T ≤ normalizedLogNormSum S + 2 * ht (e₁ - e₂) + 2 * ht (e₁ - e₃) +
      2 * ht (e₂ - e₃) := by
    have hNormUnionTriple := normalized_log_norm_union_le (S ∪ valuationSupport (e₁ - e₂) ∪ valuationSupport (e₁ - e₃))
      (valuationSupport (e₂ - e₃))
    have hNormUnionPair := normalized_log_norm_union_le (S ∪ valuationSupport (e₁ - e₂)) (valuationSupport (e₁ - e₃))
    have hNormUnionBase := normalized_log_norm_union_le S (valuationSupport (e₁ - e₂))
    have p1 := support_log_norm_le_twice_ht (e₁ - e₂)
    have p2 := support_log_norm_le_twice_ht (e₁ - e₃)
    have hSupportDiff23 := support_log_norm_le_twice_ht (e₂ - e₃)
    rw [hTDef]
    linarith
  have hHtSub12 := ht_sub_le e₁ e₂
  have hHtSub13 := ht_sub_le e₁ e₃
  have hHtSub23 := ht_sub_le e₂ e₃
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have n1 := ht_nonneg e₁
  have hHtE2Nonneg := ht_nonneg e₂
  have hHtE3Nonneg := ht_nonneg e₃
  have hNormSumNonneg := normalized_log_norm_nonneg S
  set X := 1 + ht e₁ + ht e₂ + ht e₃ + Real.log |(discr F : ℝ)| + normalizedLogNormSum S with hX
  have hTermNonneg : 0 ≤ 1 + Real.log |(discr F : ℝ)| + normalizedLogNormSum T :=
    by linarith [normalized_log_norm_nonneg T]
  have hTermLe : 1 + Real.log |(discr F : ℝ)| + normalizedLogNormSum T ≤ 7 * X := by linarith
  have hu_le : ht u ≤ c₀ * (7 * X) := hcApplied.trans (mul_le_mul_of_nonneg_left hTermLe hc₀)
  have hX1 : 1 ≤ X := by linarith
  nlinarith

end ReciprocalBoundConsequences
