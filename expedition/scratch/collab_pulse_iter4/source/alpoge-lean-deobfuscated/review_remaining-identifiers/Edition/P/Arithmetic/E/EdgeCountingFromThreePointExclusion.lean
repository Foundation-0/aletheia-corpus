/- Reading edition
Combines auxiliary polynomial estimates, cardinality bounds and three point exclusion for
cusp perturbations to derive a conditional counting result for an edge root.
-/

module
public import P.Arithmetic.C.CuspRegionCountAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

theorem edge_count_of_three_point_exclusion : TwoThirdsAssembly := by
  intro hChain hD hSub hPowLe hCardBounds hAdmissible f a htop ha hm
  obtain ⟨H, C0, hH, hCZero, hChainBound⟩ := hChain f (1 / 60) (by norm_num)
  obtain ⟨κ, c1, e1, hκ, hKappaAtA, hc1, he1, hDegreeAux⟩ := hPowLe f (2 / 3) 4 a htop (by norm_num) ha
  obtain ⟨cs, r, g, hcs, hr, hg, hfv⟩ := hCardBounds f a htop ha hm
  obtain ⟨subConst, hSubSpec⟩ := hSub 2 (by norm_num)
  rw [hm] at hDegreeAux
  have hCastTwoThirds : ((2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
  have hExponentEqEightThirds : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = 8 / 3 := by norm_num
  have hExponentEqTwo : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) = 2 := by norm_num
  simp only [hCastTwoThirds] at hDegreeAux
  simp only [hExponentEqEightThirds, hExponentEqTwo] at hDegreeAux
  have hNearCurveBound : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)| := fun u v h hWitness => (hDegreeAux u v h hWitness).1
  have hNearCurveBound2 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)| := fun u v h hWitness => (hDegreeAux u v h hWitness).2
  simp only [Nat.cast_ofNat] at hSubSpec
  have hConstNonneg6 : 0 ≤ subConst := by
    have h := hSubSpec 0 1 0 1 0 ∅ one_pos le_rfl (fun t ht => absurd (ht.1.trans ht.2) (by norm_num))
      (by simp)
    rw [zero_div, Real.zero_rpow (by norm_num), add_zero, mul_one] at h
    simpa using h
  have hmem : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood (2 / 3) a κ c1 ↔
      (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) := by
    intro z
    simp only [curveNeighborhood, Set.mem_ofPred_eq, Rat.cast_intCast, hCastTwoThirds]
  set minScale : ℝ := min (min (a / 2) (1 / (2 * (a + κ)))) (1 / 2)
  have hMinPos3 : 0 < minScale := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  obtain ⟨weight, hWeightSpec, hWeightLeFour, hW⟩ := hAdmissible g r minScale hr hMinPos3 hg
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, ∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ),
      (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood (2 / 3) a κ c1 ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
        B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ Cb * N ^ (10 / 11 : ℝ) :=
    ⟨_, fun N B hN hB T hT => CuspRegionCount.cusp_region_count_le_ten_elevenths_pow hCZero hκ hKappaAtA hc1 he1 hConstNonneg6 hcs hWeightLeFour
      (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) hChainBound hNearCurveBound hNearCurveBound2 hSubSpec hfv hW hN hB T
      (fun z hz => ⟨(hmem z).1 (hT z hz).1, (hT z hz).2⟩)⟩
  obtain ⟨scaleConst, hCs⟩ : ∃ scaleConst : ℝ, ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ curveNeighborhood (2 / 3) a κ c1 →
      val H z ≠ 0 → (z.2 : ℝ) ≤ scaleConst * (1 + |(val f z : ℝ)|) ^ (2 : ℝ) := by
    refine ⟨(4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ), fun z hz hHNeZero => ?_⟩
    rw [hmem] at hz
    have hlb := CuspRegionCount.val_lower_bound_in_cusp_region hκ hKappaAtA hc1 hChainBound hNearCurveBound z hz.1 hz.2 hHNeZero
    have hSndPos : (0 : ℝ) < z.2 := by linarith [hz.2]
    have hf1 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    have hScaleFactorNonneg : 0 ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) := by positivity
    have hb : (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤
        4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he1]
      linarith only [hlb, hScaleFactorNonneg]
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ (19 / 30 : ℝ)) ^ (30 / 19 : ℝ) := by
          rw [← Real.rpow_mul hSndPos.le]; norm_num
      _ ≤ (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|)) ^ (30 / 19 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ) *
          (1 + |(val f z : ℝ)|) ^ (30 / 19 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  refine ⟨κ, c1, hκ, by linarith, ?_⟩
  apply hD f H _ (1 / 11) (max scaleConst Cb) 2 hH (by norm_num)
  · intro z hz
    have h2 : c1 < ((z.2 : ℚ) : ℝ) := hz.2
    have h3 : (1 : ℝ) < ((z.2 : ℚ) : ℝ) := by linarith
    exact_mod_cast h3.le
  · intro z hz hHNeZero
    exact (hCs z hz hHNeZero).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro N B hN hB T hT
    rw [show (1 : ℝ) - 1 / 11 = 10 / 11 by norm_num]
    exact (hCb N B hN hB T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end ArithmeticCore.Deduction2.BinaryValues2
