/- Reading edition
Proves the permutation edge expansion statement by unpacking bounded predicates and tensor
data for the quadruple and its derivation.
-/

import P.Arithmetic.P.PairedQuadraticErrorElimination
import P.Arithmetic.O.OcticErrorExpansionAndRootLifting
import P.Arithmetic.C.CoordinateBoundsFromCrossPairEstimate

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem permutationEdgeExpansion_holds : PairingCriterionOfControlledApprox := by
  rintro K F _ _ _ _ _ _ D a la h2 hR ⟨⟨v, v1, v2, v3⟩, -⟩ ⟨⟨k₁, x₁, hX1Bounded, hX1Eval, hX1Rel⟩, k₂, x₂, hK2Spec, hX2Eval, hX2Rel⟩
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, -⟩ := hR.exists_curveData h2
  have two : ((2 : nuUnitBall K (a 1)) : F) = 2 := map_ofNat (nuUnitBall K (a 1)).subtype 2
  have hRootLift : ∀ (c : K) (n : ℕ), n ≠ 0 → ‖c ^ n - 2‖ < 1 / 2 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧
      unitBallNu g = ‖c‖ ∧ unitBallNu (g ^ n) = unitBallNu (2 : nuUnitBall K (a 1)) := fun c n hn h => by
    have := IsUltrametricDist.norm_add_le_max (c ^ n - 2) 2
    rw [sub_add_cancel, norm_pow, h2] at this
    obtain ⟨g, a1, a2, a3⟩ : ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c ∧ unitBallNu g = ‖c‖ :=
      ⟨constOfNormLeOne c ((pow_le_one_iff_of_nonneg (norm_nonneg _) hn).1
        (this.trans (max_le (h.le.trans (by norm_num)) (by norm_num)))), bounded_scalar_is_constant _ _, rfl, size_bounded_scalar _ _⟩
    refine ⟨g, a1, a2, a3, val_eq_of_sub_lt ?_⟩
    rw [← nu_algebra_map (t := a 1), map_sub, map_pow, map_ofNat, ← a2, ← two] at h
    rw [C.nu_two2]; exact h
  have un : ∀ c : K, ‖c - 1‖ < 1 → ∃ g : nuUnitBall K (a 1), IsConstant g ∧ (g : F) = algebraMap K F c := fun c h => by
    have := IsUltrametricDist.norm_add_le_max (c - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact ⟨constOfNormLeOne c (this.trans (max_le h.le le_rfl)), bounded_scalar_is_constant _ _, rfl⟩
  obtain ⟨ω, hOmegaCancel, hω⟩ := (IsConstant.ofNat_mem2 2 : IsConstant (2 : nuUnitBall K (a 1))).root4 (n := 16) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = ω ^ 2 := ⟨_, rfl⟩
  have hWProp : IsConstant w := hw ▸ hOmegaCancel.pow 2
  have hWPow8 : w ^ 8 = 2 := by rw [hw, ← hω]; ring
  have hWNe : w ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using hWPow8.symm)
  have hMaxEq : max (twoPowNeg (7 / 4)) 0 = unitBallNu (w ^ 14) := by
    rw [max_eq_left (twoPowNeg_pos _).le, hw, ← pow_mul, size_pow,
      pow_eq_twoPowNeg (val_nonneg2 _) (by rw [← size_pow, hω, C.nu_two2]) (7 / 4) (2 * 14) (by norm_num)]
  have fr : ∀ {g : nuUnitBall K (a 1)}, IsConstant g → unitBallNu (g ^ 4) = unitBallNu (2 : nuUnitBall K (a 1)) → ∃ p, IsConstant p ∧ g = w ^ 2 * p ∧ unitBallNu p = 1 :=
    fun {g} cg h => by
      have e : unitBallNu (g ^ 4) = unitBallNu ((w ^ 2) ^ 4) := h.trans (congrArg unitBallNu (by linear_combination -hWPow8))
      have e' := size_le_of_pow_le four_ne_zero e.ge
      obtain ⟨p, rfl, cp, -⟩ := (hWProp.pow 2).exists_factor_of_le (size_le_of_pow_le four_ne_zero e.le)
      exact ⟨p, cp cg, rfl, le_antisymm (size_le_one _) (le_of_not_gt fun b => e'.not_gt ((hWProp.pow 2).val_mul_lt_of_lt_one (pow_ne_zero 2 hWNe) b))⟩
  obtain ⟨μ, hMuRoot, hMuSecond, hMuThird, hSecondBound⟩ := hRootLift v 8 (by norm_num) v1
  replace hSecondBound := hSecondBound.trans (congrArg unitBallNu hWPow8.symm)
  have hOrderEq : unitBallNu μ = unitBallNu w := le_antisymm (size_le_of_pow_le (by norm_num) hSecondBound.le) (size_le_of_pow_le (by norm_num) hSecondBound.ge)
  have p0 : 0 < unitBallNu μ := (size_pos_of_ne_zero hWNe).trans_eq hOrderEq.symm
  have hμ : unitBallNu μ < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← size_pow, hSecondBound, hWPow8, C.nu_two2]; norm_num)
  rw [← hMuThird, ← hMuSecond, secondMinusOne, ← hz] at v2
  rw [← hMuThird, ← hMuSecond, diffZeroOne, ← hx] at v3
  replace v2 : unitBallNu (C.z - 1 - μ * (1 + tInUnitBall K (a 1))) < unitBallNu μ := v2.nu2 h2 p0
  replace v3 : unitBallNu (C.x - tInUnitBall K (a 1) - μ * (1 + tInUnitBall K (a 1))) < unitBallNu μ := v3.nu2 h2 p0
  have m1 : unitBallNu (C.z - 1) ≤ unitBallNu μ := (congrArg unitBallNu (by ring)).trans_le (val_add_le2 v2.le (size_mul_le_left μ (1 + tInUnitBall K (a 1))))
  have hXSubLe : unitBallNu (C.x - tInUnitBall K (a 1)) ≤ unitBallNu μ := (congrArg unitBallNu (by ring)).trans_le (val_add_le2 v3.le (size_mul_le_left μ (1 + tInUnitBall K (a 1))))
  obtain ⟨b, hb, -⟩ := hMuRoot.exists_factor_of_le m1
  obtain ⟨b', hb', -⟩ := hMuRoot.exists_factor_of_le hXSubLe
  obtain ⟨K₁, c1, e1⟩ := un k₁ hX1Bounded
  obtain ⟨K₂, hK2Spec2, e2⟩ := un k₂ hK2Spec
  obtain ⟨X₁, hX1Mem, hX1Eq, -, hX1Root⟩ := hRootLift x₁ 4 (by norm_num) hX1Eval
  obtain ⟨X₂, hX2Mem, hX2Eq, -, u4⟩ := hRootLift x₂ 4 (by norm_num) hX2Eval
  obtain ⟨p, cp, rfl, hpSpec⟩ := fr hX1Mem hX1Root
  obtain ⟨q, hqCp, rfl, hqSpec⟩ := fr hX2Mem u4
  rw [← hx, ← hz, ← e1, ← hX1Eq] at hX1Rel
  rw [← hx, ← hz, ← e2, ← hX2Eq] at hX2Rel
  replace hX1Rel : unitBallNu (C.x ^ 2 + K₁ * tInUnitBall K (a 1) ^ 2 - w ^ 2 * p * C.z) ≤ unitBallNu (w ^ 14) := (hX1Rel.nu_le_max_of_le h2).trans_eq hMaxEq
  replace hX2Rel : unitBallNu (C.z ^ 2 + K₂ * 1 ^ 2 - w ^ 2 * q * (C.x * tInUnitBall K (a 1))) ≤ unitBallNu (w ^ 14) := (hX2Rel.nu_le_max_of_le h2).trans_eq hMaxEq
  obtain ⟨r, hr, -⟩ := (hWProp.pow 14).exists_factor_of_le hX1Rel
  obtain ⟨s, hs, -⟩ := (hWProp.pow 14).exists_factor_of_le hX2Rel
  obtain ⟨hTraceBounds, gram, al, f1, f2, d1, d2, d3, hWidthBound, hCostLe, g1, g2, hPosLevel, hActionInv, hUniformizer, hIntegral, hDestab⟩ := C.quadratic_relation_bounds (a := b) (b := b') (s := s) hMuRoot
    (by linear_combination hb) (by linear_combination hb')
    (hMuRoot.hSteps ((congrArg unitBallNu (by linear_combination -hb)).trans_lt v2))
    (hMuRoot.hSteps ((congrArg unitBallNu (by linear_combination -hb')).trans_lt v3)) hWProp hWPow8 hOrderEq cp hqCp c1 hK2Spec2 hpSpec hqSpec hr
    (by linear_combination hs)
  obtain ⟨yFirst, y2, -, -, hAevalClosure, hSurj, hCubic, hEstimate⟩ := exists_exact_twisted_quadratics C d1 d2 d3 hWidthBound hCostLe g1 g2 hPosLevel (hXSubLe.trans_lt hμ) (m1.trans_lt hμ) hActionInv hUniformizer hIntegral hDestab
  refine representation_of_paired_quadratics a hR.1.one yFirst y2 al (congrArg Subtype.val hAevalClosure) (congrArg Subtype.val hSurj)
    ((congrArg Subtype.val hPosLevel).trans two) ?_ ?_
  · rw [← hx, ← hz]; exact congrArg Subtype.val hCubic
  · rw [← hx, ← hz]; exact congrArg Subtype.val hEstimate

end ArithmeticCore.GaussNorm
