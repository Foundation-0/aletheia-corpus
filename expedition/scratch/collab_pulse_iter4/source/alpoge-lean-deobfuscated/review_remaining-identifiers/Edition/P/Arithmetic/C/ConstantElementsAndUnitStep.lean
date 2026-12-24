/- Reading edition
Records that distinguished constant elements come from the base field with matching norm,
and proves a unit step statement in the classification chain.
-/

import P.Arithmetic.D.DiagonalOcticFinitenessReductions
import P.Arithmetic.O.OcticExpansionAndLocalNormalForm

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem IsConstant.val {K F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t] {c : nuUnitBall K t} (h : IsConstant c) :
    ∃ k : K, (c : F) = algebraMap K F k ∧ unitBallNu c = ‖k‖ := by
  obtain ⟨k, e⟩ := h
  exact ⟨k, e, by rw [unitBallNu, e, nu_algebra_map]⟩

theorem unitStep_holds : One := by
  intro K F _ _ _ _ _ _ D a la h2 hR hG hD
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, -⟩ := hR.exists_curveData h2
  have s1 : secondMinusOne a = (C.z - 1 : nuUnitBall K (a 1)) := by rw [secondMinusOne, ← hz]; rfl
  have s2 : diffZeroOne a = (C.x - tInUnitBall K (a 1) : nuUnitBall K (a 1)) := by rw [diffZeroOne, ← hx]; rfl
  obtain ⟨μ, hMuSpec, hμ⟩ := exists_constant_max_size (C.z - 1) (C.x - tInUnitBall K (a 1))
  have m1 := (le_max_left _ _).trans hμ.ge
  have hRightLeMu := (le_max_right _ _).trans hμ.ge
  have hTwoLtMuPow : unitBallNu (2 : nuUnitBall K (a 1)) < unitBallNu (μ ^ 4) := by
    rw [C.nu_two2, size_pow, ← pow_one (1 / 2 : ℝ), ← dyadic_scale_pow_of_mul_eq (1 / 4) 4 1 (by norm_num)]
    refine pow_lt_pow_left₀ (lt_of_not_ge fun b => hD ⟨?_, ?_⟩) (twoPowNeg_pos _).le four_ne_zero
    · rw [s1]; exact le_of_nu_le (m1.trans b)
    · rw [s2]; exact le_of_nu_le (hRightLeMu.trans b)
  obtain ⟨φ, b, δ, N⟩ := C.exists_normalization hMuSpec hTwoLtMuPow.le m1 hRightLeMu
  have smulCancels := N.smulCancels
  have hφ : unitBallNu φ < 1 := by
    have := (hMuSpec.pow 4).hSteps ((congrArg unitBallNu N.two.symm).trans_lt hTwoLtMuPow)
    rw [size_pow] at this
    exact lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rwa [one_pow])
  have hZSubOne : C.z - 1 = μ * b := by linear_combination N.hz
  have hXSubEq : C.x - tInUnitBall K (a 1) = μ * (b + φ * δ) := by linear_combination N.hx
  rw [hZSubOne] at s1 hμ
  rw [hXSubEq] at s2 hμ
  obtain ⟨n, cn, hσ, hn⟩ : ∃ n, IsConstant n ∧ unitBallNu (μ * b - n * (1 + tInUnitBall K (a 1))) < 1 ∧
      (n = 0 ∧ unitBallNu μ < 1 ∨ unitBallNu n = 1 ∧ unitBallNu (1 + n) = 1) := by
    rcases hG with ⟨v, v1, v2, v3, -⟩ | ⟨d1, d2⟩
    · rw [v1, s1] at v3
      refine ⟨constOfNormLeOne v v1.le, bounded_scalar_is_constant _ _, v3.nu2 h2 one_pos, Or.inr ⟨(size_bounded_scalar _ _).trans v1, ?_⟩⟩
      have e : unitBallNu (constOfNormLeOne v v1.le - 1 : nuUnitBall K (a 1)) = 1 := by
        rw [← nu_algebra_map (t := a 1), map_sub, map_one] at v2; exact v2
      refine (val_eq_of_sub_lt ?_).trans e
      rw [e, show 1 + constOfNormLeOne v v1.le - (constOfNormLeOne v v1.le - 1) = (2 : nuUnitBall K (a 1)) by ring, C.nu_two2]; norm_num
    · rw [s1] at d1
      rw [s2] at d2
      refine ⟨0, IsConstant.zero18, ?_, Or.inl ⟨rfl, hμ.trans_lt (max_lt (d1.nu2 h2 one_pos) (d2.nu2 h2 one_pos))⟩⟩
      rw [zero_mul, sub_zero]; exact d1.nu2 h2 one_pos
  obtain ⟨hm, v, c, g, s, cv, cc, cg, hNormEq, hValRel, hs⟩ := N.one2 hφ (fun h => (max_lt (hMuSpec.val_mul_lt_of_lt_one N.hMuPos2 h)
    (hMuSpec.val_mul_lt_of_lt_one N.hMuPos2 (size_add_lt h ((size_mul_le_left _ _).trans_lt hφ)))).ne hμ.symm) cn hσ hn
  obtain ⟨j, hjGood, hjSq⟩ := (show IsConstant ((v - φ * (c + g)) * (1 + μ * (v - φ * g))) by cn).root4 two_pos
  have hj : unitBallNu (j ^ 2 - v) < 1 := (congrArg unitBallNu (by rw [hjSq]; ring)).trans_lt
    (size_sub_lt ((size_mul_le_left μ ((v - φ * (c + g)) * (v - φ * g))).trans_lt hm) ((size_mul_le_left φ (c + g)).trans_lt hφ))
  have hjNormOne : unitBallNu j = 1 := by
    have := (val_eq_of_sub_lt (hj.trans_eq hNormEq.symm)).trans hNormEq
    rw [size_pow] at this
    exact (pow_eq_one_iff_of_nonneg (val_nonneg2 _) two_ne_zero).1 this
  obtain ⟨i, hiEq, -⟩ := hjGood.exists_factor_of_le (g := 1) (size_one4.trans hjNormOne.symm).le
  have hDiffNormOne : unitBallNu (v - φ * (c + g)) = 1 := (val_eq_of_sub_lt (by
    rw [hNormEq, sub_sub_cancel_left, val_neg4]; exact (size_mul_le_left _ _).trans_lt hφ)).trans hNormEq
  have n1 : unitBallNu (μ * (v - φ * (c + g))) = unitBallNu μ := by rw [hMuSpec.size_mul3, hDiffNormOne, mul_one]
  have nu_two2 : unitBallNu (μ * φ * j) = unitBallNu (μ * φ) := by rw [(hMuSpec.mul smulCancels).size_mul3, hjNormOne, mul_one]
  obtain ⟨α, a1, a2⟩ := (show IsConstant (μ * φ ^ 2) by cn).val
  obtain ⟨v₁, hScaledLe, hMulLe⟩ := (show IsConstant (μ * (v - φ * (c + g))) by cn).val
  obtain ⟨v₂, c1, -⟩ := (show IsConstant (μ * (v - φ * g)) by cn).val
  obtain ⟨ρ, d1, d2⟩ := (show IsConstant (μ * φ * j) by cn).val
  have inj := (algebraMap K F).injective
  refine ⟨α, v₁, v₂, ρ, (i * s : nuUnitBall K (a 1)), inj ?_, ?_, ?_, ?_, inj ?_, ?_, strict_le_of_nu_lt ?_, le_of_nu_le ?_⟩
  · rw [map_pow, map_ofNat, ← a1]
    exact (congrArg Subtype.val (show (μ * φ ^ 2) ^ 4 = 2 by linear_combination -N.two)).trans
      (map_ofNat (nuUnitBall K (a 1)).subtype 2)
  · rw [← a2, ← hMulLe, n1]; exact hMuSpec.val_mul_lt_of_lt_one N.hMuPos2 ((congrArg unitBallNu (pow_two φ)).trans_lt ((size_mul_le_left _ _).trans_lt hφ))
  · rw [← hMulLe, n1]; exact hm
  · rw [← d2, nu_two2, ← nu_algebra_map (t := a 1), map_sub, ← hScaledLe, ← c1]
    exact (congrArg unitBallNu (show μ * (v - φ * (c + g)) - μ * (v - φ * g) = μ * φ * -c by ring)).trans_le (size_mul_le_left _ _)
  · rw [map_pow, map_mul, map_mul, map_add, map_one, ← a1, ← hScaledLe, ← c1, ← d1]
    exact congrArg Subtype.val (show (μ * φ * j) ^ 2 = μ * φ ^ 2 * (μ * (v - φ * (c + g))) * (1 + μ * (v - φ * g)) by
      linear_combination μ ^ 2 * φ ^ 2 * hjSq)
  · rw [s1, ← hScaledLe, ← c1, ← d1]
    exact congrArg Subtype.val (show μ * b = μ * (v - φ * (c + g)) * tInUnitBall K (a 1) + μ * (v - φ * g) + μ * φ * j * (i * s) by
      linear_combination μ * hValRel + μ * φ * s * hiEq)
  · exact (congrArg unitBallNu (show (i * s) ^ 2 - tInUnitBall K (a 1) = i ^ 2 * (s ^ 2 - v * tInUnitBall K (a 1) - (j ^ 2 - v) * tInUnitBall K (a 1)) by
      linear_combination -(1 + j * i) * tInUnitBall K (a 1) * hiEq)).trans_lt
      ((size_mul_le_right _ _).trans_lt (size_sub_lt hs ((size_mul_le_left _ _).trans_lt hj)))
  · rw [s1, s2, ← d2, nu_two2]
    exact (congrArg unitBallNu (show μ * (b + φ * δ) - μ * b = μ * φ * δ by ring)).trans_le (size_mul_le_left _ _)

end ArithmeticCore.GaussNorm
