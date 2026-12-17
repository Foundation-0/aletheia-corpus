/- Reading edition
Proves an implication between intermediate statements of the classification argument by
unpacking an existence witness and invoking a controlled tensor structure.
-/

import P.Arithmetic.C.ConstantElementsAndUnitStep
import P.Arithmetic.O.OcticPerturbationAndCubicCancellation

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem reductionChain_holds : SupportPointExclusionReduction := by
  rintro - K F _ _ _ _ _ _ D a la h2 hR ⟨u, c, hu, u0, u1, c1, hcProp⟩ ⟨d1, d2⟩
  haveI := hR.residue_structure
  obtain ⟨C, hx, hz, -⟩ := hR.exists_curveData h2
  have xRenaming := C.xRenaming
  have zRenaming := C.zRenaming
  obtain ⟨m, cm, hm⟩ := (IsConstant.ofNat_mem2 2 : IsConstant (2 : nuUnitBall K (a 1))).root4 four_pos
  have nm : twoPowNeg (1 / 4) = unitBallNu m := (pow_left_inj₀ (twoPowNeg_pos _).le (val_nonneg2 _) four_ne_zero).1 (by
    rw [dyadic_scale_pow_of_mul_eq _ 4 1 (by norm_num), ← size_pow, hm, C.nu_two2, pow_one])
  obtain ⟨k, hkNorm, hkEq⟩ := cm.val
  rw [nm, hkEq, secondMinusOne, ← hz] at d1
  rw [nm, hkEq, diffZeroOne, ← hx] at d2
  replace d1 : unitBallNu (C.z - 1) ≤ unitBallNu m := d1.nu2.trans hkEq.ge
  replace d2 : unitBallNu (C.x - tInUnitBall K (a 1)) ≤ unitBallNu m := d2.nu2.trans hkEq.ge
  obtain ⟨s, hs, -, hsEq⟩ := cm.exists_factor_of_le d1
  obtain ⟨r, hr, -, hrEq⟩ := cm.exists_factor_of_le d2
  replace hsEq := hsEq 1 (by gg)
  replace hrEq := hrEq 1 (by gg)
  have N : NormalForm2 C m 1 s (r - s) :=
    ⟨cm, IsConstant.one2, hsEq, by gg, by linear_combination hs, by linear_combination hr, by linear_combination -hm⟩
  have h1 := N.val_sq_add_mul_lt_one hrEq
  have p0 : 0 < ‖k‖ := (size_pos_of_ne_zero N.hMuPos2).trans_eq hkEq
  have hkNe : algebraMap K F k ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
  have hConstLe : ∀ x : K, u (algebraMap K F x) ≤ 1 := fun x => by simpa using degreeBounded.c (t := a 1) x u hu
  have e1 : a 0 - a 1 = algebraMap K F k * r := by rw [← hx, ← hkNorm]; exact congrArg Subtype.val hr
  have h3 : u (r - algebraMap K F (-c / k)) < 1 := by
    have := mul_lt_one_of_lt_of_le (u.map_sub_lt u0 u1) (hConstLe k⁻¹)
    rw [← map_mul] at this
    convert this using 2
    rw [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -e1
  have h4 : u ((r : F) ^ 2 + r * a 1 - algebraMap K F (-c / k * (-c / k + c))) < 1 := by
    have hLeOne18 : u (r : F) ≤ 1 := by simpa using u.map_add_le h3.le (hConstLe (-c / k))
    have hOneLeNorm4 := mul_lt_one_of_lt_of_le h3 (u.map_add_le (u.map_add_le hLeOne18 (hConstLe (-c / k))) (hConstLe c))
    have hProdLt := mul_lt_one_of_lt_of_le u1 hLeOne18
    rw [← map_mul] at hOneLeNorm4 hProdLt
    convert u.map_add_lt hOneLeNorm4 hProdLt using 2
    rw [map_mul, map_add]; ring
  have g2 : HasLevel 2 (r ^ 2 + r * tInUnitBall K (a 1)) := by gg
  have h5 := (C.spec.val 2 _ _ u c _ g2 (val_nonneg2 _) (le_of_nu_le le_rfl) hu u1 hcProp h4).trans_lt h1
  have hkNormLt : ‖k‖ < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← hkEq, ← size_pow, hm, C.nu_two2]; norm_num)
  have hLeOne18 : 1 ≤ ‖c / k‖ := by rw [norm_div, one_le_div p0, ← hkEq, ← nm]; exact c1
  have hOneLeNorm4 : 1 ≤ ‖1 - k‖ := le_of_not_gt fun b => by
    have := IsUltrametricDist.norm_add_le_max (1 - k) k
    rw [sub_add_cancel, norm_one] at this
    exact this.not_gt (max_lt b hkNormLt)
  rw [show -c / k * (-c / k + c) = c / k * (c / k * (1 - k)) by
    have := norm_pos_iff.1 p0
    field_simp; ring, norm_mul, norm_mul] at h5
  exact h5.not_ge (one_le_mul_of_one_le_of_one_le hLeOne18 (one_le_mul_of_one_le_of_one_le hLeOne18 hOneLeNorm4))

end ArithmeticCore.GaussNorm
