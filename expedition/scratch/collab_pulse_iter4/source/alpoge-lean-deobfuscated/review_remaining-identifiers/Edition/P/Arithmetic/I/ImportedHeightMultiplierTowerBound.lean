/- Reading edition
Combines the instance size bound with estimates for certificate depth, auxiliary products
and the height threshold to bound the imported height multiplier.
-/

import P.Arithmetic.C.CoordinateDualTowerPrerequisites

namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
open ArithmeticCore.Gadget ArithmeticCore.E.TowerArith

private theorem twentyFour_le_auxiliaryLength (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ auxiliaryLength s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem exponentR_le_auxiliaryLength (s q t : ℕ) : exponentR2 q t ≤ auxiliaryLength s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem certificateDepth_succ_le_two_pow (d q l : ℕ) : LocalCertificateExistence.certificateDepth q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + LocalCertificateExistence.firstPowerExponent q + 1) / 2) := by positivity
  have h : 4 ^ ((l + LocalCertificateExistence.firstPowerExponent q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold LocalCertificateExistence.firstPowerExponent; omega)
  unfold LocalCertificateExistence.certificateDepth
  omega

private theorem importedBelow_initialNumeratorDegree {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    ImportedBelow 0 y 20 (initialNumeratorDegree q s l m) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 y hy
  have Y : ImportedBelow 0 y 0 y := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have M : ImportedBelow 0 y 5 (m + 1) := tower_bound_of_le_two_pow hm
  show ImportedBelow 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.of_le2 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.of_le2 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

private theorem below_factorizationConstant {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    ImportedBelow 0 y 20 (factorizationConstant d q r) := by
  have n := @tower_bound_of_le_two_pow_twenty 0 y hy
  have Y : ImportedBelow 0 y 0 y := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have D := Y.of_le2 hd
  have Q := Y.of_le2 hq
  have R := Y.of_le2 hr
  show ImportedBelow 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

theorem height_multiplier_below : HeightMultiplierBelow := by
  intro d q t hq K
  have hl : 24 ≤ auxiliaryLength2 q t := twentyFour_le_auxiliaryLength _ q t hq
  have hr : exponentR2 q t ≤ auxiliaryLength2 q t := exponentR_le_auxiliaryLength _ q t
  have hy : 20 ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hd : d ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hq' : q ≤ towerInput2 d q t := by unfold towerInput2; omega
  have hl' : auxiliaryLength2 q t ≤ towerInput2 d q t := by unfold towerInput2; omega
  have O := (block_size_tower_bound (le_add_right hy) K.absorb_shift).restore_shift
  have B := (integer_vanishing_tower_bound (le_add_right hy) O.absorb_shift).restore_shift
  have A := importedBelow_initialNumeratorDegree (s := LocalCertificateExistence.rootAuxiliaryOffset q) hy hq' hl' (certificateDepth_succ_le_two_pow d q (auxiliaryLength2 q t))
  have C := below_factorizationConstant hy hd hq' (hr.trans hl')
  have n := @tower_bound_of_le_two_pow_twenty 0 _ hy
  have one : ImportedBelow 7 (towerInput2 d q t) 0 1 := tower_bound_of_le_two_pow_twenty hy 1
  have two : ImportedBelow 7 (towerInput2 d q t) 0 2 := tower_bound_of_le_two_pow_twenty hy 2
  have D : ImportedBelow 0 (towerInput2 d q t) 0 d := (tower_bound_of_le_two_pow Nat.lt_two_pow_self.le).of_le2 hd
  have X := ((n 3).mul A).add ((n 8).mul D)
  have P := (B.add one).mul O.up.up.up.up.up.up
  exact (((((X.up.up.up.up.up.up.up.add (two.mul P)).add one).mul
    C.up.up.up.up.up.up.up).add B).add P).add one |>.mono (by decide)

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.BinaryFormBounds.CoordDual
