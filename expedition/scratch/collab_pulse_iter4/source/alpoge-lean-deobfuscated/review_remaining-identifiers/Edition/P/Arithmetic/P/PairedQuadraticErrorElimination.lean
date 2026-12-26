/- Reading edition
Relates two quartic expressions through the octic equation and uses valuation estimates to
replace approximate paired quadratic relations with exact ones after adjusting eighth
roots of −1.
-/

import P.Arithmetic.O.OcticValueContextsAndReductions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

def shiftedQuarticDifference {B : Type} [CommRing B] (al Q w u : B) : B :=
  Q ^ 4 + 4 * al * w * Q ^ 3 + (6 * al ^ 2 * w ^ 2 - 4 * u ^ 2) * Q ^ 2 + (4 * al ^ 3 * w ^ 3 - 8 * al * w * u ^ 2) * Q

theorem quartic_defects_eq_of_octic {B : Type} [CommRing B] (x t z firstRoot secondRoot2 al : B) (eq : x ^ 8 + 1 = t ^ 8 + z ^ 8) (h1 : firstRoot ^ 8 = -1)
    (h2 : secondRoot2 ^ 8 = -1) (ha : al ^ 4 = 2) :
    shiftedQuarticDifference al (x ^ 2 + (firstRoot * t) ^ 2 - al * (z * secondRoot2)) (z * secondRoot2) (x * (firstRoot * t)) =
      shiftedQuarticDifference al (z ^ 2 + secondRoot2 ^ 2 - al * (x * (firstRoot * t))) (x * (firstRoot * t)) (z * secondRoot2) := by
  unfold shiftedQuarticDifference
  linear_combination eq + t ^ 8 * h1 - h2 - ((z * secondRoot2) ^ 4 - (x * (firstRoot * t)) ^ 4) * ha

theorem representation_of_paired_quadratics {F : Type} [Field F] (a : Fin 4 → F) (h3 : a 3 = 1) (firstRoot secondRoot2 al : F) (h1 : firstRoot ^ 8 = -1)
    (h2 : secondRoot2 ^ 8 = -1) (ha : al ^ 4 = 2) (hFirstEq13 : a 0 ^ 2 + (firstRoot * a 1) ^ 2 - al * (a 2 * secondRoot2) = 0)
    (hSecondEq9 : a 2 ^ 2 + secondRoot2 ^ 2 - al * (a 0 * (firstRoot * a 1)) = 0) : OctavicParametrization (signedEighthPowers a) := by
  refine ⟨1, al, a 0, firstRoot * a 1, a 2, secondRoot2, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [signedEighthPowers]
  · simp [signedEighthPowers, mul_pow, h1]
  · simp [signedEighthPowers]
  · simp [signedEighthPowers, h2, h3]
  · linear_combination hFirstEq13
  · linear_combination hSecondEq9

section
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t

theorem size_eq_one_of_pow_eight_eq_neg_one {z : A} (hz : z ^ 8 = -1) : unitBallNu z = 1 := by
  have := congrArg unitBallNu hz
  rw [size_pow, val_neg4, size_one4] at this
  exact (pow_eq_one_iff_of_nonneg (val_nonneg2 z) (by norm_num)).1 this

theorem fourth_root_two_size_bounds (C : CurveData K t) {al : A} (ha : al ^ 4 = 2) : unitBallNu al ^ 4 = 1 / 2 ∧ 0 < unitBallNu al ∧ 1 / 2 < unitBallNu al ^ 2 := by
  have hFourthPow : unitBallNu al ^ 4 = 1 / 2 := by rw [← size_pow, ha, C.nu_two2]
  have s0 : 0 < unitBallNu al := by
    rcases (val_nonneg2 al).lt_or_eq with h | h
    · exact h
    · rw [← h] at hFourthPow; norm_num at hFourthPow
  have s1 := size_le_one al
  refine ⟨hFourthPow, s0, ?_⟩
  by_contra h
  push_neg at h
  nlinarith [sq_nonneg (unitBallNu al), mul_nonneg (sq_nonneg (unitBallNu al)) (sub_nonneg.2 h)]

theorem reduce_x_z_of_small_differences (C : CurveData K t) (hx : unitBallNu (C.x - T) < 1) (hz : unitBallNu (C.z - 1) < 1) (R : ReductionSystem K t) (v : R.V) :
    R.ρ v C.x = R.T v ∧ R.ρ v C.z = 1 := by
  have a := R.z hx v
  have b := R.z hz v
  rw [map_sub] at a
  rw [map_sub, map_one] at b
  exact ⟨sub_eq_zero.1 a, sub_eq_zero.1 b⟩

theorem small_errors_eq_zero (C : CurveData K t) {firstRoot secondRoot2 al firstRel2 secondRel : A} (c1 : IsConstant firstRoot) (c2 : IsConstant secondRoot2) (hAlCancels : IsConstant al)
    (h1 : firstRoot ^ 8 = -1) (h2 : secondRoot2 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : unitBallNu (C.x - T) < 1) (hz : unitBallNu (C.z - 1) < 1)
    (e1 : firstRel2 = C.x ^ 2 + (firstRoot * T) ^ 2 - al * (C.z * secondRoot2)) (e2 : secondRel = C.z ^ 2 + secondRoot2 ^ 2 - al * (C.x * (firstRoot * T)))
    (hFirstLt4 : unitBallNu firstRel2 < unitBallNu (2 * al)) (hSecondLt3 : unitBallNu secondRel < unitBallNu (2 * al)) : firstRel2 = 0 ∧ secondRel = 0 := by
  have xRenaming := C.xRenaming
  have zRenaming := C.zRenaming
  have g1 : HasLevel 2 firstRel2 := by rw [e1]; gg
  have g2 : HasLevel 2 secondRel := by rw [e2]; gg
  have e := quartic_defects_eq_of_octic C.x T C.z firstRoot secondRoot2 al C.eq h1 h2 ha
  rw [← e1, ← e2] at e
  obtain ⟨hFourthPow, s0, hHalfLtSq⟩ := fourth_root_two_size_bounds C ha
  have hTwoAlSize : unitBallNu (2 * al) = unitBallNu al / 2 := by rw [(IsConstant.ofNat_mem2 2).size_mul3, C.nu_two2]; ring
  by_contra hNonzero
  obtain ⟨π, hPiCancels2, hπ⟩ := exists_constant_max_size firstRel2 secondRel
  have hp : 0 < unitBallNu π := by
    rw [hπ]
    by_cases hFirstEq13 : firstRel2 = 0
    · exact (size_pos_of_ne_zero fun hSecondEq9 => hNonzero ⟨hFirstEq13, hSecondEq9⟩).trans_le (le_max_right _ _)
    · exact (size_pos_of_ne_zero hFirstEq13).trans_le (le_max_left _ _)
  have hPiNe32 : π ≠ 0 := ne_zero_of_size_pos hp
  have hm : unitBallNu π < unitBallNu al / 2 := by rw [hπ, ← hTwoAlSize]; exact max_lt hFirstLt4 hSecondLt3
  obtain ⟨hFirstEq13, hFirstCancels, -, hRescale5⟩ := hPiCancels2.exists_factor_of_le ((le_max_left _ _).trans_eq hπ.symm : unitBallNu firstRel2 ≤ unitBallNu π)
  obtain ⟨hSecondEq9, hSecondCancels, -, hRadiusLe⟩ := hPiCancels2.exists_factor_of_le ((le_max_right _ _).trans_eq hπ.symm : unitBallNu secondRel ≤ unitBallNu π)
  have key : (2 ^ 2 * al ^ 3 * π) * ((C.z * secondRoot2) ^ 3 * hFirstEq13 - (C.x * (firstRoot * T)) ^ 3 * hSecondEq9) =
      -((2 ^ 3 * al * π) * ((C.x * (firstRoot * T)) * (C.z * secondRoot2) ^ 2 * hSecondEq9 - (C.z * secondRoot2) * (C.x * (firstRoot * T)) ^ 2 * hFirstEq13) +
        (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * secondRoot2) ^ 2 * hFirstEq13 ^ 2 - (C.x * (firstRoot * T)) ^ 2 * hSecondEq9 ^ 2)) +
        (2 ^ 2 * π ^ 2) * ((C.z * secondRoot2) ^ 2 * hSecondEq9 ^ 2 - (C.x * (firstRoot * T)) ^ 2 * hFirstEq13 ^ 2) +
        (2 ^ 2 * al * π ^ 3) * ((C.z * secondRoot2) * hFirstEq13 ^ 3 - (C.x * (firstRoot * T)) * hSecondEq9 ^ 3) +
        π ^ 4 * (hFirstEq13 ^ 4 - hSecondEq9 ^ 4)) := by
    rw [hFirstCancels, hSecondCancels] at e
    unfold shiftedQuarticDifference at e
    linear_combination e
  have hCancelsScaled : IsConstant (2 ^ 2 * al ^ 3 * π) := (((IsConstant.ofNat_mem2 2).pow 2).mul (hAlCancels.pow 3)).mul hPiCancels2
  have hRadiusScaledEq : unitBallNu (2 ^ 2 * al ^ 3 * π) = unitBallNu al ^ 3 * unitBallNu π / 4 := by
    rw [(((IsConstant.ofNat_mem2 2).pow 2).mul (hAlCancels.pow 3)).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]; ring
  have t1 : ∀ g, unitBallNu ((2 ^ 3 * al * π) * g) < unitBallNu al ^ 3 * unitBallNu π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [(((IsConstant.ofNat_mem2 2).pow 3).mul hAlCancels).size_mul3, ((IsConstant.ofNat_mem2 2).pow 3).size_mul3, size_pow, C.nu_two2]
    nlinarith [mul_pos (mul_pos s0 hp) (sub_pos.2 hHalfLtSq)]
  have t2 : ∀ g, unitBallNu ((2 * al ^ 2 * π ^ 2) * g) < unitBallNu al ^ 3 * unitBallNu π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [((IsConstant.ofNat_mem2 2).mul (hAlCancels.pow 2)).size_mul3, (IsConstant.ofNat_mem2 2).size_mul3, size_pow, size_pow, C.nu_two2]
    nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp) (by linarith : (0 : ℝ) < unitBallNu al - 2 * unitBallNu π)]
  have hSquareTermSmall : ∀ g, unitBallNu ((2 ^ 2 * π ^ 2) * g) < unitBallNu al ^ 3 * unitBallNu π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
    have : unitBallNu π < unitBallNu al ^ 3 := by nlinarith [mul_pos s0 (sub_pos.2 hHalfLtSq)]
    nlinarith [mul_pos hp (sub_pos.2 this)]
  have hMixedTermSmall : ∀ g, unitBallNu ((2 ^ 2 * al * π ^ 3) * g) < unitBallNu al ^ 3 * unitBallNu π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [(((IsConstant.ofNat_mem2 2).pow 2).mul hAlCancels).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
    nlinarith [mul_pos (mul_pos s0 hp) (mul_pos (by linarith : (0 : ℝ) < unitBallNu al - unitBallNu π)
      (by linarith : (0 : ℝ) < unitBallNu al + unitBallNu π))]
  have hQuarticTermSmall2 : ∀ g, unitBallNu (π ^ 4 * g) < unitBallNu al ^ 3 * unitBallNu π / 4 := fun g => by
    refine (size_mul_le_left _ _).trans_lt ?_
    rw [size_pow]
    have hd : (0 : ℝ) < unitBallNu al / 2 - unitBallNu π := by linarith
    nlinarith [pow_pos hp 4, mul_pos (pow_pos hp 3) hd, mul_pos (pow_pos hp 2) (pow_pos hd 2), mul_pos hp (pow_pos hd 3)]
  have hw : unitBallNu ((C.z * secondRoot2) ^ 3 * hFirstEq13 - (C.x * (firstRoot * T)) ^ 3 * hSecondEq9) < 1 := by
    refine hCancelsScaled.hSteps ?_
    rw [key, val_neg4, hRadiusScaledEq]
    exact size_add_lt (size_add_lt (size_add_lt (size_add_lt (t1 _) (t2 _)) (hSquareTermSmall _)) (hMixedTermSmall _)) (hQuarticTermSmall2 _)
  obtain ⟨R, -, -, r1, r2⟩ := C.red [(2, hFirstEq13), (2, hSecondEq9)] ⟨hRescale5 2 g1, hRadiusLe 2 g2⟩
  have hRhoVanishes : ∀ v, R.ρ v hFirstEq13 = 0 ∧ R.ρ v hSecondEq9 = 0 := fun v => by
    have e0 := R.z hw v
    obtain ⟨ex, hzRed⟩ := reduce_x_z_of_small_differences C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, hzRed, one_mul] at e0
    have n1 : R.ρ v firstRoot ≠ 0 := R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v
    have nu_two2 : R.ρ v secondRoot2 ≠ 0 := R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    have hGround9 := CharTwoValuedField.zero18 (y := R.ρ v secondRoot2 ^ 3 * R.ρ v hFirstEq13) (x := R.ρ v firstRoot ^ 3 * R.ρ v hSecondEq9) (R.rootAvoids v) (CharTwoValuedField.hAdjoinTop5 6)
      ((CharTwoValuedField.H.constant_mem (pow_mem (ReductionSystem.constant_mem (R := R) c1 v) 3)).mul (r2.1 v))
      ((CharTwoValuedField.H.constant_mem (pow_mem (ReductionSystem.constant_mem (R := R) c2 v) 3)).mul (r1.1 v)) (by linear_combination e0) (by norm_num)
    have hRhoSecondZero : R.ρ v hSecondEq9 = 0 := (mul_eq_zero.1 hGround9).resolve_left (pow_ne_zero 3 n1)
    rw [hRhoSecondZero, mul_zero, sub_zero] at e0
    exact ⟨(mul_eq_zero.1 e0).resolve_left (pow_ne_zero 3 nu_two2), hRhoSecondZero⟩
  have l1 : unitBallNu firstRel2 < unitBallNu π := by rw [hFirstCancels]; exact hPiCancels2.val_mul_lt_of_lt_one hPiNe32 ((R.ker hFirstEq13).2 fun v => (hRhoVanishes v).1)
  have exists_square_decomposition_of_fourth_pow : unitBallNu secondRel < unitBallNu π := by rw [hSecondCancels]; exact hPiCancels2.val_mul_lt_of_lt_one hPiNe32 ((R.ker hSecondEq9).2 fun v => (hRhoVanishes v).2)
  have := max_lt l1 exists_square_decomposition_of_fourth_pow
  rw [← hπ] at this
  exact lt_irrefl _ this

theorem twisted_products_size_eq_one (C : CurveData K t) {firstRoot secondRoot2 : A} (c1 : IsConstant firstRoot) (c2 : IsConstant secondRoot2) (h1 : firstRoot ^ 8 = -1) (h2 : secondRoot2 ^ 8 = -1)
    (hx : unitBallNu (C.x - T) < 1) (hz : unitBallNu (C.z - 1) < 1) :
    unitBallNu (C.z * secondRoot2) = 1 ∧ unitBallNu (C.x * (firstRoot * T)) = 1 := by
  constructor
  · have := C.nu_mul_eq_of_residues_ne_zero (u := C.z * secondRoot2) (g := 1) fun R v => by
      rw [map_mul, (reduce_x_z_of_small_differences C hx hz R v).2, one_mul]; exact R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    simpa [size_one4] using this
  · have := C.nu_mul_eq_of_residues_ne_zero (u := C.x * (firstRoot * T)) (g := 1) fun R v => by
      rw [map_mul, map_mul, (reduce_x_z_of_small_differences C hx hz R v).1]
      exact mul_ne_zero (CharTwoValuedField.t_ne_zero (R.rootAvoids v)) (mul_ne_zero (R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v) (CharTwoValuedField.t_ne_zero (R.rootAvoids v)))
    simpa [size_one4] using this

theorem rescale_constant_multiple_approx {π Q e w : A} (hPiCancels2 : IsConstant π) (ce : IsConstant e) (hw : unitBallNu w = 1) (hQ : unitBallNu Q ≤ unitBallNu π)
    (h : unitBallNu (Q - e * w) < unitBallNu π) : ∃ q f, Q = π * q ∧ e = π * f ∧ IsConstant f ∧ unitBallNu (q - f * w) < 1 := by
  have he : unitBallNu e ≤ unitBallNu π := by
    have : unitBallNu (e * w) ≤ unitBallNu π := by
      have := size_sub_le2 hQ h.le
      rwa [sub_sub_cancel] at this
    rwa [ce.size_mul3, hw, mul_one] at this
  obtain ⟨f, rfl, cf, -⟩ := hPiCancels2.exists_factor_of_le he
  obtain ⟨q, rfl, -, -⟩ := hPiCancels2.exists_factor_of_le hQ
  refine ⟨q, f, rfl, rfl, cf ce, hPiCancels2.hSteps ?_⟩
  rw [show π * (q - f * w) = π * q - π * f * w by ring]
  exact h

theorem quartic_error_terms_lt_main {s m : ℝ} (s0 : 0 < s) (hHalfLtSq : 1 / 2 < s ^ 2) (hFourthPow : s ^ 4 = 1 / 2) (hp : s / 2 < m)
    (hProdLtOne : 2 * s * m < 1) (m1 : m ≤ 1) :
    (1 / 2) ^ 2 * s ^ 3 * m < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 3 * s * m < s ^ 2 * m ^ 2 / 2 ∧
      (1 / 2) ^ 2 * m ^ 2 < s ^ 2 * m ^ 2 / 2 ∧ (1 / 2) ^ 2 * s * m ^ 3 < s ^ 2 * m ^ 2 / 2 ∧
      m ^ 4 < s ^ 2 * m ^ 2 / 2 := by
  have hp0 : 0 < m := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos (mul_pos (pow_pos s0 2) hp0) (by linarith : (0 : ℝ) < 2 * m - s)]
  · have : 0 < 4 * s * m - 1 := by nlinarith [mul_pos s0 (by linarith : (0 : ℝ) < m - s / 2)]
    nlinarith [mul_pos (mul_pos s0 hp0) this]
  · nlinarith [mul_pos (pow_pos hp0 2) (sub_pos.2 hHalfLtSq)]
  · have s1 : s ≤ 1 := by nlinarith
    have : 0 < 2 * s - m := by nlinarith
    nlinarith [mul_pos (mul_pos s0 (pow_pos hp0 2)) this]
  · have hTwoMSqLt : 2 * m ^ 2 < s ^ 2 := by
      nlinarith [mul_pos (pow_pos s0 2) (pow_pos hp0 2), mul_pos (mul_pos s0 hp0) (by linarith : (0 : ℝ) < 1 - 2 * s * m)]
    nlinarith [mul_pos (pow_pos hp0 2) (by linarith : (0 : ℝ) < s ^ 2 - 2 * m ^ 2)]

theorem exists_exact_twisted_quadratics (C : CurveData K t) {firstRoot secondRoot2 al e1 e2 : A} (c1 : IsConstant firstRoot) (c2 : IsConstant secondRoot2) (hAlCancels : IsConstant al) (hEOne3 : IsConstant e1)
    (hComm6 : IsConstant e2) (h1 : firstRoot ^ 8 = -1) (h2 : secondRoot2 ^ 8 = -1) (ha : al ^ 4 = 2) (hx : unitBallNu (C.x - T) < 1)
    (hz : unitBallNu (C.z - 1) < 1) (hFirstLt4 : unitBallNu (al * e1) < unitBallNu (2 : A)) (hSecondLt3 : unitBallNu (al * e2) < unitBallNu (2 : A))
    (r1 : unitBallNu (C.x ^ 2 + (firstRoot * T) ^ 2 - al * (C.z * secondRoot2) - e1 * (C.z * secondRoot2)) < unitBallNu (2 * al))
    (r2 : unitBallNu (C.z ^ 2 + secondRoot2 ^ 2 - al * (C.x * (firstRoot * T)) - e2 * (C.x * (firstRoot * T))) < unitBallNu (2 * al)) :
    ∃ altFirstRoot altSecondRoot : A, IsConstant altFirstRoot ∧ IsConstant altSecondRoot ∧ altFirstRoot ^ 8 = -1 ∧ altSecondRoot ^ 8 = -1 ∧ C.x ^ 2 + (altFirstRoot * T) ^ 2 - al * (C.z * altSecondRoot) = 0 ∧
      C.z ^ 2 + altSecondRoot ^ 2 - al * (C.x * (altFirstRoot * T)) = 0 := by
  have xRenaming := C.xRenaming
  have zRenaming := C.zRenaming
  obtain ⟨hFourthPow, s0, hHalfLtSq⟩ := fourth_root_two_size_bounds C ha
  have hTwoAlSize : unitBallNu (2 * al) = unitBallNu al / 2 := by rw [(IsConstant.ofNat_mem2 2).size_mul3, C.nu_two2]; ring
  have hDoubleCancels : IsConstant (2 * al) := (IsConstant.ofNat_mem2 2).mul hAlCancels
  have s1 : unitBallNu al < 1 := by nlinarith [size_le_one al]
  obtain ⟨hUnitLeft, hUnitRight⟩ := twisted_products_size_eq_one C c1 c2 h1 h2 hx hz
  set firstRel2 := C.x ^ 2 + (firstRoot * T) ^ 2 - al * (C.z * secondRoot2) with hFirstRelation3
  set secondRel := C.z ^ 2 + secondRoot2 ^ 2 - al * (C.x * (firstRoot * T)) with hSecondRelation3
  have g1 : HasLevel 2 firstRel2 := by rw [hFirstRelation3]; gg
  have g2 : HasLevel 2 secondRel := by rw [hSecondRelation3]; gg
  have e := quartic_defects_eq_of_octic C.x T C.z firstRoot secondRoot2 al C.eq h1 h2 ha
  rw [← hFirstRelation3, ← hSecondRelation3] at e
  have hRadiusE1Small : unitBallNu e1 < 1 / (2 * unitBallNu al) := by
    rw [hAlCancels.size_mul3, C.nu_two2] at hFirstLt4; rw [lt_div_iff₀ (by positivity)]; linarith
  have hRadiusE2Small : unitBallNu e2 < 1 / (2 * unitBallNu al) := by
    rw [hAlCancels.size_mul3, C.nu_two2] at hSecondLt3; rw [lt_div_iff₀ (by positivity)]; linarith
  have hRadiusInertSmall : unitBallNu firstRel2 < 1 / (2 * unitBallNu al) := by
    have : unitBallNu (e1 * (C.z * secondRoot2)) < 1 / (2 * unitBallNu al) := by rw [hEOne3.size_mul3, hUnitLeft, mul_one]; exact hRadiusE1Small
    have hh := size_add_lt (r1.trans_le (by rw [hTwoAlSize]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  have hRadiusThetaSmall : unitBallNu secondRel < 1 / (2 * unitBallNu al) := by
    have : unitBallNu (e2 * (C.x * (firstRoot * T))) < 1 / (2 * unitBallNu al) := by rw [hComm6.size_mul3, hUnitRight, mul_one]; exact hRadiusE2Small
    have hh := size_add_lt (r2.trans_le (by rw [hTwoAlSize]; rw [le_div_iff₀ (by positivity)]; nlinarith)) this
    rwa [sub_add_cancel] at hh
  rcases lt_trichotomy (max (unitBallNu firstRel2) (unitBallNu secondRel)) (unitBallNu (2 * al)) with hM | hM | hM
  · obtain ⟨a1, a2⟩ := small_errors_eq_zero C c1 c2 hAlCancels h1 h2 ha hx hz hFirstRelation3 hSecondRelation3 ((le_max_left _ _).trans_lt hM)
      ((le_max_right _ _).trans_lt hM)
    exact ⟨firstRoot, secondRoot2, c1, c2, h1, h2, a1, a2⟩
  ·
    obtain ⟨hFirstEq13, f1, hFirstCancels, -, hFirstApprox, d1⟩ := rescale_constant_multiple_approx hDoubleCancels hEOne3 hUnitLeft ((le_max_left _ _).trans_eq hM) r1
    obtain ⟨hSecondEq9, f2, hSecondCancels, -, hSecondApprox, d2⟩ := rescale_constant_multiple_approx hDoubleCancels hComm6 hUnitRight ((le_max_right _ _).trans_eq hM) r2
    have key : (2 : A) ^ 4 * (((C.z * secondRoot2) ^ 2 * hFirstEq13 * (C.z * secondRoot2 + hFirstEq13) - (C.x * (firstRoot * T)) ^ 2 * hSecondEq9 * (C.x * (firstRoot * T) + hSecondEq9)) +
        (2 * (hFirstEq13 ^ 4 - hSecondEq9 ^ 4) + 2 ^ 2 * ((C.z * secondRoot2) * hFirstEq13 ^ 3 - (C.x * (firstRoot * T)) * hSecondEq9 ^ 3) +
          2 * ((C.z * secondRoot2) ^ 2 * hFirstEq13 ^ 2 - (C.x * (firstRoot * T)) ^ 2 * hSecondEq9 ^ 2) -
          al ^ 2 * ((C.x * (firstRoot * T)) ^ 2 * hFirstEq13 ^ 2 - (C.z * secondRoot2) ^ 2 * hSecondEq9 ^ 2) -
          al ^ 2 * ((C.z * secondRoot2) * (C.x * (firstRoot * T)) ^ 2 * hFirstEq13 - (C.x * (firstRoot * T)) * (C.z * secondRoot2) ^ 2 * hSecondEq9))) = 0 := by
      rw [hFirstCancels, hSecondCancels] at e
      unfold shiftedQuarticDifference at e
      linear_combination e - (16 * (hFirstEq13 ^ 4 - hSecondEq9 ^ 4) + 32 * ((C.z * secondRoot2) * hFirstEq13 ^ 3 - (C.x * (firstRoot * T)) * hSecondEq9 ^ 3) +
        24 * ((C.z * secondRoot2) ^ 2 * hFirstEq13 ^ 2 - (C.x * (firstRoot * T)) ^ 2 * hSecondEq9 ^ 2) +
        8 * ((C.z * secondRoot2) ^ 3 * hFirstEq13 - (C.x * (firstRoot * T)) ^ 3 * hSecondEq9)) * ha
    have hFactorEqZero := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 4 C.two_ne_zero2)
    have hDoubleSmall : ∀ g : A, unitBallNu (2 * g) < 1 := fun g => (size_mul_le_left _ _).trans_lt (by rw [C.nu_two2]; norm_num)
    have hFourTimesSmall : ∀ g : A, unitBallNu (2 ^ 2 * g) < 1 := fun g => (size_mul_le_left _ _).trans_lt (by rw [size_pow, C.nu_two2]; norm_num)
    have hSquareMulSmall : ∀ g : A, unitBallNu (al ^ 2 * g) < 1 := fun g => (size_mul_le_left _ _).trans_lt (by
      rw [size_pow]; nlinarith [val_nonneg2 al])
    have hw : unitBallNu ((C.z * secondRoot2) ^ 2 * hFirstEq13 * (C.z * secondRoot2 + hFirstEq13) - (C.x * (firstRoot * T)) ^ 2 * hSecondEq9 * (C.x * (firstRoot * T) + hSecondEq9)) < 1 := by
      rw [eq_neg_of_add_eq_zero_left hFactorEqZero, val_neg4]
      exact size_sub_lt (size_sub_lt (size_add_lt (size_add_lt (hDoubleSmall _) (hFourTimesSmall _)) (hDoubleSmall _)) (hSquareMulSmall _)) (hSquareMulSmall _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have hFirstZero2 := R.z d1 v
    have hSecondZero := R.z d2 v
    obtain ⟨ex, hzRed⟩ := reduce_x_z_of_small_differences C hx hz R v
    simp only [map_sub, map_mul, map_add, map_pow, ex, hzRed, one_mul] at e0 hFirstZero2 hSecondZero
    rw [sub_eq_zero.1 hFirstZero2, sub_eq_zero.1 hSecondZero] at e0
    have n1 : R.ρ v firstRoot ≠ 0 := R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v
    have nu_two2 : R.ρ v secondRoot2 ≠ 0 := R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    have hGround9 := CharTwoValuedField.zero18 (y := R.ρ v secondRoot2 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)))
      (x := R.ρ v firstRoot ^ 4 * (R.ρ v f2 * (1 + R.ρ v f2))) (R.rootAvoids v) (CharTwoValuedField.hAdjoinTop5 8)
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c1 v) 4) (mul_mem (ReductionSystem.constant_mem (R := R) hSecondApprox v)
        (add_mem (one_mem _) (ReductionSystem.constant_mem (R := R) hSecondApprox v)))))
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c2 v) 4) (mul_mem (ReductionSystem.constant_mem (R := R) hFirstApprox v)
        (add_mem (one_mem _) (ReductionSystem.constant_mem (R := R) hFirstApprox v))))) (by linear_combination e0) (by norm_num)
    have hRhoSecondZero := (mul_eq_zero.1 hGround9).resolve_left (pow_ne_zero 4 n1)
    have hProdZero10 : R.ρ v secondRoot2 ^ 4 * (R.ρ v f1 * (1 + R.ρ v f1)) = 0 := by
      linear_combination e0 + (R.T v) ^ 8 * R.ρ v firstRoot ^ 4 * hRhoSecondZero
    have k1' := (mul_eq_zero.1 hProdZero10).resolve_left (pow_ne_zero 4 nu_two2)
    have ch : ∀ f q w : A, IsConstant f → unitBallNu (q - f * w) < 1 → R.ρ v f * (1 + R.ρ v f) = 0 →
        unitBallNu q < 1 ∨ unitBallNu (q + w) < 1 := fun f q w cf d k => by
      rcases mul_eq_zero.1 k with k | k
      · left
        have hSizeLt : unitBallNu f < 1 := R.size_lt_one f cf v k
        have := size_add_lt d ((size_mul_le_left f w).trans_lt hSizeLt)
        rwa [sub_add_cancel] at this
      · right
        have hSizeLt : unitBallNu (1 + f) < 1 := R.size_lt_one (1 + f) (IsConstant.one2.add cf) v (by rw [map_add, map_one]; exact k)
        have := size_add_lt d ((size_mul_le_left (1 + f) w).trans_lt hSizeLt)
        rwa [show q - f * w + (1 + f) * w = q + w by ring] at this
    have hNegEighthRoot : ∀ {z : A}, z ^ 8 = -1 → (-z) ^ 8 = -1 := fun h => by rw [neg_pow, h]; norm_num
    obtain ⟨altSecondRoot, hRootCancels, hRootEighthPow, hRootSqTop, hRootExtra⟩ : ∃ altSecondRoot : A, IsConstant altSecondRoot ∧ altSecondRoot ^ 8 = -1 ∧ altSecondRoot ^ 2 = secondRoot2 ^ 2 ∧
        unitBallNu (C.x ^ 2 + (firstRoot * T) ^ 2 - al * (C.z * altSecondRoot)) < unitBallNu (2 * al) := by
      rcases ch _ _ _ hFirstApprox d1 k1' with h | h
      · exact ⟨secondRoot2, c2, h2, rfl, by rw [← hFirstRelation3, hFirstCancels]; exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hTwoAlSize]; linarith)) h⟩
      · refine ⟨-secondRoot2, c2.neg_mem2, hNegEighthRoot h2, neg_sq secondRoot2, ?_⟩
        rw [show C.x ^ 2 + (firstRoot * T) ^ 2 - al * (C.z * -secondRoot2) = firstRel2 + 2 * al * (C.z * secondRoot2) by rw [hFirstRelation3]; ring, hFirstCancels,
          show 2 * al * hFirstEq13 + 2 * al * (C.z * secondRoot2) = 2 * al * (hFirstEq13 + C.z * secondRoot2) by ring]
        exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hTwoAlSize]; linarith)) h
    obtain ⟨altFirstRoot, hWeightCancels, hw1, hWeightSqTrace, hWeightExtra⟩ : ∃ altFirstRoot : A, IsConstant altFirstRoot ∧ altFirstRoot ^ 8 = -1 ∧ altFirstRoot ^ 2 = firstRoot ^ 2 ∧
        unitBallNu (C.z ^ 2 + secondRoot2 ^ 2 - al * (C.x * (altFirstRoot * T))) < unitBallNu (2 * al) := by
      rcases ch _ _ _ hSecondApprox d2 hRhoSecondZero with h | h
      · exact ⟨firstRoot, c1, h1, rfl, by rw [← hSecondRelation3, hSecondCancels]; exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hTwoAlSize]; linarith)) h⟩
      · refine ⟨-firstRoot, c1.neg_mem2, hNegEighthRoot h1, neg_sq firstRoot, ?_⟩
        rw [show C.z ^ 2 + secondRoot2 ^ 2 - al * (C.x * (-firstRoot * T)) = secondRel + 2 * al * (C.x * (firstRoot * T)) by rw [hSecondRelation3]; ring, hSecondCancels,
          show 2 * al * hSecondEq9 + 2 * al * (C.x * (firstRoot * T)) = 2 * al * (hSecondEq9 + C.x * (firstRoot * T)) by ring]
        exact hDoubleCancels.val_mul_lt_of_lt_one (ne_zero_of_size_pos (by rw [hTwoAlSize]; linarith)) h
    have s1' : (altFirstRoot * T) ^ 2 = (firstRoot * T) ^ 2 := by rw [mul_pow, mul_pow, hWeightSqTrace]
    obtain ⟨a1, a2⟩ := small_errors_eq_zero C hWeightCancels hRootCancels hAlCancels hw1 hRootEighthPow ha hx hz rfl rfl (by rw [s1']; exact hRootExtra)
      (by rw [hRootSqTop]; exact hWeightExtra)
    exact ⟨altFirstRoot, altSecondRoot, hWeightCancels, hRootCancels, hw1, hRootEighthPow, a1, a2⟩
  ·
    exfalso
    obtain ⟨π, hPiCancels2, hπ⟩ := exists_constant_max_size firstRel2 secondRel
    have hp : unitBallNu (2 * al) < unitBallNu π := hπ ▸ hM
    have hp0 : 0 < unitBallNu π := (val_nonneg2 _).trans_lt hp
    have hPiNe32 : π ≠ 0 := ne_zero_of_size_pos hp0
    have hm1 : unitBallNu π < 1 / (2 * unitBallNu al) := by rw [hπ]; exact max_lt hRadiusInertSmall hRadiusThetaSmall
    rw [hTwoAlSize] at hp
    have hProdLtOne : 2 * unitBallNu al * unitBallNu π < 1 := by rwa [lt_div_iff₀ (by positivity), mul_comm] at hm1
    obtain ⟨hFirstEq13, f1, hFirstCancels, -, hFirstApprox, d1⟩ := rescale_constant_multiple_approx hPiCancels2 hEOne3 hUnitLeft ((le_max_left _ _).trans_eq hπ.symm) (r1.trans (by rw [hTwoAlSize]; exact hp))
    obtain ⟨hSecondEq9, f2, hSecondCancels, -, hSecondApprox, d2⟩ := rescale_constant_multiple_approx hPiCancels2 hComm6 hUnitRight ((le_max_right _ _).trans_eq hπ.symm) (r2.trans (by rw [hTwoAlSize]; exact hp))
    have key : (2 * al ^ 2 * π ^ 2) * (3 * ((C.z * secondRoot2) ^ 2 * hFirstEq13 ^ 2 - (C.x * (firstRoot * T)) ^ 2 * hSecondEq9 ^ 2)) =
        -((2 ^ 2 * al ^ 3 * π) * ((C.z * secondRoot2) ^ 3 * hFirstEq13 - (C.x * (firstRoot * T)) ^ 3 * hSecondEq9) +
          (2 ^ 3 * al * π) * ((C.x * (firstRoot * T)) * (C.z * secondRoot2) ^ 2 * hSecondEq9 - (C.z * secondRoot2) * (C.x * (firstRoot * T)) ^ 2 * hFirstEq13) +
          (2 ^ 2 * π ^ 2) * ((C.z * secondRoot2) ^ 2 * hSecondEq9 ^ 2 - (C.x * (firstRoot * T)) ^ 2 * hFirstEq13 ^ 2) +
          (2 ^ 2 * al * π ^ 3) * ((C.z * secondRoot2) * hFirstEq13 ^ 3 - (C.x * (firstRoot * T)) * hSecondEq9 ^ 3) + π ^ 4 * (hFirstEq13 ^ 4 - hSecondEq9 ^ 4)) := by
      rw [hFirstCancels, hSecondCancels] at e
      unfold shiftedQuarticDifference at e
      linear_combination e
    have hCancelsQuadratic : IsConstant (2 * al ^ 2 * π ^ 2) := ((IsConstant.ofNat_mem2 2).mul (hAlCancels.pow 2)).mul (hPiCancels2.pow 2)
    have hRadiusQuadraticEq : unitBallNu (2 * al ^ 2 * π ^ 2) = unitBallNu al ^ 2 * unitBallNu π ^ 2 / 2 := by
      rw [((IsConstant.ofNat_mem2 2).mul (hAlCancels.pow 2)).size_mul3, (IsConstant.ofNat_mem2 2).size_mul3, size_pow, size_pow, C.nu_two2]; ring
    have u1 : ∀ g, unitBallNu ((2 ^ 2 * al ^ 3 * π) * g) < unitBallNu al ^ 2 * unitBallNu π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [(((IsConstant.ofNat_mem2 2).pow 2).mul (hAlCancels.pow 3)).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hHalfLtSq hFourthPow hp hProdLtOne (size_le_one π)).1]
    have hCubicTermSmall : ∀ g, unitBallNu ((2 ^ 3 * al * π) * g) < unitBallNu al ^ 2 * unitBallNu π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [(((IsConstant.ofNat_mem2 2).pow 3).mul hAlCancels).size_mul3, ((IsConstant.ofNat_mem2 2).pow 3).size_mul3, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hHalfLtSq hFourthPow hp hProdLtOne (size_le_one π)).2.1]
    have hSquareTermSmall2 : ∀ g, unitBallNu ((2 ^ 2 * π ^ 2) * g) < unitBallNu al ^ 2 * unitBallNu π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hHalfLtSq hFourthPow hp hProdLtOne (size_le_one π)).2.2.1]
    have u4 : ∀ g, unitBallNu ((2 ^ 2 * al * π ^ 3) * g) < unitBallNu al ^ 2 * unitBallNu π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [(((IsConstant.ofNat_mem2 2).pow 2).mul hAlCancels).size_mul3, ((IsConstant.ofNat_mem2 2).pow 2).size_mul3, size_pow, size_pow, C.nu_two2]
      linarith only [(quartic_error_terms_lt_main s0 hHalfLtSq hFourthPow hp hProdLtOne (size_le_one π)).2.2.2.1]
    have hQuarticTermSmall : ∀ g, unitBallNu (π ^ 4 * g) < unitBallNu al ^ 2 * unitBallNu π ^ 2 / 2 := fun g => by
      refine (size_mul_le_left _ _).trans_lt ?_
      rw [size_pow]
      linarith only [(quartic_error_terms_lt_main s0 hHalfLtSq hFourthPow hp hProdLtOne (size_le_one π)).2.2.2.2]
    have hw : unitBallNu (3 * ((C.z * secondRoot2) ^ 2 * hFirstEq13 ^ 2 - (C.x * (firstRoot * T)) ^ 2 * hSecondEq9 ^ 2)) < 1 := by
      refine hCancelsQuadratic.hSteps ?_
      rw [key, val_neg4, hRadiusQuadraticEq]
      exact size_add_lt (size_add_lt (size_add_lt (size_add_lt (u1 _) (hCubicTermSmall _)) (hSquareTermSmall2 _)) (u4 _)) (hQuarticTermSmall _)
    obtain ⟨R, -⟩ := C.red [] trivial
    have v := R.root
    have e0 := R.z hw v
    have hFirstZero2 := R.z d1 v
    have hSecondZero := R.z d2 v
    have hRhoTwoZero : R.ρ v (2 : A) = 0 := R.z (by rw [C.nu_two2]; norm_num) v
    have hRhoThreeEqOne : R.ρ v (3 : A) = 1 := by
      rw [show (3 : A) = 1 + 2 by norm_num, map_add, map_one, hRhoTwoZero, add_zero]
    obtain ⟨ex, hzRed⟩ := reduce_x_z_of_small_differences C hx hz R v
    simp only [map_sub, map_mul, map_pow, ex, hzRed, one_mul, hRhoThreeEqOne] at e0 hFirstZero2 hSecondZero
    rw [sub_eq_zero.1 hFirstZero2, sub_eq_zero.1 hSecondZero] at e0
    have hGaussApplied := (R.G v).eq_of_sq_eq (x := R.ρ v secondRoot2 * (R.ρ v f1 * R.ρ v secondRoot2))
      (y := R.T v * (R.ρ v firstRoot * R.T v) * (R.ρ v f2 * (R.T v * (R.ρ v firstRoot * R.T v)))) (by linear_combination e0)
    have n1 : R.ρ v firstRoot ≠ 0 := R.nz c1 (size_eq_one_of_pow_eight_eq_neg_one h1) v
    have nu_two2 : R.ρ v secondRoot2 ≠ 0 := R.nz c2 (size_eq_one_of_pow_eight_eq_neg_one h2) v
    have hGround9 := CharTwoValuedField.zero18 (y := R.ρ v secondRoot2 ^ 2 * R.ρ v f1) (x := R.ρ v firstRoot ^ 2 * R.ρ v f2) (R.rootAvoids v) (CharTwoValuedField.hAdjoinTop5 4)
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c1 v) 2) (ReductionSystem.constant_mem (R := R) hSecondApprox v)))
      (CharTwoValuedField.H.constant_mem (mul_mem (pow_mem (ReductionSystem.constant_mem (R := R) c2 v) 2) (ReductionSystem.constant_mem (R := R) hFirstApprox v))) (by linear_combination hGaussApplied)
      (by norm_num)
    have hRhoSecondZero := (mul_eq_zero.1 hGround9).resolve_left (pow_ne_zero 2 n1)
    have hProdZero10 : R.ρ v secondRoot2 ^ 2 * R.ρ v f1 = 0 := by linear_combination hGaussApplied + (R.T v) ^ 4 * R.ρ v firstRoot ^ 2 * hRhoSecondZero
    have k1' := (mul_eq_zero.1 hProdZero10).resolve_left (pow_ne_zero 2 nu_two2)
    have l1 : unitBallNu hFirstEq13 < 1 := by
      have := size_add_lt d1 ((size_mul_le_left f1 (C.z * secondRoot2)).trans_lt (R.size_lt_one f1 hFirstApprox v k1'))
      rwa [sub_add_cancel] at this
    have exists_square_decomposition_of_fourth_pow : unitBallNu hSecondEq9 < 1 := by
      have := size_add_lt d2 ((size_mul_le_left f2 (C.x * (firstRoot * T))).trans_lt (R.size_lt_one f2 hSecondApprox v hRhoSecondZero))
      rwa [sub_add_cancel] at this
    have m1 : unitBallNu firstRel2 < unitBallNu π := by rw [hFirstCancels]; exact hPiCancels2.val_mul_lt_of_lt_one hPiNe32 l1
    have hRadiusThetaLt : unitBallNu secondRel < unitBallNu π := by rw [hSecondCancels]; exact hPiCancels2.val_mul_lt_of_lt_one hPiNe32 exists_square_decomposition_of_fourth_pow
    have := max_lt m1 hRadiusThetaLt
    rw [← hπ] at this
    exact lt_irrefl _ this

end
end ArithmeticCore.GaussNorm
