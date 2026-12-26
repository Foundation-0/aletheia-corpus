/- Reading edition
Uses the three frame roots to construct an additive bijection with a Legendre model,
compute its j-invariant and describe the Galois action on transformed coordinates.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
import P.AdditionalResults.L.LegendreCurveIsogenyStatements
import P.AdditionalResults.W.WeierstrassCoordinatePointMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.C.CoordinateMaps2

open CyclicIsogenyBounds CyclicIsogenyBounds.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem root_one_sub_zero_ne_zero (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem root_two_sub_zero_ne_zero (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem root_two_sub_one_ne_zero (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_scale_ne_zero (fr : Frame W) : fr.s ≠ 0 := fun h0 => root_one_sub_zero_ne_zero fr (by rw [← fr.sq, h0]; ring)

theorem root_gap_eq_scale_sq (fr : Frame W) : fr.logDeriv2 = fr.s ^ 2 := by rw [Frame.logDeriv2, fr.sq]

theorem root_one_eq_zero_add_scale_sq (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem lambda_eq_root_diff_div_scale_sq (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem frame_lambda_ne_zero2 (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (root_two_sub_zero_ne_zero fr) (root_one_sub_zero_ne_zero fr)

theorem frame_lambda_ne_one2 (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (root_one_sub_zero_ne_zero fr)] at h
  exact root_two_sub_one_ne_zero fr (by linear_combination h)

theorem frame_root_cubic_eq_zero (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem coefficients_eq_root_expressions (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have hRootZero := frame_root_cubic_eq_zero fr 0
  have r1 := frame_root_cubic_eq_zero fr 1
  have r2 := frame_root_cubic_eq_zero fr 2
  have hFrameEq := root_one_sub_zero_ne_zero fr
  have hFrameAux := root_two_sub_zero_ne_zero fr
  have h21 := root_two_sub_one_ne_zero fr
  have hQuadE1E0 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ hFrameEq (by linear_combination r1 - hRootZero)
  have hQuadE2E0 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ hFrameAux (by linear_combination r2 - hRootZero)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination hQuadE2E0 - hQuadE1E0)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have hMapBFour : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have hMapBSix : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, hMapBFour, hMapBSix] at hRootZero
  rw [hb2, hMapBFour] at hQuadE1E0
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have hA4Eq : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at hQuadE1E0; linear_combination hQuadE1E0 / 4
  refine ⟨v2, hA4Eq, ?_⟩
  rw [v2, hA4Eq] at hRootZero
  linear_combination hRootZero / 4

local notation "baseFieldClosure" => AlgebraicClosure K

theorem baseChange_a1 : (W.toAffine⁄baseFieldClosure).a₁ = φ W.a₁ := rfl
theorem baseChange_a2 : (W.toAffine⁄baseFieldClosure).a₂ = φ W.a₂ := rfl
theorem baseChange_a3 : (W.toAffine⁄baseFieldClosure).a₃ = φ W.a₃ := rfl
theorem baseChange_a4 : (W.toAffine⁄baseFieldClosure).a₄ = φ W.a₄ := rfl
theorem baseChange_a6 : (W.toAffine⁄baseFieldClosure).a₆ = φ W.a₆ := rfl

theorem legendre_a1 (l : baseFieldClosure) : (legendreCurveAt l).toAffine.a₁ = 0 := rfl
theorem legendre_a2 (l : baseFieldClosure) : (legendreCurveAt l).toAffine.a₂ = -(1 + l) := rfl
theorem legendre_a3 (l : baseFieldClosure) : (legendreCurveAt l).toAffine.a₃ = 0 := rfl
theorem legendre_a4 (l : baseFieldClosure) : (legendreCurveAt l).toAffine.a₄ = l := rfl
theorem legendre_a6 (l : baseFieldClosure) : (legendreCurveAt l).toAffine.a₆ = 0 := rfl

theorem legendre_affine_discriminant (l : baseFieldClosure) : (legendreCurveAt l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [legendreCurveAt, legendreA2Coeff, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem frame_model_discriminant_ne_zero (fr : Frame W) : (legendreCurveAt fr.lam).toAffine.Δ ≠ 0 := by
  rw [legendre_affine_discriminant]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (frame_lambda_ne_zero2 fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (frame_lambda_ne_one2 fr)))

theorem equation_iff_frame_equation (fr : Frame W) (x y : baseFieldClosure) :
    (W.toAffine⁄baseFieldClosure).Equation x y ↔ (legendreCurveAt fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, h6⟩ := coefficients_eq_root_expressions fr
  have hs := frame_scale_ne_zero fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, root_gap_eq_scale_sq, lambda_eq_root_diff_div_scale_sq]
    rw [h2, h4, h6, root_one_eq_zero_add_scale_sq]
    field_simp
    ring
  rw [equation_iff, equation_iff, baseChange_a1, baseChange_a2, baseChange_a3, baseChange_a4, baseChange_a6, legendre_a1, legendre_a2, legendre_a3, legendre_a4, legendre_a6]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem baseChange_discriminant_ne_zero [W.IsElliptic] : (W.toAffine⁄baseFieldClosure).Δ ≠ 0 := by
  rw [show (W.toAffine⁄baseFieldClosure).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem frame_preserves_nonsingular (fr : Frame W) (x y : baseFieldClosure) (h : (W.toAffine⁄baseFieldClosure).Nonsingular x y) :
    (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (frame_model_discriminant_ne_zero fr)).1 ((equation_iff_frame_equation fr x y).1 h.1)

theorem frame_reflects_nonsingular [W.IsElliptic] (fr : Frame W) (x y : baseFieldClosure)
    (h : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄baseFieldClosure).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero baseChange_discriminant_ne_zero).1 ((equation_iff_frame_equation fr x y).2 h.1)

theorem frame_y_negY (fr : Frame W) (x y : baseFieldClosure) :
    fr.Y x ((W.toAffine⁄baseFieldClosure).negY x y) = (legendreCurveAt fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := frame_scale_ne_zero fr
  simp only [negY, Frame.Y, root_gap_eq_scale_sq, baseChange_a1, baseChange_a3, legendre_a1, legendre_a3]
  field_simp
  ring

theorem frame_x_injective (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, root_gap_eq_scale_sq] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (frame_scale_ne_zero fr))).1 h)

theorem frame_y_injective (fr : Frame W) (x : baseFieldClosure) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [root_gap_eq_scale_sq]; exact pow_ne_zero 2 (frame_scale_ne_zero fr)) (frame_scale_ne_zero fr))).1 h
  exact add_right_cancel h'

theorem frame_x_addX (fr : Frame W) (x1 scaled_C_zero_add_beta_le_C_zero_aux t : baseFieldClosure) :
    fr.X ((W.toAffine⁄baseFieldClosure).addX x1 scaled_C_zero_add_beta_le_C_zero_aux t) =
      (legendreCurveAt fr.lam).toAffine.addX (fr.X x1) (fr.X scaled_C_zero_add_beta_le_C_zero_aux) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := coefficients_eq_root_expressions fr
  have hs := frame_scale_ne_zero fr
  simp only [addX, Frame.X, root_gap_eq_scale_sq, lambda_eq_root_diff_div_scale_sq, baseChange_a1, baseChange_a2, legendre_a1, legendre_a2]
  rw [h2, root_one_eq_zero_add_scale_sq]
  field_simp
  ring

theorem frame_y_addY (fr : Frame W) (x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t : baseFieldClosure) :
    fr.Y ((W.toAffine⁄baseFieldClosure).addX x1 scaled_C_zero_add_beta_le_C_zero_aux t) ((W.toAffine⁄baseFieldClosure).addY x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone t) =
      (legendreCurveAt fr.lam).toAffine.addY (fr.X x1) (fr.X scaled_C_zero_add_beta_le_C_zero_aux) (fr.Y x1 theta_mem_projective_cone) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := coefficients_eq_root_expressions fr
  have hs := frame_scale_ne_zero fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, root_gap_eq_scale_sq, lambda_eq_root_diff_div_scale_sq, baseChange_a1, baseChange_a2, baseChange_a3, legendre_a1,
    legendre_a2, legendre_a3]
  rw [h2, root_one_eq_zero_add_scale_sq]
  field_simp
  ring

theorem frame_slope_formula (fr : Frame W) (x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2 : baseFieldClosure) (h1 : (W.toAffine⁄baseFieldClosure).Equation x1 theta_mem_projective_cone)
    (h2 : (W.toAffine⁄baseFieldClosure).Equation scaled_C_zero_add_beta_le_C_zero_aux y2) (hxy : ¬(x1 = scaled_C_zero_add_beta_le_C_zero_aux ∧ theta_mem_projective_cone = (W.toAffine⁄baseFieldClosure).negY scaled_C_zero_add_beta_le_C_zero_aux y2)) :
    (legendreCurveAt fr.lam).toAffine.slope (fr.X x1) (fr.X scaled_C_zero_add_beta_le_C_zero_aux) (fr.Y x1 theta_mem_projective_cone) (fr.Y scaled_C_zero_add_beta_le_C_zero_aux y2) =
      ((W.toAffine⁄baseFieldClosure).slope x1 scaled_C_zero_add_beta_le_C_zero_aux theta_mem_projective_cone y2 + φ W.a₁ / 2) / fr.s := by
  have hs := frame_scale_ne_zero fr
  by_cases hx : x1 = scaled_C_zero_add_beta_le_C_zero_aux
  · have hy : theta_mem_projective_cone ≠ (W.toAffine⁄baseFieldClosure).negY scaled_C_zero_add_beta_le_C_zero_aux y2 := fun h => hxy ⟨hx, h⟩
    have hYEq : theta_mem_projective_cone = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst hYEq
    have hY : fr.Y x1 theta_mem_projective_cone ≠ (legendreCurveAt fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 theta_mem_projective_cone) := by
      rw [← frame_y_negY]
      exact fun h => hy (frame_y_injective fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 theta_mem_projective_cone - (legendreCurveAt fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 theta_mem_projective_cone) =
        (theta_mem_projective_cone - (W.toAffine⁄baseFieldClosure).negY x1 theta_mem_projective_cone) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, root_gap_eq_scale_sq, baseChange_a1, baseChange_a3, legendre_a1, legendre_a3]
      field_simp
      ring
    have hYSubNegY : theta_mem_projective_cone - (W.toAffine⁄baseFieldClosure).negY x1 theta_mem_projective_cone = 2 * theta_mem_projective_cone + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, baseChange_a1, baseChange_a3]
      ring
    have hD : theta_mem_projective_cone - (W.toAffine⁄baseFieldClosure).negY x1 theta_mem_projective_cone ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize hDEq10 : theta_mem_projective_cone - (W.toAffine⁄baseFieldClosure).negY x1 theta_mem_projective_cone = D at hD hYSubNegY ⊢
    obtain ⟨c2, hC2Prop, -⟩ := coefficients_eq_root_expressions fr
    simp only [Frame.X, Frame.Y, root_gap_eq_scale_sq, lambda_eq_root_diff_div_scale_sq, baseChange_a1, baseChange_a2, baseChange_a4, legendre_a1, legendre_a2, legendre_a4]
    rw [c2, hC2Prop, root_one_eq_zero_add_scale_sq]
    field_simp
    subst hYSubNegY
    ring
  · have hX : fr.X x1 ≠ fr.X scaled_C_zero_add_beta_le_C_zero_aux := fun h => hx (frame_x_injective fr h)
    have hd : x1 - scaled_C_zero_add_beta_le_C_zero_aux ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have hXSub : fr.X x1 - fr.X scaled_C_zero_add_beta_le_C_zero_aux = (x1 - scaled_C_zero_add_beta_le_C_zero_aux) / fr.s ^ 2 := by
      simp only [Frame.X, root_gap_eq_scale_sq]
      field_simp
      ring
    have hYSub : fr.Y x1 theta_mem_projective_cone - fr.Y scaled_C_zero_add_beta_le_C_zero_aux y2 = ((theta_mem_projective_cone - y2) + φ W.a₁ * (x1 - scaled_C_zero_add_beta_le_C_zero_aux) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, root_gap_eq_scale_sq]
      field_simp
      ring
    rw [hXSub, hYSub]
    generalize x1 - scaled_C_zero_add_beta_le_C_zero_aux = u at hd ⊢
    generalize theta_mem_projective_cone - y2 = v
    field_simp

open Classical in
theorem pointToModel_eq_mapPoint (fr : Frame W) : fr.point2 = mapPoint2 fr.X fr.Y (frame_preserves_nonsingular fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (legendreCurveAt fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (frame_preserves_nonsingular fr x y h)]
    rfl

theorem pointToModel_add (fr : Frame W) (P Q : CoordinateFamily W) : fr.point2 (P + Q) = fr.point2 P + fr.point2 Q := by
  rw [pointToModel_eq_mapPoint]
  exact mapPoint_add fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (frame_preserves_nonsingular fr) (frame_y_negY fr) (frame_x_injective fr)
    (frame_y_injective fr) (frame_slope_formula fr) (frame_x_addX fr) (frame_y_addY fr) P Q

theorem pointToModel_bijective [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.point2 := by
  rw [pointToModel_eq_mapPoint]
  refine ⟨mapPoint_injective fr.X fr.Y (frame_preserves_nonsingular fr) (frame_x_injective fr) (frame_y_injective fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := frame_scale_ne_zero fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, root_gap_eq_scale_sq]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, root_gap_eq_scale_sq]
      field_simp
      ring
    have hns : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (frame_reflects_nonsingular fr _ _ hns), ?_⟩
    rw [mapPoint_some]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem legendre_c4 (l : baseFieldClosure) : (legendreCurveAt l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [legendreCurveAt, legendreA2Coeff, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem legendre_discriminant (l : baseFieldClosure) : (legendreCurveAt l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [legendreCurveAt, legendreA2Coeff, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem root_j_ratio_eq_legendre_ratio (a s l : baseFieldClosure) (hs : s ≠ 0) (hNe19 : l ≠ 0) (hNeZero33 : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : baseFieldClosure) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero hNe19 (pow_ne_zero 2 hs))) (mul_ne_zero hNeZero33 (pow_ne_zero 2 hs))))
  have h2 : (16 : baseFieldClosure) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hNe19)) (pow_ne_zero 2 hNeZero33)
  rw [div_eq_div_iff h1 h2]
  ring

theorem map_j_eq_frame_model_ratio [W.IsElliptic] (fr : Frame W) :
    φ W.j = (legendreCurveAt fr.lam).c₄ ^ 3 / (legendreCurveAt fr.lam).Δ := by
  obtain ⟨h2, h4, h6⟩ := coefficients_eq_root_expressions fr
  have hs := frame_scale_ne_zero fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have hC4Eq : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
      3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [h2, h4]
    ring
  have hD : φ W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [h2, h4, h6]
    ring
  have hE2Eq : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [lambda_eq_root_diff_div_scale_sq]
    field_simp
    ring
  have hNeZero33 : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (frame_lambda_ne_one2 fr)
  rw [hj, map_div₀, map_pow, hC4Eq, hD, root_one_eq_zero_add_scale_sq, hE2Eq, legendre_c4, legendre_discriminant]
  exact root_j_ratio_eq_legendre_ratio (fr.e 0) fr.s fr.lam hs (frame_lambda_ne_zero2 fr) hNeZero33

theorem frame_coordinates_galois_action (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : CoordinateFamily W) :
    pointX2 (fr.point2 (galoisPointMap W σ P)) = σ (pointX2 (fr.point2 P)) ∧
      F.hInvLogMulLe (fr.point2 (galoisPointMap W σ P)) = σ fr.s / fr.s * σ (F.hInvLogMulLe (fr.point2 P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : baseFieldClosure) = σ 0
      rw [map_zero]
    · show (0 : baseFieldClosure) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := frame_scale_ne_zero fr
    have hSigmaSNeZero : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [pointToModel_eq_mapPoint]
    show pointX2 (mapPoint2 fr.X fr.Y (frame_preserves_nonsingular fr) (Point.some _ _ _)) = σ (pointX2 (mapPoint2 fr.X fr.Y (frame_preserves_nonsingular fr) (Point.some x y h))) ∧ _
    rw [mapPoint_some, mapPoint_some]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.logDeriv2, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.logDeriv2, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end CyclicIsogenyBounds.C.CoordinateMaps2

namespace CyclicIsogenyBounds.C

open CyclicIsogenyBounds CyclicIsogenyBounds.F CyclicIsogenyBounds.C.CoordinateMaps2

theorem frame_lambda_nondegenerate : CyclicIsogenyBounds.C.frameLambdaNondegenerate := fun _ _ _ _ _ fr => ⟨frame_lambda_ne_zero2 fr, frame_lambda_ne_one2 fr⟩

theorem frame_model_additive_bijection : CyclicIsogenyBounds.C.frameModelAdditiveBijection := fun _ _ _ _ _ fr => ⟨frame_preserves_nonsingular fr, pointToModel_add fr, pointToModel_bijective fr⟩

theorem frame_galois_coordinate_action : CyclicIsogenyBounds.C.frameGaloisCoordinateAction := fun _ _ _ _ _ fr σ hσ P => frame_coordinates_galois_action fr σ hσ P

theorem frame_j_invariant_formula : CyclicIsogenyBounds.C.frameJInvariantFormula := fun _ _ _ _ _ fr => map_j_eq_frame_model_ratio fr

end CyclicIsogenyBounds.C
