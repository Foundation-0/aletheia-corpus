import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.Assembly.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.PointMapAdditive

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.C.LegendreFrameCoordinates

open IsogenyEstimate IsogenyEstimate.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem frame_e_one_sub_e_zero_ne_zero (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_e_two_sub_e_zero_ne_zero (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_e_two_sub_e_one_ne_zero (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem fr_s (fr : Frame W) : fr.s ≠ 0 := fun h0 => frame_e_one_sub_e_zero_ne_zero fr (by rw [← fr.sq, h0]; ring)

theorem frame_om_eq_s_sq (fr : Frame W) : fr.om = fr.s ^ 2 := by rw [Frame.om, fr.sq]

theorem fr_e1 (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem fr_lam (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem frame_lam_ne_zero (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (frame_e_two_sub_e_zero_ne_zero fr) (frame_e_one_sub_e_zero_ne_zero fr)

theorem frame_lam_ne_one (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (frame_e_one_sub_e_zero_ne_zero fr)] at h
  exact frame_e_two_sub_e_one_ne_zero fr (by linear_combination h)

theorem fr_root (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem fr_coef (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have r0 := fr_root fr 0
  have r1 := fr_root fr 1
  have r2 := fr_root fr 2
  have h10 := frame_e_one_sub_e_zero_ne_zero fr
  have h20 := frame_e_two_sub_e_zero_ne_zero fr
  have h21 := frame_e_two_sub_e_one_ne_zero fr
  have q01 : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h10 (by linear_combination r1 - r0)
  have q02 : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h20 (by linear_combination r2 - r0)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination q02 - q01)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have hb4 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have hb6 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, hb4, hb6] at r0
  rw [hb2, hb4] at q01
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have v4 : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at q01; linear_combination q01 / 4
  refine ⟨v2, v4, ?_⟩
  rw [v2, v4] at r0
  linear_combination r0 / 4

local notation "Kb" => AlgebraicClosure K

theorem bc1 : (W.toAffine⁄Kb).a₁ = φ W.a₁ := rfl
theorem bc2 : (W.toAffine⁄Kb).a₂ = φ W.a₂ := rfl
theorem bc3 : (W.toAffine⁄Kb).a₃ = φ W.a₃ := rfl
theorem bc4 : (W.toAffine⁄Kb).a₄ = φ W.a₄ := rfl
theorem bc6 : (W.toAffine⁄Kb).a₆ = φ W.a₆ := rfl

theorem leg_a1 (l : Kb) : (Leg l).toAffine.a₁ = 0 := rfl
theorem leg_a2 (l : Kb) : (Leg l).toAffine.a₂ = -(1 + l) := rfl
theorem leg_a3 (l : Kb) : (Leg l).toAffine.a₃ = 0 := rfl
theorem leg_a4 (l : Kb) : (Leg l).toAffine.a₄ = l := rfl
theorem leg_a6 (l : Kb) : (Leg l).toAffine.a₆ = 0 := rfl

theorem leg_Delta (l : Kb) : (Leg l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [Leg, a2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem fr_legDelta (fr : Frame W) : (Leg fr.lam).toAffine.Δ ≠ 0 := by
  rw [leg_Delta]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (frame_lam_ne_zero fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (frame_lam_ne_one fr)))

theorem fr_eqn_iff (fr : Frame W) (x y : Kb) :
    (W.toAffine⁄Kb).Equation x y ↔ (Leg fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, h6⟩ := fr_coef fr
  have hs := fr_s fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, frame_om_eq_s_sq, fr_lam]
    rw [h2, h4, h6, fr_e1]
    field_simp
    ring
  rw [equation_iff, equation_iff, bc1, bc2, bc3, bc4, bc6, leg_a1, leg_a2, leg_a3, leg_a4, leg_a6]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem fr_WDelta [W.IsElliptic] : (W.toAffine⁄Kb).Δ ≠ 0 := by
  rw [show (W.toAffine⁄Kb).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem frame_nonsingular_legendre (fr : Frame W) (x y : Kb) (h : (W.toAffine⁄Kb).Nonsingular x y) :
    (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (fr_legDelta fr)).1 ((fr_eqn_iff fr x y).1 h.1)

theorem nonsingular_of_frame_nonsingular_legendre [W.IsElliptic] (fr : Frame W) (x y : Kb)
    (h : (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄Kb).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero fr_WDelta).1 ((fr_eqn_iff fr x y).2 h.1)

theorem fr_neg (fr : Frame W) (x y : Kb) :
    fr.Y x ((W.toAffine⁄Kb).negY x y) = (Leg fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := fr_s fr
  simp only [negY, Frame.Y, frame_om_eq_s_sq, bc1, bc3, leg_a1, leg_a3]
  field_simp
  ring

theorem frame_X_injective (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, frame_om_eq_s_sq] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (fr_s fr))).1 h)

theorem frame_Y_injective (fr : Frame W) (x : Kb) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [frame_om_eq_s_sq]; exact pow_ne_zero 2 (fr_s fr)) (fr_s fr))).1 h
  exact add_right_cancel h'

theorem fr_addX (fr : Frame W) (x1 x2 t : Kb) :
    fr.X ((W.toAffine⁄Kb).addX x1 x2 t) =
      (Leg fr.lam).toAffine.addX (fr.X x1) (fr.X x2) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := fr_coef fr
  have hs := fr_s fr
  simp only [addX, Frame.X, frame_om_eq_s_sq, fr_lam, bc1, bc2, leg_a1, leg_a2]
  rw [h2, fr_e1]
  field_simp
  ring

theorem fr_addY (fr : Frame W) (x1 x2 y1 t : Kb) :
    fr.Y ((W.toAffine⁄Kb).addX x1 x2 t) ((W.toAffine⁄Kb).addY x1 x2 y1 t) =
      (Leg fr.lam).toAffine.addY (fr.X x1) (fr.X x2) (fr.Y x1 y1) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := fr_coef fr
  have hs := fr_s fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, frame_om_eq_s_sq, fr_lam, bc1, bc2, bc3, leg_a1,
    leg_a2, leg_a3]
  rw [h2, fr_e1]
  field_simp
  ring

theorem fr_slope (fr : Frame W) (x1 x2 y1 y2 : Kb) (h1 : (W.toAffine⁄Kb).Equation x1 y1)
    (h2 : (W.toAffine⁄Kb).Equation x2 y2) (hxy : ¬(x1 = x2 ∧ y1 = (W.toAffine⁄Kb).negY x2 y2)) :
    (Leg fr.lam).toAffine.slope (fr.X x1) (fr.X x2) (fr.Y x1 y1) (fr.Y x2 y2) =
      ((W.toAffine⁄Kb).slope x1 x2 y1 y2 + φ W.a₁ / 2) / fr.s := by
  have hs := fr_s fr
  by_cases hx : x1 = x2
  · have hy : y1 ≠ (W.toAffine⁄Kb).negY x2 y2 := fun h => hxy ⟨hx, h⟩
    have hyy : y1 = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst hyy
    have hY : fr.Y x1 y1 ≠ (Leg fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 y1) := by
      rw [← fr_neg]
      exact fun h => hy (frame_Y_injective fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 y1 - (Leg fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 y1) =
        (y1 - (W.toAffine⁄Kb).negY x1 y1) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, frame_om_eq_s_sq, bc1, bc3, leg_a1, leg_a3]
      field_simp
      ring
    have hDv : y1 - (W.toAffine⁄Kb).negY x1 y1 = 2 * y1 + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, bc1, bc3]
      ring
    have hD : y1 - (W.toAffine⁄Kb).negY x1 y1 ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize hDg : y1 - (W.toAffine⁄Kb).negY x1 y1 = D at hD hDv ⊢
    obtain ⟨c2, c4, -⟩ := fr_coef fr
    simp only [Frame.X, Frame.Y, frame_om_eq_s_sq, fr_lam, bc1, bc2, bc4, leg_a1, leg_a2, leg_a4]
    rw [c2, c4, fr_e1]
    field_simp
    subst hDv
    ring
  · have hX : fr.X x1 ≠ fr.X x2 := fun h => hx (frame_X_injective fr h)
    have hd : x1 - x2 ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have hXd : fr.X x1 - fr.X x2 = (x1 - x2) / fr.s ^ 2 := by
      simp only [Frame.X, frame_om_eq_s_sq]
      field_simp
      ring
    have hYd : fr.Y x1 y1 - fr.Y x2 y2 = ((y1 - y2) + φ W.a₁ * (x1 - x2) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, frame_om_eq_s_sq]
      field_simp
      ring
    rw [hXd, hYd]
    generalize x1 - x2 = u at hd ⊢
    generalize y1 - y2 = v
    field_simp

open Classical in
theorem fr_pt_eq (fr : Frame W) : fr.pt = mapPt fr.X fr.Y (frame_nonsingular_legendre fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (Leg fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (Leg fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (frame_nonsingular_legendre fr x y h)]
    rfl

theorem fr_pt_add (fr : Frame W) (P Q : Pt W) : fr.pt (P + Q) = fr.pt P + fr.pt Q := by
  rw [fr_pt_eq]
  exact mapPt_add fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (frame_nonsingular_legendre fr) (fr_neg fr) (frame_X_injective fr)
    (frame_Y_injective fr) (fr_slope fr) (fr_addX fr) (fr_addY fr) P Q

theorem fr_pt_bij [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.pt := by
  rw [fr_pt_eq]
  refine ⟨mapPt_injective fr.X fr.Y (frame_nonsingular_legendre fr) (frame_X_injective fr) (frame_Y_injective fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := fr_s fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, frame_om_eq_s_sq]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, frame_om_eq_s_sq]
      field_simp
      ring
    have hns : (Leg fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (nonsingular_of_frame_nonsingular_legendre fr _ _ hns), ?_⟩
    rw [mapPt_some]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem leg_c4 (l : Kb) : (Leg l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [Leg, a2, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem leg_Delta' (l : Kb) : (Leg l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [Leg, a2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem j_alg (a s l : Kb) (hs : s ≠ 0) (hl0 : l ≠ 0) (hl1 : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : Kb) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero hl0 (pow_ne_zero 2 hs))) (mul_ne_zero hl1 (pow_ne_zero 2 hs))))
  have h2 : (16 : Kb) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hl0)) (pow_ne_zero 2 hl1)
  rw [div_eq_div_iff h1 h2]
  ring

theorem fr_j [W.IsElliptic] (fr : Frame W) :
    φ W.j = (Leg fr.lam).c₄ ^ 3 / (Leg fr.lam).Δ := by
  obtain ⟨h2, h4, h6⟩ := fr_coef fr
  have hs := fr_s fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have hc4 : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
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
  have he2 : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [fr_lam]
    field_simp
    ring
  have hl1 : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (frame_lam_ne_one fr)
  rw [hj, map_div₀, map_pow, hc4, hD, fr_e1, he2, leg_c4, leg_Delta']
  exact j_alg (fr.e 0) fr.s fr.lam hs (frame_lam_ne_zero fr) hl1

theorem fr_gal (fr : Frame W) (σ : Kb ≃ₐ[K] Kb) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : Pt W) :
    xc (fr.pt (gal W σ P)) = σ (xc (fr.pt P)) ∧
      F.yc (fr.pt (gal W σ P)) = σ fr.s / fr.s * σ (F.yc (fr.pt P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : Kb) = σ 0
      rw [map_zero]
    · show (0 : Kb) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := fr_s fr
    have hσs : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [fr_pt_eq]
    show xc (mapPt fr.X fr.Y (frame_nonsingular_legendre fr) (Point.some _ _ _)) = σ (xc (mapPt fr.X fr.Y (frame_nonsingular_legendre fr) (Point.some x y h))) ∧ _
    rw [mapPt_some, mapPt_some]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.om, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.om, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end IsogenyEstimate.C.LegendreFrameCoordinates

namespace IsogenyEstimate.C

open IsogenyEstimate IsogenyEstimate.F IsogenyEstimate.C.LegendreFrameCoordinates

theorem frameParameterNeZeroOne_holds : IsogenyEstimate.C.FrameParameterNeZeroOne := fun _ _ _ _ _ fr => ⟨frame_lam_ne_zero fr, frame_lam_ne_one fr⟩

theorem frameMapsToLegendre_holds : IsogenyEstimate.C.FrameMapsToLegendre := fun _ _ _ _ _ fr => ⟨frame_nonsingular_legendre fr, fr_pt_add fr, fr_pt_bij fr⟩

theorem frameCoordinatesGaloisAction_holds : IsogenyEstimate.C.FrameCoordinatesGaloisAction := fun _ _ _ _ _ fr σ hσ P => fr_gal fr σ hσ P

theorem frame_jInvariant_eq_legendre : IsogenyEstimate.C.C1j := fun _ _ _ _ _ fr => fr_j fr

end IsogenyEstimate.C
