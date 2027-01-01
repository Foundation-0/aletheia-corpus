import Ising.Shared.HighField.Operator.TorusLog

/-!
# AOO construction, stage S6 (finite torus): invariant ball and contraction of `R_L`

On the parameter ball of the layer torus (`Uh` admissible: translation invariant with
`Uh ∅ = 0`; `|z| ≤ 1/32`, `w ∈ [0, 1]`) the finite map `R_L` and the finite scalar `c_L` are
read off from the radial primitive `aooTorusG` in the incoming algebra:
`R_L(Uh)_B` is the coefficient of `aooTorusG` at `B ≠ ∅` (`aooRL_apply_eq_aooTorusG`) and
`c_L(Uh)` is `N⁻¹` times its constant coefficient (`aooCL_eq_aooTorusG`). With
`‖Uh‖_L = N⁻¹ Σ_B |B| |Uh_B| ≤ N⁻¹ ‖g‖ / 2` for the coefficients of an incoming series `g`, the
bounds of the one-form give, exactly as for the infinite-volume operator:

* `aooNormL_aooRL_le`: `‖R_L(Uh)‖_L ≤ 7/50 + (21/86) ‖Uh‖_L`, in particular the closed ball
  of radius `1/4` is invariant;
* `aooNormL_aooRL_sub_le`: `‖R_L(Uh) - R_L(Vh)‖_L ≤ (1/2) ‖Uh - Vh‖_L` on that ball (constant
  `ρ/2 + C_Γ/8`);
* `norm_aooCL_sub_le`: `|c_L(Uh) - c_L(Vh)| ≤ ‖Uh - Vh‖_L` on that ball (constant
  `ρ + C_Γ/4`).
-/

open Finset MeasureTheory

namespace Ising3D

variable {L : ℕ} [NeZero L] {w : ℝ} {z : ℂ}

/-- **Coefficients of `R_L`**: on the parameter ball, for every valid pivot selector, the
coefficient of `R_L(Uh)` at a nonempty set `B` is the coefficient of the radial primitive
`aooTorusG` at `B`. -/
theorem aooRL_apply_eq_aooTorusG (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    {p : AooTorusNE L → AooTL L} (hp : ∀ A, p A ∈ A.1) {B : Finset (AooTL L)}
    (hB : B.Nonempty) : aooRL L w z Uh B = (aooTorusG L w z p Uh).1 B :=
  aooRL_eq_of_aooPotOf L (G := (aooTorusG L w z p Uh).1)
    (fun n ↦ aooWl1Eval_aooTorusG hw0 hw1 hz hU hUn hp n) hB

/-- **The finite scalar**: on the parameter ball, `c_L(Uh)` is `N⁻¹` times the constant
coefficient of the radial primitive `aooTorusG`, `N = L²`. -/
theorem aooCL_eq_aooTorusG (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    {p : AooTorusNE L → AooTL L} (hp : ∀ A, p A ∈ A.1) :
    aooCL L w z Uh = (aooTorusG L w z p Uh).1 ∅ / (L ^ 2 : ℂ) := by
  have h : aooWl1Eval (∅ : Finset (AooTL L)) (aooTorusG L w z p Uh) =
      (aooTorusG L w z p Uh).1 ∅ := aooWl1Eval_bot (aooTorusG L w z p Uh)
  rw [aooCL, ← aooWl1Eval_aooTorusG hw0 hw1 hz hU hUn hp ∅, h]

/-- The square of the side of the torus is positive, `N = L² > 0`. -/
theorem aooTorusOp_sq_pos (L : ℕ) [NeZero L] : (0 : ℝ) < (L : ℝ) ^ 2 :=
  pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 2

/-- **Norm of a coefficient family read off from an incoming series**: if `Vh B = g_B` at every
nonempty `B`, then `‖Vh‖_L = N⁻¹ Σ_B |B| |g_B| ≤ ‖g‖ / (2N)`, `N = L²`. -/
theorem aooTorus_aooNormL_le_of_coeff_eq {Vh : Finset (AooTL L) → ℂ}
    (g : AooWl1 (Finset (AooTL L))) (h : ∀ B : Finset (AooTL L), B.Nonempty → Vh B = g.1 B) :
    aooNormL L Vh ≤ ‖g‖ / (2 * (L : ℝ) ^ 2) := by
  rw [aooNormL_congr L h]
  calc aooNormL L g.1 = (∑ A : Finset (AooTL L), (A.card : ℝ) * ‖g.1 A‖) / (L : ℝ) ^ 2 := rfl
    _ ≤ ‖g‖ / 2 / (L : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (aooWl1_sum_card_mul_norm_le g) (aooTorusOp_sq_pos L).le
    _ = ‖g‖ / (2 * (L : ℝ) ^ 2) := by rw [div_div]

/-- The radial segment stays in the ball: `‖t Uh‖_L = t ‖Uh‖_L ≤ r` for `t ∈ (0, 1]` when
`‖Uh‖_L ≤ r`. -/
theorem aooTorus_aooNormL_real_smul_le {Uh : Finset (AooTL L) → ℂ} {t r : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hUn : aooNormL L Uh ≤ r) :
    aooNormL L ((t : ℂ) • Uh) ≤ r := by
  rw [aooNormL_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  exact (mul_le_of_le_one_left (aooNormL_nonneg L Uh) ht.2).trans hUn

/-- **Bound of the radial primitive**: `‖G(Uh)‖ ≤ N (7/25) + ρ N ‖Uh‖_L`, `ρ = 21/43`,
`N = L²`, on the parameter ball `‖Uh‖_L ≤ 1/3`. -/
theorem aooTorusG_norm_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3)
    (p : AooTorusNE L → AooTL L) :
    ‖aooTorusG L w z p Uh‖ ≤
      (L : ℝ) ^ 2 * (7 / 25) + 21 / 43 * ((L : ℝ) ^ 2 * aooNormL L Uh) := by
  have hcard : (Fintype.card (AooTL L) : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have h1 : ‖∑ i : AooTL L, aooTorusLogAlpha L w z i‖ ≤ (L : ℝ) ^ 2 * (7 / 25) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ norm_aooTorusLogAlpha_le hw0 hw1 hz i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 21 / 43 * ((L : ℝ) ^ 2 * aooNormL L Uh))
    (f := fun t : ℝ ↦ aooTorusForm L w z p ((t : ℂ) • Uh) Uh) (fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact norm_aooTorusForm_le hw0 hw1 hz (aooTorusInv_smul L (t : ℂ) hU)
        (aooTorus_aooNormL_real_smul_le ht hUn) p Uh)
  rw [sub_zero, abs_one, mul_one] at h2
  unfold aooTorusG
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Lipschitz bound of the radial primitive**: for admissible `Uh`, `Vh` in the closed ball
of radius `1/4`, `‖G(Uh) - G(Vh)‖ ≤ (ρ + C_Γ/4) N ‖Uh - Vh‖_L`, where
`ρ + C_Γ/4 = 21/43 + 168/473 = 399/473` and `N = L²`. -/
theorem aooTorusG_norm_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh Vh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 4)
    (hV : AooTorusInv L Vh) (hVn : aooNormL L Vh ≤ 1 / 4) (p : AooTorusNE L → AooTL L) :
    ‖aooTorusG L w z p Uh - aooTorusG L w z p Vh‖ ≤
      399 / 473 * ((L : ℝ) ^ 2 * aooNormL L (Uh - Vh)) := by
  have hU3 : aooNormL L Uh ≤ 1 / 3 := hUn.trans (by norm_num)
  have hV3 : aooNormL L Vh ≤ 1 / 3 := hVn.trans (by norm_num)
  have hL := aooTorusOp_sq_pos L
  have hD := aooNormL_nonneg L (Uh - Vh)
  have hV0 := aooNormL_nonneg L Vh
  unfold aooTorusG
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (aooTorusForm_intervalIntegrable hw0 hw1 hz hU hU3 p Uh)
    (aooTorusForm_intervalIntegrable hw0 hw1 hz hV hV3 p Vh)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 399 / 473 * ((L : ℝ) ^ 2 * aooNormL L (Uh - Vh)))
    (f := fun t : ℝ ↦ aooTorusForm L w z p ((t : ℂ) • Uh) Uh -
      aooTorusForm L w z p ((t : ℂ) • Vh) Vh) (fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htU := aooTorusInv_smul L (t : ℂ) hU
      have htV := aooTorusInv_smul L (t : ℂ) hV
      have htUn := aooTorus_aooNormL_real_smul_le ht hU3
      have htVn := aooTorus_aooNormL_real_smul_le ht hV3
      have e1 : aooTorusForm L w z p ((t : ℂ) • Uh) Uh - aooTorusForm L w z p ((t : ℂ) • Vh) Vh =
          aooTorusForm L w z p ((t : ℂ) • Uh) (Uh - Vh) +
            (aooTorusForm L w z p ((t : ℂ) • Uh) Vh -
              aooTorusForm L w z p ((t : ℂ) • Vh) Vh) := by
        rw [← aooTorusForm_sub_right]
        abel
      have b1 := norm_aooTorusForm_le hw0 hw1 hz htU htUn p (Uh - Vh)
      have b2 := norm_aooTorusForm_sub_left_le hw0 hw1 hz htU htUn htV htVn p Vh
      have e2 : (t : ℂ) • Uh - (t : ℂ) • Vh = (t : ℂ) • (Uh - Vh) := (smul_sub _ _ _).symm
      rw [e2, aooNormL_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at b2
      have h4 : t * aooNormL L Vh ≤ 1 / 4 :=
        (mul_le_of_le_one_left hV0 ht.2).trans hVn
      have b3 : 672 / 473 * (t * aooNormL L (Uh - Vh)) * ((L : ℝ) ^ 2 * aooNormL L Vh) ≤
          168 / 473 * ((L : ℝ) ^ 2 * aooNormL L (Uh - Vh)) :=
        calc 672 / 473 * (t * aooNormL L (Uh - Vh)) * ((L : ℝ) ^ 2 * aooNormL L Vh)
            = 672 / 473 * ((L : ℝ) ^ 2 * aooNormL L (Uh - Vh)) * (t * aooNormL L Vh) := by
              ring
          _ ≤ 672 / 473 * ((L : ℝ) ^ 2 * aooNormL L (Uh - Vh)) * (1 / 4) :=
              mul_le_mul_of_nonneg_left h4
                (mul_nonneg (by norm_num) (mul_nonneg hL.le hD))
          _ = 168 / 473 * ((L : ℝ) ^ 2 * aooNormL L (Uh - Vh)) := by ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith)
  rw [sub_zero, abs_one, mul_one] at h
  exact h

/-- **Bound of `R_L`**: `‖R_L(Uh)‖_L ≤ 7/50 + (21/86) ‖Uh‖_L` on the parameter ball
`‖Uh‖_L ≤ 1/3`. -/
theorem aooNormL_aooRL_le_add (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 3) :
    aooNormL L (aooRL L w z Uh) ≤ 7 / 50 + 21 / 86 * aooNormL L Uh := by
  have h1 := aooTorus_aooNormL_le_of_coeff_eq (aooTorusG L w z (aooTorusPivot L) Uh)
    (fun B hB ↦ aooRL_apply_eq_aooTorusG hw0 hw1 hz hU hUn (aooTorusPivot_mem L) hB)
  have h2 := aooTorusG_norm_le hw0 hw1 hz hU hUn (aooTorusPivot L)
  have hL := aooTorusOp_sq_pos L
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Invariant ball of `R_L`**: `‖R_L(Uh)‖_L ≤ 1/4` for admissible `Uh` with
`‖Uh‖_L ≤ 1/4`. -/
theorem aooNormL_aooRL_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 4) :
    aooNormL L (aooRL L w z Uh) ≤ 1 / 4 := by
  have h := aooNormL_aooRL_le_add hw0 hw1 hz hU (hUn.trans (by norm_num))
  linarith

/-- **Contraction of `R_L`**: `‖R_L(Uh) - R_L(Vh)‖_L ≤ (1/2) ‖Uh - Vh‖_L` for admissible
`Uh`, `Vh` in the closed ball of radius `1/4`. -/
theorem aooNormL_aooRL_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh Vh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 4)
    (hV : AooTorusInv L Vh) (hVn : aooNormL L Vh ≤ 1 / 4) :
    aooNormL L (aooRL L w z Uh - aooRL L w z Vh) ≤ 1 / 2 * aooNormL L (Uh - Vh) := by
  have hU3 : aooNormL L Uh ≤ 1 / 3 := hUn.trans (by norm_num)
  have hV3 : aooNormL L Vh ≤ 1 / 3 := hVn.trans (by norm_num)
  have hcoef : ∀ B : Finset (AooTL L), B.Nonempty →
      (aooRL L w z Uh - aooRL L w z Vh) B =
        (aooTorusG L w z (aooTorusPivot L) Uh - aooTorusG L w z (aooTorusPivot L) Vh).1 B := by
    intro B hB
    rw [Pi.sub_apply, aooWl1_sub_apply,
      aooRL_apply_eq_aooTorusG hw0 hw1 hz hU hU3 (aooTorusPivot_mem L) hB,
      aooRL_apply_eq_aooTorusG hw0 hw1 hz hV hV3 (aooTorusPivot_mem L) hB]
  have h1 := aooTorus_aooNormL_le_of_coeff_eq _ hcoef
  have h2 := aooTorusG_norm_sub_le hw0 hw1 hz hU hUn hV hVn (aooTorusPivot L)
  have hL := aooTorusOp_sq_pos L
  have hLD := mul_nonneg hL.le (aooNormL_nonneg L (Uh - Vh))
  refine h1.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Lipschitz bound of the finite scalar**: `|c_L(Uh) - c_L(Vh)| ≤ ‖Uh - Vh‖_L` for
admissible `Uh`, `Vh` in the closed ball of radius `1/4`. -/
theorem norm_aooCL_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {Uh Vh : Finset (AooTL L) → ℂ} (hU : AooTorusInv L Uh) (hUn : aooNormL L Uh ≤ 1 / 4)
    (hV : AooTorusInv L Vh) (hVn : aooNormL L Vh ≤ 1 / 4) :
    ‖aooCL L w z Uh - aooCL L w z Vh‖ ≤ aooNormL L (Uh - Vh) := by
  have hU3 : aooNormL L Uh ≤ 1 / 3 := hUn.trans (by norm_num)
  have hV3 : aooNormL L Vh ≤ 1 / 3 := hVn.trans (by norm_num)
  have hL := aooTorusOp_sq_pos L
  have hLD := mul_nonneg hL.le (aooNormL_nonneg L (Uh - Vh))
  have h1 := aooWl1_norm_apply_le
    (aooTorusG L w z (aooTorusPivot L) Uh - aooTorusG L w z (aooTorusPivot L) Vh) ∅
  have h2 := aooTorusG_norm_sub_le hw0 hw1 hz hU hUn hV hVn (aooTorusPivot L)
  rw [aooCL_eq_aooTorusG hw0 hw1 hz hU hU3 (aooTorusPivot_mem L),
    aooCL_eq_aooTorusG hw0 hw1 hz hV hV3 (aooTorusPivot_mem L), ← sub_div,
    ← aooWl1_sub_apply, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ hL]
  linarith

end Ising3D
