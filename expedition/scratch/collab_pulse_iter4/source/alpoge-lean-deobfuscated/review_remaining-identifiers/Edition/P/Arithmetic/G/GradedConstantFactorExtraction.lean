/- Reading edition
Derives a constant factor from graded quadratic relations in a ground relation context,
records coercion facts for lifted constants, and bounds a norm through an approximate
quadratic equation.
-/

import P.Arithmetic.I.IndependentReductionCoefficients

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

namespace CharTwoValuedField
variable {κ : Type} [Field κ] {G : CharTwoValuedField κ}

theorem exists_const_factor_of_relations {t S S' J q e e' : κ} (ht : t ∉ G.C) (hIndexJ : J ∈ G.C) (hS : G.H t 1 S) (hS' : G.H t 1 S')
    (hq : G.H t 2 q) (he : G.H t 2 e) (hGrowthE : G.H t 2 e') (r1 : e' = S * q) (r2 : t * e = S' * q)
    (c1 : S ^ 2 + J * S = (1 + t) ^ 2) (c2 : S' ^ 2 + J * S' * t = (1 + t) ^ 2) :
    ∃ c ∈ G.C, q = c * t ∧ e = c * S' := by
  have t0 : t ≠ 0 := t_ne_zero ht
  have h1 : G.H t 1 q := cancel_mul_bound (top_one_add_t_pow 2) hq (j := 1) (y := e' * (S + J))
    ((hGrowthE.mul (hS.add (H.constant_mem hIndexJ))).mono (by norm_num)) (by linear_combination (S + J) * r1 + q * c1)
  obtain ⟨r, rfl⟩ : ∃ r, q = r * t := ⟨q / t, (div_mul_cancel₀ q t0).symm⟩
  have key : r * (1 + t) ^ 2 = e * (S' + J * t) := by
    refine mul_left_cancel₀ t0 ?_
    linear_combination (-(S' + J * t)) * r2 - r * t * c2
  have hr : G.H t 0 r := fun d => by
    rw [pow_zero]
    rcases lt_or_ge 1 (G.v d t) with b | b
    · have a := h1 d
      rw [max_eq_right b.le, pow_one] at a
      have hvtNe : G.v d t ≠ 0 := (zero_lt_one.trans b).ne'
      calc G.v d r = G.v d (r * t) * (G.v d t)⁻¹ := by rw [map_mul, mul_assoc, mul_inv_cancel₀ hvtNe, mul_one]
        _ ≤ G.v d t * (G.v d t)⁻¹ := mul_le_mul' a le_rfl
        _ = 1 := mul_inv_cancel₀ hvtNe
    · rcases lt_or_ge (G.v d (1 + t)) 1 with c | c
      · have hvtOne : G.v d t = 1 := by
          refine le_antisymm b ?_
          have := (G.v d).map_sub (1 + t) t
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 c)
        have a := h1 d
        rw [hvtOne, max_self, pow_one, map_mul, hvtOne, mul_one] at a
        exact a
      · have a := congrArg (G.v d) key
        rw [map_mul, map_mul, map_pow] at a
        have e1 : G.v d e ≤ 1 := by simpa [max_eq_left b] using he d
        have s1 : G.v d (S' + J * t) ≤ 1 := by
          refine (G.v d).map_add_le ?_ ?_
          · simpa [max_eq_left b] using hS' d
          · rw [map_mul]; exact mul_le_one' (G.const d J hIndexJ) b
        calc G.v d r = G.v d r * 1 := (mul_one _).symm
          _ ≤ G.v d r * G.v d (1 + t) ^ 2 := mul_le_mul' le_rfl (by rw [pow_two]; simpa using mul_le_mul' c c)
          _ = G.v d e * G.v d (S' + J * t) := a
          _ ≤ 1 := mul_le_one' e1 s1
  refine ⟨r, H.toC hr, rfl, mul_left_cancel₀ t0 ?_⟩
  linear_combination r2
end CharTwoValuedField

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t

theorem constLift_coe {c : K} {h : ‖c‖ ≤ 1} : ((constOfNormLeOne c h : A) : F) = algebraMap K F c := rfl
theorem coe_T2 : ((T : A) : F) = t := rfl

theorem norm_le_of_quadratic_approx {f c w : A} {r : ℝ} (hc : unitBallNu c ≤ r) (hw : unitBallNu w ≤ r ^ 2) (h : unitBallNu (f ^ 2 + c * f - w) < r ^ 2)
    (hr : 0 ≤ r) : unitBallNu f ≤ r := by
  by_contra b
  push_neg at b
  have hSqEq : unitBallNu (f ^ 2) = unitBallNu f ^ 2 := size_pow f 2
  have hrSqLt : r ^ 2 < unitBallNu (f ^ 2) := by rw [hSqEq]; nlinarith
  have e2 : unitBallNu (f ^ 2 + c * f - w) = unitBallNu (f ^ 2) := val_eq_of_sub_lt (by
    have hSimplify : f ^ 2 + c * f - w - f ^ 2 = c * f - w := by ring
    rw [hSimplify]
    refine size_sub_lt (lt_of_le_of_lt (size_mul3 c f) ?_) (lt_of_le_of_lt hw hrSqLt)
    rw [hSqEq]; nlinarith [val_nonneg2 f, val_nonneg2 c])
  linarith

end ArithmeticCore.GaussNorm
