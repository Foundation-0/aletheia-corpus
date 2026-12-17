/- Reading edition
Derives decay along a real line for bounded functions satisfying the holomorphy condition
and vanishing at integer points, by restricting to a complex line and applying a
one-variable interpolation bound.
-/

import Mathlib
import P.AdditionalResults.T.ThetaTranscendenceProofStatements
set_option autoImplicit false

namespace ThetaMatrixArithmetic

private lemma norm_expTwoPiI2 (x : ℝ) : ‖hIdem4 x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hIdem4, h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_shift_le {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖twistedTranslate E y f p‖ ≤ β := by
  rw [twistedTranslate, norm_mul, norm_expTwoPiI2, one_mul]
  exact hb _

private lemma apply_ofReal_eq_smul {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : degreeBlock J (t : ℂ) w = t • w := by
  simp [degreeBlock]

theorem line_bound_of_complex_bound : SecondAuxIndex → hHost := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => twistedTranslate E (q + (⌊t⌋ : ℝ) • w) f (degreeBlock J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hFDiff : Differentiable ℂ F := hF ▸ hf.partitionEntropy (q + (⌊t⌋ : ℝ) • w) w
  have hNormFBound : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * normSq2 E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (norm_shift_le E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : degreeBlock J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← apply_ofReal_eq_smul J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, twistedTranslate, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (normSq2 E J w) hs hFDiff hNormFBound hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have hNormF : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * normSq2 E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [apply_ofReal_eq_smul, twistedTranslate, hp, norm_mul, norm_expTwoPiI2, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hNormF] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end ThetaMatrixArithmetic
