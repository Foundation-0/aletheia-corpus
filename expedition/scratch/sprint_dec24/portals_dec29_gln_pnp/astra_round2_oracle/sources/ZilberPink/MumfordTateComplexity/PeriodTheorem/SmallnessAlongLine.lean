import Mathlib
import ZilberPink.MumfordTateComplexity.PeriodStatements
set_option autoImplicit false

namespace MumfordTateComplexity

private lemma norm_expTwoPiI₆ (x : ℝ) : ‖ee x‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [ee, h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_tr_le {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (y : ι → ℝ)
    {f : (ι → ℝ) → ℂ} {β : ℝ} (hb : ∀ x, ‖f x‖ ≤ β) (p : ι → ℝ) : ‖Tr E y f p‖ ≤ β := by
  rw [Tr, norm_mul, norm_expTwoPiI₆, one_mul]
  exact hb _

private lemma cs_ofReal {ι : Type} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ) (t : ℝ)
    (w : ι → ℝ) : cs J (t : ℂ) w = t • w := by
  simp [cs]

theorem small_along_line_of_integer_zeros : A2 → A3 := by
  intro hA2 ι _ _ E J f β q w hf hb hs hz t
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => Tr E (q + (⌊t⌋ : ℝ) • w) f (cs J z w) *
      Complex.exp ((Real.pi * ‖z‖ ^ 2 * nsq E J w / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hFd : Differentiable ℂ F := hF ▸ hf.ent (q + (⌊t⌋ : ℝ) • w) w
  have hFb : ∀ z, ‖F z‖ ≤ β * Real.exp (Real.pi * ‖z‖ ^ 2 * nsq E J w / 2) := by
    intro z
    rw [hF, norm_mul, Complex.norm_exp_ofReal]
    exact mul_le_mul_of_nonneg_right (norm_tr_le E _ hb _) (Real.exp_pos _).le
  have hF0 : ∀ j : ℤ, F j = 0 := by
    intro j
    have hc : cs J ((j : ℤ) : ℂ) w = (j : ℝ) • w := by
      rw [← cs_ofReal J (j : ℝ) w]; norm_cast
    have hp : (j : ℝ) • w + (q + (⌊t⌋ : ℝ) • w) = q + (((j + ⌊t⌋ : ℤ) : ℝ)) • w := by
      push_cast; rw [add_smul]; abel
    rw [hF]
    simp only [hc, Tr, hp, hz, mul_zero, zero_mul]
  have key := hA2 F β (nsq E J w) hs hFd hFb hF0 (Int.fract t) (Int.fract_nonneg t)
    (Int.fract_lt_one t).le
  have hFt : ‖F ((Int.fract t : ℝ) : ℂ)‖ =
      ‖f (q + t • w)‖ * Real.exp (Real.pi * Int.fract t ^ 2 * nsq E J w / 2) := by
    have hp : Int.fract t • w + (q + (⌊t⌋ : ℝ) • w) = q + t • w := by
      rw [add_left_comm, ← add_smul, Int.fract_add_floor]
    rw [hF]
    simp only [cs_ofReal, Tr, hp, norm_mul, norm_expTwoPiI₆, one_mul, Complex.norm_exp_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hFt] at key
  exact le_of_mul_le_mul_right key (Real.exp_pos _)

end MumfordTateComplexity
