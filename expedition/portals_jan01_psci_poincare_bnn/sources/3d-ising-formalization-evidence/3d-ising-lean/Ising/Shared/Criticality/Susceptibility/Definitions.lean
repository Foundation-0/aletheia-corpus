import Ising.Shared.Foundations.CriticalPoint

/-!
# Definitions for the susceptibility statements

Verbatim copies of the definitions of `Challenge_full.lean` used by statement C31: the
susceptibility, its expression in the variable `v = tanh β`, and D-finiteness of the
susceptibility over `ℂ(v)`.
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

/-- The susceptibility `χ(β) = Σ_x ⟨σ₀ σ_x⟩_β`. -/
def susceptibility (β : ℝ) : ℝ := ∑' x : Site, twoPoint β x

/-- The susceptibility as a function of `v = tanh β`. -/
def susceptibilityOfTanh (v : ℝ) : ℝ := susceptibility (Real.artanh v)

/-- `χ` is D-finite over `ℂ(v)`, `v = tanh β`: on `(0, v_c)` it satisfies a nonzero linear
differential equation with polynomial coefficients. -/
def SusceptibilityDFinite : Prop :=
  ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧ ∀ v ∈ Set.Ioo 0 (Real.tanh criticalCoupling),
    (a.sum fun i c ↦
      c.eval (v : ℂ) * ((iteratedDeriv i susceptibilityOfTanh v : ℝ) : ℂ)) = 0

end

end Ising3D
