/- Reading edition
Defines scaled theta translates, lattice-preserving complex endomorphisms in period
coordinates, and holomorphic functions satisfying twisted periodicity and prescribed
subring conditions at torsion points.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def scaledThetaTranslate (κ : ℂ) (k : ℕ) (z : V (Fin h)) (l : (Fin h → ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * translateWitt 1 (scaledShiftPoint k l) (thetaChar W) z

structure IsIntegralPeriodEndomorphism (v : V (Fin h) →ₗ[ℝ] V (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, remaining_condition W (v a) = M *ᵥ remaining_condition W a
  integral : ∀ l, ∃ m, v (localShiftPoint l) = localShiftPoint m

structure IsArithmeticThetaFunction (R : Subring ℂ) (r t : ℕ) (B : V (Fin h) → V (Fin h) → ℝ) (F : V (Fin h) → ℂ) : Prop where
  holomorphic : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = ex (v a ⬝ᵥ remaining_condition W a) * f (remaining_condition W a)) ∧ ∀ a b, v a ⬝ᵥ remaining_condition W b = v b ⬝ᵥ remaining_condition W a + B a b
  period : ∀ l x, ex (B (r ^ 2 • localShiftPoint l) x) * F (x + r ^ 2 • localShiftPoint l) = ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (scaledShiftPoint (r ^ i) l) ∈ R

end PeriodLatticeRealization
