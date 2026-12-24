/- Reading edition
Proves computability of the explicit growth bounds and shows that iterating the quadratic
step dominates the starting value and satisfies a maximum recurrence.
-/

import P.Arithmetic.E.ExplicitQuadraticGrowthParametersPart2
import P.Arithmetic.C.ComputableIterationAndPowerTowersPart2

namespace ArithmeticCore.E.LocalCertificateExistence
open ArithmeticCore ArithmeticCore.E.AdmissibleBounds

theorem computable_powerFourBound (b : ℕ) : Computable (powerFourBound b) := by
  have hHalfComputable : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (computable_nat_add (computable_nat_add Computable.id (computable_nat_const b)) (computable_nat_const 1)) (computable_nat_const 2)
  exact (computable_nat_arithmetic ℕ _ _ (computable_nat_pow (computable_nat_const 4) hHalfComputable) (computable_nat_const 1)).2.2.2.2

theorem computable_quadraticStep : Computable quadraticStep := computable_nat_mul (computable_nat_add Computable.id (computable_nat_const 1)) Computable.id

theorem computable_basePowerFourBound : Computable basePowerFourBound := computable_powerFourBound baseOffset

theorem computable_auxiliaryDegreeBound : Computable auxiliaryDegreeBound := by
  have hm := computable_basePowerFourBound
  have h1 : Computable fun l => 2 * basePowerFourBound l := computable_nat_mul (computable_nat_const 2) hm
  have h2 : Computable fun l => 2 * (8 * (basePowerFourBound l + 1) ^ 2 * (l + (growthBound5 + 2))) :=
    computable_nat_mul (computable_nat_const 2) (computable_nat_mul (computable_nat_mul (computable_nat_const 8) (computable_nat_pow (computable_nat_add hm (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_add Computable.id (computable_nat_const (growthBound5 + 2))))
  exact computable_variable_iterate3 ℕ quadraticStep _ _ computable_quadraticStep h1 h2

theorem le_quadraticStep (N : ℕ) : N ≤ quadraticStep N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem le_iteratedQuadraticStep (S N : ℕ) : N ≤ iteratedQuadraticStep S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [iteratedQuadraticStep, Function.iterate_succ_apply]
    exact (le_quadraticStep N).trans (ih _)

theorem iteratedQuadraticStep_succ_eq_max (S N : ℕ) : iteratedQuadraticStep (S + 1) N = max N (iteratedQuadraticStep S (quadraticStep N)) := by
  rw [max_eq_right ((le_quadraticStep N).trans (le_iteratedQuadraticStep _ _)), iteratedQuadraticStep, iteratedQuadraticStep, Function.iterate_succ_apply]

end ArithmeticCore.E.LocalCertificateExistence
