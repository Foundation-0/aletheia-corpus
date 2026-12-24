/- Reading edition
Instantiates the combined bound builder with the explicit cubic constant, proves its
computability, and deduces both existential real and computable natural main bound
statements.
-/

import P.Arithmetic.M.MainBoundAssemblyFromLiftBound
import P.Arithmetic.E.ExplicitCubicLiftBound
import P.Arithmetic.C.ComputabilityOfExplicitBounds
import P.Arithmetic.S.SexticHyperellipticExampleProof

namespace ArithmeticCore.D

def explicitMainBound : ℕ → ℕ → ℕ → ℕ := mainBoundFromLift cubicBound

theorem explicit_weighted_curve_height_bound : WeightedCurveHeightBoundFamily explicitMainBound :=
    mainBoundFromLift_holds explicit_lift_bound_holds

theorem auxiliary_arithmetic_input : weightedCurveHeightBoundExists := exists_real_bound_of_lift explicit_lift_bound_holds

private theorem computable_cubicLiftBound :
    Computable fun q : ℕ × ℕ × ℕ => cubicBound q.1 q.2.1 q.2.2 := by
  unfold cubicBound
  exact computable_nat_mul (computable_nat_const 100) (computable_nat_pow (computable_nat_add (computable_nat_add
      (computable_nat_mul Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)) (computable_nat_const 2)) (computable_nat_const 3))

theorem combined_bound_of_auxiliary_results : computableWeightedCurveHeightBound :=
  exists_computable_bound_of_lift explicit_lift_bound_holds combined_bound_computable computable_cubicLiftBound

theorem exists_real_main_bound : BinaryFormRootHeights.EffectiveRootHeightBound :=
    public_exists_real_bound_of_lift explicit_lift_bound_holds

theorem exists_computable_main_bound : BinaryFormRootHeights.ComputableRootHeightBound :=
  public_computable_bound_of_lift explicit_lift_bound_holds combined_bound_computable computable_cubicLiftBound

end ArithmeticCore.D
