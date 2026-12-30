import SharpEffectiveABCHall
import Sub74ProjectiveAbc
import ParametricRationalAbc
set_option autoImplicit false
open Door13
namespace Door13Stock

theorem gibbs_eq (n : ℕ) : gibbs n = GibbsBreakthroughAbc.exponent n := rfl
theorem step_eq (s n : ℕ) : parametric s n = ParametricRationalAbc.stepExponent s n := rfl
theorem projective_eq (n : ℕ) :
    projective n = 11799*n/1600 + 3*Nat.log 2 (n+2) + 74 := by
  rw [projective, Nat.log2_eq_log_two]

#print axioms gibbs_eq
#print axioms step_eq
#print axioms projective_eq
#print axioms GibbsBreakthroughAbc.abc_explicit_sub_7_65
#print axioms GibbsBreakthroughAbc.abc_explicit_linear_153_20
#print axioms GibbsBreakthroughAbc.abc_explicit_linear_8
#print axioms ParametricRationalAbc.parametric_step_abc_explicit
#print axioms ParametricRationalAbc.abc_slope_12233_1600_add_eps
#print axioms Sub74ProjectiveAbc.projective_abc_of_Bexp
#print axioms Sub74ProjectiveAbc.abc_log_le_exact_slope_11799_1600
#print axioms Sub74ProjectiveAbc.abc_le_exp_exact_slope_11799_1600
#print axioms Sub74ProjectiveAbc.abc_log_le_59_div_8
#print axioms Sub74ProjectiveAbc.abc_log_le_37_div_5
#print axioms Sub74ProjectiveAbc.abc_log_le_15_div_2
#print axioms Sub74ProjectiveAbc.abc_le_exp_59_div_8
#print axioms Sub74ProjectiveAbc.abc_le_exp_15_div_2
#print axioms Sub74ProjectiveAbc.abc_log_le_n0
#print axioms Sub74ProjectiveAbc.abc_log_le_n1
#print axioms Sub74ProjectiveAbc.abc_log_le_n3
#print axioms Sub74ProjectiveAbc.abc_log_le_n5
#print axioms Sub74ProjectiveAbc.abc_log_le_n11
#print axioms Sub74ProjectiveAbc.abc_log_le_n15
#print axioms Sub74ProjectiveAbc.abc_log_le_n41
#print axioms Sub74ProjectiveAbc.abc_log_le_n42
end Door13Stock
