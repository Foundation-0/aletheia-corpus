import RealHall
import RationalAbcStep16
import RationalAbcStep32
set_option autoImplicit false
open Door13
namespace Door13Sharp

theorem step16_eq (n : ℕ) : step16 n = RationalAbcStep16.exponent n := rfl
theorem step32_eq (n : ℕ) : step32 n = RationalAbcStep32.exponent n := rfl
theorem table_eq (n : ℕ) : tuned n = Abc.Tuned.exponent n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _+13 => rfl
theorem old_eq (n : ℕ) : old n = AbcVojtaHyperbolicity.small n := rfl
theorem tower_eq (n : ℕ) :
    displayed n = AbcVojtaHyperbolicity.tower 10 (2^15*(n+2)) := rfl

#print axioms step16_eq
#print axioms step32_eq
#print axioms table_eq
#print axioms old_eq
#print axioms tower_eq
#print axioms Abc.abc_explicit_sharp
#print axioms Abc.Tuned.abc_explicit_tuned
#print axioms Abc.Tuned.abc_quadratic
#print axioms Abc.PlainCount.abc_quadratic
#print axioms RationalAbcStep16.abc_explicit
#print axioms RationalAbcStep32.abc_explicit
#print axioms RationalAbcStep32.exponent_lt_step16
#print axioms SharpProjective.projective_abc_of_Bexp
end Door13Sharp
