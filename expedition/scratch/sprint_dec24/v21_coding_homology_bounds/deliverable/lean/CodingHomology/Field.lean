/-
The fields with two and three elements. Everything about general fields uses the class `Field` of the core library.
-/
namespace CodingHomology
export Lean.Grind (Field CommRing CommSemiring)

/-- The field with two elements. -/
def F2 : Type := Fin 2

/-- The field with three elements. -/
def F3 : Type := Fin 3

namespace F2
instance : DecidableEq F2 := inferInstanceAs (DecidableEq (Fin 2))
instance : CommRing F2 := inferInstanceAs (CommRing (Fin 2))
instance : Lean.Grind.IsCharP F2 2 := inferInstanceAs (Lean.Grind.IsCharP (Fin 2) 2)

theorem cases (a : F2) : a = 0 ∨ a = 1 := by
  have h : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  exact h a

instance : Lean.Grind.PowIdentity F2 2 where
  pow_eq a := by rcases F2.cases a with h | h <;> subst h <;> rfl

/-- Powers with integer exponents. Every element is its own inverse. -/
def power (a : F2) : Int → F2
  | .ofNat n => a ^ n
  | .negSucc n => a ^ (n + 1)

instance : Field F2 where
  inv a := a
  div a b := a * b
  zpow := ⟨power⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel {a} h := by rcases F2.cases a with e | e <;> subst e <;> first | rfl | exact absurd rfl h
  zpow_zero a := Lean.Grind.Semiring.pow_zero a
  zpow_succ a n := Lean.Grind.Semiring.pow_succ a n
  zpow_neg a n := by
    cases n with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl

theorem ne_zero {a : F2} : a ≠ 0 ↔ a = 1 := by
  rcases F2.cases a with h | h <;> subst h <;> decide

theorem add_self (a : F2) : a + a = 0 := by grind

theorem eq_of_add {a b : F2} (h : a + b = 0) : a = b := by grind
end F2

namespace F3
instance : DecidableEq F3 := inferInstanceAs (DecidableEq (Fin 3))
instance : CommRing F3 := inferInstanceAs (CommRing (Fin 3))
instance : Lean.Grind.IsCharP F3 3 := inferInstanceAs (Lean.Grind.IsCharP (Fin 3) 3)

theorem cases (a : F3) : a = 0 ∨ a = 1 ∨ a = -1 := by
  have h : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide
  exact h a

/-- Powers with integer exponents. Every element is its own inverse. -/
def power (a : F3) : Int → F3
  | .ofNat n => a ^ n
  | .negSucc n => a ^ (n + 1)

instance : Field F3 where
  inv a := a
  div a b := a * b
  zpow := ⟨power⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel {a} h := by
    rcases F3.cases a with e | e | e <;> subst e <;> first | rfl | exact absurd rfl h
  zpow_zero a := Lean.Grind.Semiring.pow_zero a
  zpow_succ a n := Lean.Grind.Semiring.pow_succ a n
  zpow_neg a n := by
    cases n with
    | ofNat n => cases n <;> rfl
    | negSucc n => rfl

theorem two_ne_zero : (2 : F3) ≠ 0 := by decide
end F3

theorem one_ne_zero {K : Type} [Field K] : (1 : K) ≠ 0 := by
  intro h; grind

theorem rat_two_ne_zero : (2 : Rat) ≠ 0 := by decide

end CodingHomology
