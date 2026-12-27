import Init
open Lean.Grind
theorem foo {R : Type} [CommRing R] (a b c : R) : (a+b)^2-(a^2+b^2)+c=2*a*b+c := by
  grind
theorem test (a b : Int) : (a+b)^2-(a^2+b^2)=2*a*b := by grind
#check Int.eq_of_mul_eq_mul_left
#check Int.mul_eq_mul_left_iff
#check Std.IsLinearOrder
theorem ff {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [OrderedRing R] [Std.LawfulOrderLT R] (x : R) (h : ∀ e : R, 0 < e → x ≤ e + e + e)
  (small : ∀ a : R, 0 < a → ∃ e : R, 0 < e ∧ e+e+e < a) : x ≤ 0 := by
  apply Classical.byContradiction
  intro h0
  obtain ⟨e, he, he2⟩ := small x (by grind)
  have := h e he
  grind
