/-
S236 Foundation-0 Tri-Cornerstone Challenge specification module (pure Init, zero axioms).
Contains problem statement specifications isolated from solution proofs (`S236`).
-/

namespace S236.Challenge

def pythagoreanSpec (a b c : Int) : Prop := a * a + b * b = c * c

def positiveDefinite2Spec (a b c : Int) : Prop := 0 < a ∧ 0 < a * c - b * b

def circulantPeriodicSpec (n : Nat) (f : Int → Int) : Prop := ∀ x, f (x + n) = f x

def halfTieWitnessSpec (q x : Nat) : Prop :=
  (2 * x + q / 2) / q ≠ (2 * x + (q + 1) / 2) / q

end S236.Challenge
