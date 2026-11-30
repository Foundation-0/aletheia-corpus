/-
S237 Foundation-0 Challenge specification module (pure Init, zero axioms).
Contains problem statement specifications isolated from solution proofs (`S237`).
-/

namespace S237.Challenge

def quadForm2 (a b c x1 x2 : Int) : Int :=
  a * x1 * x1 + 2 * b * x1 * x2 + c * x2 * x2

def quadForm3 (a b c d e f x1 x2 x3 : Int) : Int :=
  a * x1 * x1 + c * x2 * x2 + f * x3 * x3 +
    2 * b * x1 * x2 + 2 * d * x1 * x3 + 2 * e * x2 * x3

def schur2Spec (a b c : Int) : Prop :=
  0 < a ∧ 0 ≤ a * c - b * b

def det3 (a b c d e f : Int) : Int :=
  a * (c * f - e * e) - b * (b * f - d * e) + d * (b * e - c * d)

def schur3Spec (a b c d e f : Int) : Prop :=
  0 < a ∧ 0 < a * c - b * b ∧ 0 ≤ det3 a b c d e f

def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

def quadFormN (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumTo n (fun i => sumTo n (fun j => M i j * x i * x j))

def offDiagAbsSum (n : Nat) (M : Nat → Nat → Int) (i : Nat) : Int :=
  sumTo n (fun j => if j = i then 0 else Int.ofNat (Int.natAbs (M i j)))

def diagDomSpec (n : Nat) (M : Nat → Nat → Int) : Prop :=
  (∀ i j, i < n → j < n → M i j = M j i) ∧
  (∀ i, i < n → offDiagAbsSum n M i ≤ M i i)

def farkasInfeasibleSpec (a rhs upper : Int) : Prop :=
  (∀ x : Int, rhs ≤ a * x ∧ a * x ≤ upper) → False

end S237.Challenge
