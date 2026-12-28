import CodingHomology.Walk
/-
Rows of Pascal's triangle as lists. They give binomial numbers, balls and Krawtchouk numbers in a few steps, where the
recursion for a single binomial number needs as many steps as its value.
-/
namespace CodingHomology

/-- Neighbouring sums of a row that starts after the entry `a`, with 0 behind the end. -/
def nextRow : Nat → List Nat → List Nat
  | a, [] => [a]
  | a, b :: l => (a + b) :: nextRow b l

/-- Row `n` of Pascal's triangle. -/
def row : Nat → List Nat
  | 0 => [1]
  | n + 1 => nextRow 0 (row n)

theorem nextRow_getD (a : Nat) (l : List Nat) (k : Nat) : (nextRow a l).getD k 0 = (a :: l).getD k 0 + l.getD k 0 := by
  induction l generalizing a k with
  | nil => cases k <;> rfl
  | cons b l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih b k

theorem row_getD (n k : Nat) : (row n).getD k 0 = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    unfold row
    rw [nextRow_getD, ih]
    cases k with
    | zero => rw [choose_zero, choose_zero]; rfl
    | succ k => rw [List.getD_cons_succ, ih]; rfl

/-- The number of vectors within distance `t`, read off Pascal's triangle. -/
def ballOf (n t : Nat) : Nat := psum (fun k => (row n).getD k 0) (t + 1)

theorem ballOf_eq (n t : Nat) : ballOf n t = ball n t := by
  unfold ballOf ball; exact psum_congr fun k _ => row_getD n k

/-- Krawtchouk numbers, read off Pascal's triangle. -/
def krawtchoukOf (n j i : Nat) : Int :=
  psum (fun s => (-1) ^ s * ((row i).getD s 0 : Nat) * ((row (n - i)).getD (j - s) 0 : Nat)) (j + 1)

theorem krawtchoukOf_eq (n j i : Nat) : krawtchoukOf n j i = krawtchouk n j i :=
  psum_congr fun s _ => by rw [row_getD, row_getD]

end CodingHomology
