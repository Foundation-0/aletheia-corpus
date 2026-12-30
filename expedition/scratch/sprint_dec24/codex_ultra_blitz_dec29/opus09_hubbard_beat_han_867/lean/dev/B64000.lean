import Init
-- micro benchmark: per item, a handful of Nat ops on packed codes, a small insertion sort, an accumulation in a packed Nat
def actx (g p : Nat) : Nat := Nat.add (Nat.mod (Nat.div p 64) 64) (Nat.mul 64 (Nat.sub 48 (Nat.mod p 64)))
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => bif Nat.ble x y then x :: y :: ys else y :: ins x ys
def srt : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (srt xs)
def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => bif Nat.beq x y then beqL xs ys else false
  | _, _ => false
def item (s : Nat) : List Nat := srt [actx 1 (Nat.mod (Nat.mul s 7919) 16777216), actx 2 (Nat.mod (Nat.mul s 104729) 16777216), actx 3 (Nat.mod (Nat.mul s 1299709) 16777216)]
def run : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => bif beqL (item n) (item n) then run n (Nat.add acc (Nat.shiftLeft n (Nat.mul 100 (Nat.mod n 200)))) else 0
set_option maxRecDepth 1000000 in
theorem t : Nat.ble 1 (run 64000 0) = true := by decide +kernel
