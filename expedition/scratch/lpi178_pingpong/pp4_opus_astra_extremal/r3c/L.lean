import EvenRowBipartiteRamsey
open EvenRows

namespace EvenRows.Fourteen
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000

def base (n : Nat) := 3*n/13 - (if n%26 = 5 ∨ n%26 = 9 ∨ n%26 = 13 then 1 else 0)
def extra (n : Nat) := if n%26 = 5 then 36 else if n%26 = 9 then 28 else if n%26 = 13 then 22
  else if n%26 = 17 then 14 else if n%26 = 21 then 8 else 0
def score (n t : Nat) := value 7 n (base n) (extra n) t

theorem law (n t : Nat) (x : Grid) (hn : x.length = n) :
    score n t ≤ copies 7 t x ∧
    (profile 7 n (base n) (extra n) x → copies 7 t x = score n t) := by
  apply universal _ _ _ _ _ _ _ _ hn
  · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
    unfold base
    split <;> omega
  · rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
    unfold extra bump base
    repeat' first | omega | split


end EvenRows.Fourteen
