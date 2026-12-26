import EvenRowBipartiteRamsey

namespace EvenRows.Fourteen
set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

/-- The same anchor and gain as in the universal formula, in period-26 coordinates. -/
def base (n : Nat) := 3*n/13 - (if n%26 = 5 ∨ n%26 = 9 ∨ n%26 = 13 then 1 else 0)
def extra (n : Nat) := if n%26 = 5 then 36 else if n%26 = 9 then 28 else if n%26 = 13 then 22
  else if n%26 = 17 then 14 else if n%26 = 21 then 8 else 0

theorem parameters (n : Nat) : anchor 7 n = base n ∧ gain 7 n (base n) = extra n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 26
    · exact (show ∀ i : Fin 26, anchor 7 i.val = base i.val ∧
        gain 7 i.val (base i.val) = extra i.val by decide +kernel) ⟨n, hn⟩
    let m := n-26
    obtain ⟨ha, he⟩ := ih m (by omega)
    have b : base (26+m) = 6 + base m := by
      unfold base
      rw [Nat.add_mod_left]
      split <;> omega
    have e : extra (26+m) = extra m := by unfold extra; rw [Nat.add_mod_left]
    rw [show n = 26+m by omega, b, e, ← he]
    constructor
    · rw [← ha]
      unfold anchor
      rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      dsimp only
      split <;> split <;> omega
    · unfold gain bump
      rw [show slots 7 = 182 by decide, show massK 7 = 42 by decide]
      simp only [show (26+m)%2 = m%2 by omega,
        show (6+base m+1)%2 = (base m+1)%2 by omega]
      split <;> omega

theorem law (n t : Nat) (x : Grid) (hn : x.length = n) :
    formula 7 n t ≤ copies 7 t x ∧
    (profile 7 n (base n) (extra n) x → copies 7 t x = formula 7 n t) := by
  have h := formulaBound 7 n t x hn
  rw [lawProfile, (parameters n).1, (parameters n).2] at h
  exact h

