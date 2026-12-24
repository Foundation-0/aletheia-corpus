def b1 (a j : Nat) : Bool := a / 2^j % 2 == 1
theorem t1 : (5:Nat).testBit 0 = true := by decide +kernel
theorem t2 : b1 5 0 = true := by decide +kernel
theorem t3 : (2:Int) * 3 < 7 := by decide +kernel
theorem t3b : (2:Int) * 3 = 6 := by decide +kernel
theorem t4 : [1,2].getD 0 0 = 1 := by decide +kernel
theorem t5 : ∀ a, a < 3 → a < 4 := by decide +kernel
theorem t6 : ∀ a : Fin 3, ∀ b : Fin 3, b1 a.val b.val = b1 a.val b.val := by decide +kernel
theorem t7 : decide ((2:Int) * 3 < 7) = true := rfl
def alt (p : Nat → Bool) : Nat → Bool | 0 => true | n+1 => alt p n && p n
theorem alt_spec {p : Nat → Bool} : ∀ {n}, alt p n = true → ∀ i, i < n → p i = true
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n+1, h, i, hi => by
    have h' : (alt p n && p n) = true := h
    cases ha : alt p n with
    | false => rw [ha] at h'; exact Bool.noConfusion h'
    | true =>
      rw [ha] at h'
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl h1 => exact alt_spec ha i h1
      | inr h2 => rw [h2]; exact h'
#print axioms t1
#print axioms t2
#print axioms t3
#print axioms t3b
#print axioms t4
#print axioms t5
#print axioms t6
#print axioms t7
#print axioms alt_spec
