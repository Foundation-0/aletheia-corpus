theorem superparticular_chain (n : Nat) :
    (n + 1) * (n + 2) * n = n * (n + 1) * (n + 2) := by
  rw [Nat.mul_comm ((n + 1) * (n + 2)) n, ← Nat.mul_assoc]

theorem mafatih_tanini_genus :
    (3 * 4) * 1 = 2 * 3 * 2 ∧
    4 * 9 * 2 = 3 * 8 * 3 ∧
    9 * 9 * 256 * 3 = 8 * 8 * 243 * 4 ∧
    9 ^ 6 > 2 * 8 ^ 6 ∧
    3 ^ 12 > 2 ^ 19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := superparticular_chain 2
    decide
  · decide
  · decide
  · decide
  · decide

