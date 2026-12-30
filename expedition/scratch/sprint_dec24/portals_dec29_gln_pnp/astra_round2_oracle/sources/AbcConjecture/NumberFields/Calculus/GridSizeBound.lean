import AbcConjecture.NumberFields.Calculus.GridStatement

namespace AbcNumberFields.BlockC

theorem iteratedQuadraticBound_zero (M : ℕ) : iteratedQuadraticBound 0 M = 0 := rfl

theorem iteratedQuadraticBound_succ (l M : ℕ) : iteratedQuadraticBound (l + 1) M = 2 * M + iteratedQuadraticBound l (8 * (2 * M + 1) ^ 2) := rfl

theorem iteratedQuadraticBound_mono_right : ∀ (l M M' : ℕ), M ≤ M' → iteratedQuadraticBound l M ≤ iteratedQuadraticBound l M'
  | 0, M, M', _ => by simp [iteratedQuadraticBound_zero]
  | l + 1, M, M', h => by
    rw [iteratedQuadraticBound_succ, iteratedQuadraticBound_succ]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := iteratedQuadraticBound_mono_right l _ _ h1
    omega

theorem iteratedQuadraticBound_le_succ (l M : ℕ) : iteratedQuadraticBound l M ≤ iteratedQuadraticBound (l + 1) M := by
  rw [iteratedQuadraticBound_succ]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := iteratedQuadraticBound_mono_right l _ _ h1
  omega

theorem iteratedQuadraticBound_mono_left (M l l' : ℕ) (h : l ≤ l') : iteratedQuadraticBound l M ≤ iteratedQuadraticBound l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (iteratedQuadraticBound_le_succ _ M)

theorem pow_add_le_add_pow (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_le_add_pow a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]

theorem poly_step (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]

theorem iteratedQuadraticBound_le_tower : ∀ (l M : ℕ), iteratedQuadraticBound l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [iteratedQuadraticBound_zero]
  | l + 1, M => by
    rw [iteratedQuadraticBound_succ]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := iteratedQuadraticBound_le_tower l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      pow_add_le_add_pow _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact poly_step M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega

theorem c2b : C2b := by
  refine ⟨fun l l' M M' hl hM => ?_, iteratedQuadraticBound_le_tower⟩
  exact le_trans (iteratedQuadraticBound_mono_right l M M' hM) (iteratedQuadraticBound_mono_left M' l l' hl)

end AbcNumberFields.BlockC
