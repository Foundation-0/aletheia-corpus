import Definitions.Def_Prove2MeBardakovSlices

open Prove2MeBardakovSlices

theorem Prove2MeBardakovSlices.strictSampleSigns :
    ∀ n : ℕ, 2 ≤ n → Even n →
      ∃ f : Coeffs, Expansion n f ∧
        (∀ a b c : ℕ, a + 2 * b + 3 * c = n →
          0 < (-1 : ℤ) ^ (b * (c + 1) + c) * f a b c) ∧
        (132 ≤ n → ∀ c j : ℕ, 2 ≤ c → 3 * c + 3 ≤ n →
          c < j → j + c / 2 < n / 2 →
          0 < (-1 : ℝ) ^ j * sliceValue n c f (sample n c j)) := by sorry
