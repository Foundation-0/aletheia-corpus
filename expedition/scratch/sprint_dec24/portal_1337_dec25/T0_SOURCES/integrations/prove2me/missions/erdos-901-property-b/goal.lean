import Mathlib

theorem Prove2MeErdos901.edge_lower_bound :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (v : ℕ) (H : Finset (Finset (Fin v))),
        (∀ e ∈ H, e.card = n) →
        (¬ ∃ c : Fin v → Bool, ∀ e ∈ H, ∃ i ∈ e, ∃ j ∈ e, c i ≠ c j) →
        (1 : ℝ) / 10 ^ 12 * (2 : ℝ) ^ n *
          Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) < (H.card : ℝ) := by sorry
