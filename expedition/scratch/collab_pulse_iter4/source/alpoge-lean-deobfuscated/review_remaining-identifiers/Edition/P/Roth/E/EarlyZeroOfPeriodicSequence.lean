/- Reading edition
If the zero set of an integer sequence repeats with period L strictly after B, any zero yields one
by B + L. Apply this to recurrences with a uniform bound on the start and period of their zero sets.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem zero_within_bound_of_periodic {f : ℕ → ℤ} {L B : ℕ} (hL : 0 < L)
    (hf : ZerosPeriodicStrictlyAfter f L B) {k : ℕ} (hk : f k = 0) : ∃ k' ≤ B + L, f k' = 0 := by
  by_cases hkle : k ≤ B + L
  · exact ⟨k, hkle, hk⟩
  · have hModLt := Nat.mod_lt (k - (B + 1)) hL
    refine ⟨B + 1 + (k - (B + 1)) % L, by omega, ?_⟩
    refine (hf _ _ (by omega) (by omega) ?_).2 hk
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (by omega : B + 1 ≤ k)]

theorem early_zero_of_periodic_zeros : SkolemBoundOfPeriodicZerosSpec := by
  intro P B hper N M c u0 hc hu ⟨k, hk⟩
  obtain ⟨hP, hPerSnd⟩ := hper N M c u0 hc hu
  exact zero_within_bound_of_periodic hP hPerSnd hk

end ArithmeticCore.Roth2.Subspace2
