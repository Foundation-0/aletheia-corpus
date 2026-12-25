import Conjectures.JeffriesDiceTournaments.TiesAlternative
import Mathlib.Tactic

open Filter

namespace JeffriesDiceTournaments.Ties

/-- An asymmetric law has positive second moment. -/
theorem var_pos_of_asymm (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (hasymm : ∃ z, p z ≠ p (-z)) :
    0 < ∑ z ∈ S, p z * (z:ℝ) ^ 2 := by
  by_contra hle
  push Not at hle
  have hnn : ∀ z ∈ S, 0 ≤ p z * (z:ℝ) ^ 2 := fun z _ => mul_nonneg (hn z) (sq_nonneg _)
  have hzero : ∀ z ∈ S, p z * (z:ℝ) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (le_antisymm hle (Finset.sum_nonneg hnn))
  have hp0 : ∀ z : ℤ, z ≠ 0 → p z = 0 := by
    intro z hz
    by_cases hzS : z ∈ S
    · have := hzero z hzS
      have hz2 : (z:ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hz)
      exact (mul_eq_zero.mp this).resolve_right hz2
    · exact hs z hzS
  obtain ⟨z, hz⟩ := hasymm
  by_cases h0 : z = 0
  · subst h0; simp at hz
  · exact hz (by rw [hp0 z h0, hp0 (-z) (neg_ne_zero.mpr h0)])

/-- The hard step for aperiodic laws. -/
theorem hardStep_aperiodic (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (hsum : ∑ z ∈ S, p z = 1) (hmean : ∑ z ∈ S, z * p z = 0)
    (hasymm : ∃ z, p z ≠ p (-z)) (hap : Aperiodic S p) :
    ∀ᶠ n : ℕ in atTop, imbalance S p n ≠ 0 := by
  rcases aperiodic_alternative S p hn hs hsum hmean (var_pos_of_asymm S p hn hs hasymm) hap with
    h | h
  · obtain ⟨z, hz⟩ := hasymm
    exact absurd (h z) hz
  · exact h

end JeffriesDiceTournaments.Ties
