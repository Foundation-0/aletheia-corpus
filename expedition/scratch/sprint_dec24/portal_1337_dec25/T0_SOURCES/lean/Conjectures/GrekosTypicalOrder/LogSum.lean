import Conjectures.GrekosTypicalOrder.LogIx

/-!
# Logarithmic groups, weighted form

Same as `exists_independent_many_log_ix`, but the multiplicity bound is replaced by the
convergence hypothesis `∑ t ∈ Idx, 1 / (sm t)^2 < 1`.  This is what is needed for thresholds
that depend on the modulus `k`.
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem exists_independent_many_log_sum {ι : Type} (T : Finset ℕ) (Nb : ℕ → Finset ℕ) (Δ : ℕ)
    (hΔ : ∀ v ∈ T, ((Nb v).filter (fun x => x ∈ T)).card ≤ Δ)
    (hirr : ∀ v ∈ T, v ∉ Nb v)
    (hsymm : ∀ u ∈ T, ∀ v ∈ T, v ∈ Nb u → u ∈ Nb v)
    (Idx : Finset ι) (sm : ι → ℕ) (U : ι → Finset ℕ)
    (hL : ∀ t ∈ Idx, 2 ≤ sm t)
    (hsum : ∑ t ∈ Idx, (1 : ℝ) / (sm t : ℝ) ^ 2 < 1)
    (hU : ∀ t ∈ Idx, ∀ u ∈ U t, u ∈ T ∧ sm t - u ∈ T ∧ u < sm t - u ∧ sm t - u ∉ Nb u) :
    ∃ I : Finset ℕ, I ⊆ T ∧ (∀ u ∈ I, ∀ v ∈ I, v ∉ Nb u) ∧
      ∀ t ∈ Idx, (U t).card / Gf Δ (sm t) ≤
        ((U t).filter (fun u => u ∈ I ∧ sm t - u ∈ I)).card := by
  have hUs : ∀ t ∈ Idx, (U t).card ≤ sm t := by
    intro t ht
    calc (U t).card ≤ (range (sm t)).card := card_le_card (fun u hu => by
        have := (hU t ht u hu).2.2.1; rw [mem_range]; omega)
      _ = sm t := card_range _
  apply exists_independent_many_ix T Nb Δ hΔ hirr hsymm Idx sm U
    (fun t => (U t).card / Gf Δ (sm t)) (fun t => Gf Δ (sm t)) hU
    (fun t _ => Nat.div_mul_le_self _ _)
  have hterm : ∀ t ∈ Idx, ((U t).card / Gf Δ (sm t) : ℕ) *
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ (Gf Δ (sm t) / (2 * (Δ + 1) ^ 2)) ≤
        1 / (sm t : ℝ) ^ 2 := by
    intro t ht
    have h3 := hL t ht
    have hr : (((U t).card / Gf Δ (sm t) : ℕ) : ℝ) ≤ sm t := by
      have : (U t).card / Gf Δ (sm t) ≤ sm t :=
        (Nat.div_le_self _ _).trans (hUs t ht)
      exact_mod_cast this
    have hrho := rho_group_le Δ (sm t) (by omega)
    have hs0 : (0 : ℝ) < sm t := by exact_mod_cast (by omega : 0 < sm t)
    calc _ ≤ (sm t : ℝ) * (1 / (sm t : ℝ) ^ 3) := by
          apply mul_le_mul hr hrho (pow_nonneg (by
            have h2 : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith) _) hs0.le
      _ = 1 / (sm t : ℝ) ^ 2 := by field_simp
  exact lt_of_le_of_lt (sum_le_sum hterm) hsum

end GrekosTypicalOrder
