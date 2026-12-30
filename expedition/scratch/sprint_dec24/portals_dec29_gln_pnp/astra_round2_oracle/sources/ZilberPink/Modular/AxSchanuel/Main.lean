import Mathlib
import ZilberPink.Modular.AxSchanuel.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.S

theorem asm_rank_bound (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem main_implication_holds : ZilberPinkModular.S.AxSchanuelJOfLemmas := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS2e _ _ _ _ _ _ _ hS4b hS4c hS4d hS5 hS6 hS7
    C F _ _ _ _ _ D hD ι _ _ t P Q R hDt hQR hram
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ rk C (Set.range t) + rk C (Set.range (jInvariantOfEisenstein Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, Ds, hStd, hrk, ht, hx⟩ :=
      hS2e C F D hD ι t P Q R hDt hQR hram
    have hrk3 : rk C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      asm_rank_bound _ _ _ _ h1 hrk
    have hspan := hS4b C K ι t' l s r Ds hStd
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      hS6 C ι (hC C t' l s r) (hS4c C K ι t' l s r Ds hStd) (hS4d C K ι t' l s r Ds hStd hrk3)
        (hS5 C K ι t' l s r Ds hStd hspan)
    obtain ⟨h7t, h7l⟩ := hS7 C K ι t' l s r Ds hStd hspan i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans h7l⟩
    rw [← ht i k]
    exact h7t

end ZilberPinkModular.S
