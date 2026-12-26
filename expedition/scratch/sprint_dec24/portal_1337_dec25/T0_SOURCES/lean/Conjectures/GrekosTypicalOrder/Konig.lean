import Mathlib.Tactic

/-!
# A compactness (Koenig) principle for sets of naturals

If `P H J` depends only on `J ∩ [0, H]`, is monotone in `H` and is satisfiable for each `H`,
then a single set satisfies `P H` for every `H`.
-/

namespace GrekosTypicalOrder

theorem konig (P : ℕ → Set ℕ → Prop)
    (loc : ∀ H J J', (∀ x ≤ H, x ∈ J ↔ x ∈ J') → P H J → P H J')
    (mono : ∀ H H' J, H ≤ H' → P H' J → P H J)
    (ex : ∀ H, ∃ J, P H J) : ∃ I : Set ℕ, ∀ H, P H I := by
  classical
  let Good : ℕ → Set ℕ → Prop := fun n J => ∀ H, ∃ J', P H J' ∧ ∀ x < n, (x ∈ J' ↔ x ∈ J)
  have good0 : Good 0 ∅ := fun H => by
    obtain ⟨J, hJ⟩ := ex H
    exact ⟨J, hJ, fun x hx => by omega⟩
  have step : ∀ n J, Good n J → ∃ J2, Good (n + 1) J2 ∧ ∀ x < n, (x ∈ J2 ↔ x ∈ J) := by
    intro n J hJ
    by_contra hcon
    have e1 : ∀ x < n, (x ∈ insert n J ↔ x ∈ J) := fun x hx => by
      simp [show x ≠ n by omega]
    have e0 : ∀ x < n, (x ∈ J \ {n} ↔ x ∈ J) := fun x hx => by
      simp [show x ≠ n by omega]
    have h1 : ¬ Good (n + 1) (insert n J) := fun h => hcon ⟨_, h, e1⟩
    have h0 : ¬ Good (n + 1) (J \ {n}) := fun h => hcon ⟨_, h, e0⟩
    simp only [Good, not_forall, not_exists, not_and] at h1 h0
    obtain ⟨H1, hH1⟩ := h1
    obtain ⟨H0, hH0⟩ := h0
    obtain ⟨J', hP, hag⟩ := hJ (max H1 H0)
    by_cases hn : n ∈ J'
    · obtain ⟨x, hx, hne⟩ := hH1 J' (mono _ _ _ (le_max_left _ _) hP)
      apply hne
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · rw [hag x h, e1 x h]
      · simp [hn]
    · obtain ⟨x, hx, hne⟩ := hH0 J' (mono _ _ _ (le_max_right _ _) hP)
      apply hne
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | rfl
      · rw [hag x h, e0 x h]
      · simp [hn]
  choose g hg using step
  let seq : (n : ℕ) → {J : Set ℕ // Good n J} := fun n =>
    Nat.rec ⟨∅, good0⟩ (fun n s => ⟨g n s.1 s.2, (hg n s.1 s.2).1⟩) n
  have hseq : ∀ n, (seq (n + 1)).1 = g n (seq n).1 (seq n).2 := fun n => rfl
  have hagree : ∀ m n x, x < n → n ≤ m → (x ∈ (seq m).1 ↔ x ∈ (seq n).1) := by
    intro m
    induction m with
    | zero => intro n x hx hn; omega
    | succ m ih =>
      intro n x hx hn
      rcases Nat.lt_or_ge n (m + 1) with h | h
      · rw [hseq, (hg m (seq m).1 (seq m).2).2 x (by omega)]
        exact ih n x hx (by omega)
      · obtain rfl : n = m + 1 := by omega
        exact Iff.rfl
  refine ⟨{x | x ∈ (seq (x + 1)).1}, fun H => ?_⟩
  obtain ⟨J', hP, hag⟩ := (seq (H + 1)).2 H
  refine loc H J' _ (fun x hx => ?_) hP
  rw [hag x (by omega)]
  show x ∈ (seq (H + 1)).1 ↔ x ∈ (seq (x + 1)).1
  exact hagree (H + 1) (x + 1) x (by omega) (by omega)

end GrekosTypicalOrder
