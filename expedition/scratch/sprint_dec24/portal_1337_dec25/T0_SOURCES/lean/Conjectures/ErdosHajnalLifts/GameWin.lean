import Conjectures.ErdosHajnalLifts.GameMain

/-!
# The abstract game is won
-/

namespace EHLifts

open Pos Classical

/-- **Abstract erase-and-add game.** For every finite graph `H` and `k ≥ 1`, the first player
forces a red induced copy of `H` or a blue clique of order `k`. -/
theorem game_win {W : Type} [Fintype W] (H : SimpleGraph W) :
    ∀ k, 1 ≤ k → ∀ c, Wins {c} (goalHk H k) Pos.empty := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro c
    refine Wins.step ∅ (Finset.empty_subset _) (fun x _ a c' _ => Wins.done (Or.inr ⟨{x}, ?_, ?_, ?_⟩))
    · intro u hu
      rw [Finset.mem_singleton] at hu
      subst hu
      simp [move, addv, erase, Pos.empty]
    · simp
    · intro u hu v hv huv
      rw [Finset.mem_singleton] at hu hv
      exact absurd (hu.trans hv.symm) huv
  | succ k hk ih =>
    intro c0
    have haux := aux (goalHk H k) (mono_goalHk H k) ih
    have main : ∀ n : ℕ, ∀ s : Finset W, Fintype.card W - s.card = n → ∀ (φ : W → ℕ) (q : Pos),
        PrefixOK H s φ q → Wins {c0} (goalHk H (k + 1)) q := by
      intro n
      induction n with
      | zero =>
        intro s hn φ q hq
        have hs : s = Finset.univ :=
          Finset.eq_univ_of_card s (le_antisymm (Finset.card_le_univ s) (by omega))
        subst hs
        refine Wins.done (Or.inl ⟨φ, ?_, fun a => hq.1 a (Finset.mem_univ a), fun a b hab => ?_⟩)
        · intro a b hab
          exact hq.2.1 (Finset.mem_univ a) (Finset.mem_univ b) hab
        · exact hq.2.2 a (Finset.mem_univ a) b (Finset.mem_univ b) hab
      | succ n ihn =>
        intro s hn φ q hq
        obtain ⟨h, hh⟩ : ∃ h, h ∉ s := by
          by_contra hne
          have : s = Finset.univ := Finset.eq_univ_of_forall (fun a => by_contra fun ha => hne ⟨a, ha⟩)
          rw [this, Finset.card_univ] at hn
          omega
        refine stage_key H k hk c0 s φ h hh (fun φ' q' hq' => ihn (insert h s) ?_ φ' q' hq')
          q ∅ hq (Finset.empty_subset _) (by simp) (by simp) ?_
        · rw [Finset.card_insert_of_notMem hh]; omega
        · rw [subpos_empty]; exact haux _
    exact main _ ∅ rfl (fun _ => 0) Pos.empty ⟨by simp, by simp, by simp⟩

end EHLifts
