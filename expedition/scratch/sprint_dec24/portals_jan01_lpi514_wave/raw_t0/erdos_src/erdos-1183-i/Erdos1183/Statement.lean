import Erdos1183.Ideal
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
The two definitions IsMonochromatic and f agree with Formal Conjectures,
FormalConjectures/ErdosProblems/1183.lean (blob e87493b9ed36f3a3714b05d06126318ce05ddc1a).
The set of guaranteed sizes is factored out so that its maximum is explicit.
-/
namespace Erdos1183

def IsMonochromatic {n : ℕ} (c : Finset (Fin n) → Bool) (𝓕 : Finset (Finset (Fin n))) : Prop :=
  ∃ b : Bool, ∀ A ∈ 𝓕, c A = b

def guaranteed (n : ℕ) : Set ℕ :=
  {m | ∀ c : Finset (Fin n) → Bool, ∃ 𝓕 : Finset (Finset (Fin n)),
    m ≤ 𝓕.card ∧ IsMonochromatic c 𝓕 ∧ IsSublattice (𝓕 : Set (Finset (Fin n)))}

noncomputable def f (n : ℕ) : ℕ := sSup (guaranteed n)

theorem guaranteed_nonempty (n : ℕ) : (guaranteed n).Nonempty := by
  refine ⟨0, fun c => ⟨∅, by simp, ⟨true, by simp⟩, ?_⟩⟩
  simp

theorem guaranteed_bounded (n : ℕ) : BddAbove (guaranteed n) := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  intro m hm
  obtain ⟨𝓕, h, _⟩ := hm (fun _ => true)
  exact h.trans 𝓕.card_le_univ

theorem f_mem (n : ℕ) : f n ∈ guaranteed n :=
  Nat.sSup_mem (guaranteed_nonempty n) (guaranteed_bounded n)

theorem f_upper {n k : ℕ} (c : Finset (Fin n) → Bool)
    (h : ∀ 𝓕 : Finset (Finset (Fin n)), IsMonochromatic c 𝓕 →
      IsSublattice (𝓕 : Set (Finset (Fin n))) → 𝓕.card ≤ k) : f n ≤ k := by
  obtain ⟨𝓕, h₀, hm, hc⟩ := f_mem n c
  exact h₀.trans (h 𝓕 hm hc)

theorem f_lower {n k : ℕ} (h : k ∈ guaranteed n) : k ≤ f n :=
  le_csSup (guaranteed_bounded n) h

end Erdos1183
