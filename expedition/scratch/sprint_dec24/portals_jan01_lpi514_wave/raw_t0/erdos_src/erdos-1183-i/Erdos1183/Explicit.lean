import Erdos1183.Asymptotic

/-!
Statement comparison. Write out both binary closure requirements and the
quantification over all two-colourings of all subsets, including the empty set.
-/
namespace Erdos1183
open Filter Asymptotics

namespace Explicit

def closed {n : ℕ} (L : Finset (Finset (Fin n))) :=
  ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L

theorem closed_iff {n : ℕ} (L : Finset (Finset (Fin n))) :
    closed L ↔ IsSublattice (L : Set (Finset (Fin n))) := by
  constructor
  · intro h
    exact ⟨fun _ ha _ hb => (h _ ha _ hb).1,fun _ ha _ hb => (h _ ha _ hb).2⟩
  · intro h A ha B hb
    exact ⟨h.supClosed ha hb,h.infClosed ha hb⟩

noncomputable def value (n : ℕ) :=
  sSup {k : ℕ | ∀ c : Finset (Fin n) → Bool, ∃ L : Finset (Finset (Fin n)),
    k ≤ L.card ∧ (∃ b : Bool, ∀ A ∈ L, c A = b) ∧
      (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L)}

theorem agrees (n : ℕ) : value n = f n := by
  unfold value f guaranteed
  apply congrArg sSup
  ext k
  constructor
  · intro hm c
    obtain ⟨L,hk,hb,hl⟩ := hm c
    exact ⟨L,hk,hb,(closed_iff L).mp hl⟩
  · intro hm c
    obtain ⟨L,hk,hb,hl⟩ := hm c
    exact ⟨L,hk,hb,(closed_iff L).mpr hl⟩

theorem zero : value 0 = 1 := by
  rw [agrees]
  have hu : f 0 ≤ 1 := by
    apply f_upper (fun _ => true)
    intro L _ _
    simpa using L.card_le_univ
  have hl := double_f 0
  omega

theorem rank_le {n k : ℕ} {w : ℕ → Bool} (hw : WordBound n w k)
    (L : Finset (Finset (Fin n))) (b : Bool)
    (hc : ∀ A ∈ L, w A.card = b)
    (hs : ∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L) : L.card ≤ k :=
  hw.rank L ⟨b,hc⟩ ((closed_iff L).mp hs)

end Explicit

end Erdos1183
