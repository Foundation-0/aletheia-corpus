import Erdos1183.Representation
import Erdos1183.Lower

namespace Erdos1183

/-- The colouring depends on the cardinality of a set. Only ranks through n matter. -/
def RankBound (n : ℕ) (w : ℕ → Bool) (k : ℕ) : Prop :=
  ∀ 𝓕 : Finset (Finset (Fin n)), IsMonochromatic (fun A => w A.card) 𝓕 →
    IsSublattice (𝓕 : Set (Finset (Fin n))) → 𝓕.card ≤ k

/-- Allows all finite orders, positive integer weights, and every legal starting rank. -/
def WordBound (n : ℕ) (w : ℕ → Bool) (k : ℕ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α] (wt : α → ℕ) (offset : ℕ) (b : Bool),
    (∀ x, 0 < wt x) → offset + weight wt Finset.univ ≤ n →
    (∀ I : Finset α, IsIdeal I → w (offset + weight wt I) = b) →
    (ideals α).card ≤ k

open Representation in
theorem WordBound.rank {n k : ℕ} {w : ℕ → Bool} (hw : WordBound n w k) :
    RankBound n w k := by
  intro 𝓕 hm hc
  rcases 𝓕.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨b,hb⟩ := hm
  rw [← card_ideals hc ne]
  apply hw (Block 𝓕) (wt 𝓕) (common 𝓕).card b (wt_pos 𝓕) (capacity 𝓕)
  intro I hi
  obtain ⟨A,hA,rfl⟩ := realize hc ne hi
  rw [← card_decode, decode_trace 𝓕 hA]
  exact hb A hA

theorem WordBound.upper {n k : ℕ} {w : ℕ → Bool} (hw : WordBound n w k) :
    f n ≤ k := f_upper (fun A => w A.card) hw.rank

/-- The one uniform constant for all word lengths is essential. -/
def LinearWords : Prop := ∃ C : ℕ, ∀ n : ℕ, ∃ w : ℕ → Bool, WordBound n w (C * (n+1))

theorem linear_of_words (h : LinearWords) : ∃ C : ℕ, ∀ n, f n ≤ C * (n+1) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n => ?_⟩
  obtain ⟨w,hw⟩ := hC n
  exact hw.upper

end Erdos1183
