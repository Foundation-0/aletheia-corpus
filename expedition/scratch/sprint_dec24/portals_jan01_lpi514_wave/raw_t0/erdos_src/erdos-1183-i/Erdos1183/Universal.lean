import Erdos1183.Solution
import Erdos1183.UniformTree

/-! The same infinite colouring of the ranks suffices in every dimension.
This strengthens the finite-choice assertion used to answer 1183(i). -/
namespace Erdos1183

/-- A single word with the ideal bound for every dimension and offset. -/
theorem universal_words : UniversalWords := by
  obtain ⟨F⟩ := Tree.Dyadic.profile_exists 64
  obtain ⟨A,C,h⟩ := World.calibrate F le_rfl (D := 4*F.c+20) le_rfl
  have he := World.uniform_mixed (World.ready_for_trials h)
  obtain ⟨L,hl⟩ := World.certified_words_of_price h.legal he
  exact Tree.one_word (H := 2*2) (K := (2:ℝ)^L+1) (by norm_num) (by positivity) hl

/-- One colouring by cardinality and one constant, chosen before the dimension. -/
theorem one_rank_colouring :
    ∃ (C : ℕ) (w : ℕ → Bool), ∀ (n : ℕ) (L : Finset (Finset (Fin n))) (b : Bool),
      (∀ A ∈ L, w A.card = b) →
      (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L) → L.card ≤ C*(n+1) := by
  obtain ⟨C,w,hw⟩ := universal_words
  exact ⟨C,w,fun n => Explicit.rank_le (hw n)⟩

end Erdos1183
