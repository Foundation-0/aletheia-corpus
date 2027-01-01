import Erdos1183.Universal

/-!
A direct reading of Erdős–Ulam 1183(i).

The first statement uses only natural numbers, finite sets, two colours and
the displayed closure condition. The second proves that the supremum of
guaranteed sizes is exactly the minimum of the attained maxima. Neither
result is needed for the construction in Erdos1183.
-/
namespace EndpointReview
open Erdos1183

/-- In every dimension, every colouring gives the chain lower bound,
and a single colouring by cardinality gives the matching upper order. -/
theorem resolution :
    ∃ (C : ℕ) (w : ℕ → Bool), 0 < C ∧ ∀ n : ℕ,
      (∀ χ : Finset (Fin n) → Bool,
        ∃ L : Finset (Finset (Fin n)), n + 1 ≤ 2 * L.card ∧
          (∃ b : Bool, ∀ A ∈ L, χ A = b) ∧
          (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L)) ∧
      (∀ L : Finset (Finset (Fin n)),
        (∃ b : Bool, ∀ A ∈ L, w A.card = b) →
        (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L) →
        L.card ≤ C * (n + 1)) := by
  obtain ⟨C,w,h⟩ := one_rank_colouring
  refine ⟨C,w,?_,fun n => ⟨?_,?_⟩⟩
  · have h₀ := h 0 {∅} (w 0) (by simp) (by simp)
    have hp : 1 ≤ C := by simpa using h₀
    exact Nat.lt_of_succ_le hp
  · intro χ
    obtain ⟨L,hl,hm,hc⟩ := f_mem n χ
    exact ⟨L,(double_f n).trans (Nat.mul_le_mul_left 2 hl),hm,(Explicit.closed_iff L).mpr hc⟩
  · rintro L ⟨b,hm⟩ hc
    exact h n L b hm hc

/-- Both extrema in the minimum-of-maxima interpretation are attained,
including at n = 0. Here the two closure operations are literal. -/
theorem minimax (n : ℕ) :
    IsLeast {m : ℕ | ∃ χ : Finset (Fin n) → Bool,
      IsGreatest {k : ℕ | ∃ L : Finset (Finset (Fin n)), L.card = k ∧
        (∃ b : Bool, ∀ A ∈ L, χ A = b) ∧
        (∀ A ∈ L, ∀ B ∈ L, A ∪ B ∈ L ∧ A ∩ B ∈ L)} m} (f n) := by
  have upper : ∃ χ : Finset (Fin n) → Bool,
      ∀ L : Finset (Finset (Fin n)), IsMonochromatic χ L →
        IsSublattice (L : Set (Finset (Fin n))) → L.card ≤ f n := by
    by_contra bad
    have hs : f n + 1 ∈ guaranteed n := by
      intro χ
      by_contra fail
      refine bad ⟨χ,fun L hm hc => ?_⟩
      exact Nat.le_of_not_gt (fun hl => fail ⟨L,hl,hm,hc⟩)
    exact (Nat.not_succ_le_self _) (f_lower hs)
  obtain ⟨χ,hu⟩ := upper
  refine ⟨⟨χ,?_,?_⟩,?_⟩
  · obtain ⟨L,hL,hm,hc⟩ := f_mem n χ
    exact ⟨L,le_antisymm (hu L hm hc) hL,hm,(Explicit.closed_iff L).mpr hc⟩
  · rintro k ⟨L,rfl,hm,hc⟩
    exact hu L hm ((Explicit.closed_iff L).mp hc)
  · rintro m ⟨c,_,hmax⟩
    obtain ⟨L,hL,hm,hc⟩ := f_mem n c
    exact hL.trans (hmax ⟨L,rfl,hm,(Explicit.closed_iff L).mpr hc⟩)

#print axioms resolution
#print axioms minimax

end EndpointReview
