import HarnessLisp.Unary
import HarnessLisp.TreeSeek

/-! The tree-calculus analogue of the hypothesis used in the reduction.
    The statement asks only for a computable forward permutation. -/
namespace HarnessLisp.Unary
open DataFlow RichTree RichTree.X TreeOrder TreeSeek

def Theorem30 : Prop :=
  ∀ {U V : Graph}, Godel U → Godel V →
    ∃ f : X → X, Total f ∧ Function.Injective f ∧ (∀ y, ∃ x, f x = y) ∧
      ∀ p x y, U p x y ↔ V (f p) (f x) (f y)

/-- Each x is the left component of arbitrarily late enumeration entries. -/
private theorem often_left (x : X) (i : Nat) : ∃ j, i ≤ j ∧ l (enum j) = x := by
  have large (n : Nat) : ∃ y : X, ∀ k, k < n → sizeOf (enum k) < sizeOf y := by
    induction n with
    | zero => exact ⟨nil, by intros; omega⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨cell (enum n) y, ?_⟩
      intro k h
      rw [X.cell.sizeOf_spec]
      by_cases e : k = n
      · subst k; omega
      · have := hy k (by omega)
        omega
  obtain ⟨y, hy⟩ := large i
  obtain ⟨j, e⟩ := covers (cell x y)
  refine ⟨j, ?_, by rw [e]; rfl⟩
  apply Nat.le_of_not_lt
  intro lt
  have := hy j lt
  rw [e, X.cell.sizeOf_spec] at this
  omega

/-- Find a preimage by search. Totality follows from surjectivity. -/
theorem Theorem30.witness (vs : Theorem30) {U V : Graph} (u : Godel U) (v : Godel V) :
    Nonempty (Renaming U V) := by
  obtain ⟨f, tf, inj, onto, calls⟩ := vs u v
  let test := fun z => if f (l (r z)) = l z then nil else cell nil nil
  have tt : Total test := .test ((Total.snd.comp .fst).comp tf) .fst (.lit nil) (.lit (cell nil nil))
  have often : Often test := by
    intro y i
    obtain ⟨x, eq⟩ := onto y
    obtain ⟨j, ge, left⟩ := often_left x i
    refine ⟨j, ge, ?_⟩
    change (if f (l (enum j)) = y then nil else cell nil nil) = nil
    rw [left, eq, if_pos rfl]
  obtain ⟨g, tg, search⟩ := seek test tt often
  have right (y : X) : f (l (g y)) = y := by
    obtain ⟨_, _, yes, _⟩ := search y
    change (if f (l (g y)) = y then nil else cell nil nil) = nil at yes
    split at yes
    · assumption
    · cases yes
  exact ⟨⟨f, _, tf, tg.comp .fst, fun x => inj (right (f x)), right, calls⟩⟩

end HarnessLisp.Unary
