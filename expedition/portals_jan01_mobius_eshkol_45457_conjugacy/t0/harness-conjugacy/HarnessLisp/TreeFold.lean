import HarnessLisp.TreeOrder

/-! Iteration over the enumeration by one total data loop. A state
    contains (remaining, (cursor, accumulator)). Each step moves the
    first field backwards and the cursor forwards by one. -/
namespace HarnessLisp.TreeFold
open RichTree RichTree.X DataFlow TreeOrder

private def advance (f : X → X → X) (z : X) : X :=
  if l z = nil then cell nil (r (r z)) else
    cell (cell nil nil)
      (cell (prev (l z)) (cell (next (l (r z))) (f (next (l (r z))) (r (r z)))))

private theorem advance_total {f : X → X → X} (h : Total (fun z => f (l z) (r z))) :
    Total (advance f) := by
  have rem := Total.comp Total.fst previous
  have cur := Total.comp (Total.comp Total.snd Total.fst) step
  have acc := Total.comp Total.snd Total.snd
  have update := Total.comp (Total.pair cur acc) h
  exact Total.test Total.fst (Total.lit nil) (Total.pair (Total.lit nil) acc)
    (Total.pair (Total.lit (cell nil nil)) (Total.pair rem (Total.pair cur update)))

private def go (f : X → X → X) : Nat → X → X → X
  | 0, _, a => a
  | n+1, x, a => go f n (next x) (f (next x) a)

private theorem go_succ (f : X → X → X) (n i : Nat) (a : X) :
    go f (n+1) (enum i) a =
      f (enum (i+n+1)) (go f n (enum i) a) := by
  induction n generalizing i a with
  | zero => rfl
  | succ n ih =>
    rw [show i + (n+1) = i+1+n by omega]
    exact ih (i+1) (f (next (enum i)) a)

/-- Arbitrary inputs are allowed. The argument only requires the
    number of remaining steps, regardless of the cursor or accumulator. -/
private theorem go_trace (f : X → X → X) (n : Nat) (z : X) (e : l z = enum n) :
    Trace (advance f) z (go f n (l (r z)) (r (r z))) := by
  induction n generalizing z with
  | zero =>
    apply Trace.done
    rw [advance,e,enum_zero,if_pos rfl,go]
  | succ n ih =>
    have ne : l z ≠ nil := by
      obtain ⟨u,v,w⟩ := next_cell (enum n)
      rw [e,enum_succ,w]
      intro h
      cases h
    rw [go]
    refine Trace.more (a := nil) (b := nil)
      (t := cell (enum n) (cell (next (l (r z))) (f (next (l (r z))) (r (r z))))) ?_ ?_
    · rw [advance,if_neg ne,e,enum_succ,prev_next]
    · exact ih _ rfl

/-- The index witnesses termination in the proof. The transition
    itself operates on trees and calls only total data transformations. -/
private noncomputable def index (x : X) := Classical.choose (covers x)

private theorem index_enum (n : Nat) : index (enum n) = n :=
  injective (Classical.choose_spec (covers (enum n)))

theorem fold {f : X → X → X} (h : Total (fun z => f (l z) (r z))) :
    ∃ table : X → X, Total table ∧ table nil = f nil nil ∧
      ∀ x, table (next x) = f (next x) (table x) := by
  let loop (z : X) := go f (index (l z)) (l (r z)) (r (r z))
  have t : Total loop := by
    apply Total.loop (advance_total h)
    exact fun z => go_trace f _ z (Classical.choose_spec (covers (l z))).symm
  have seed := Total.pair Total.copy (Total.lit (cell nil (f nil nil)))
  refine ⟨fun x => go f (index x) nil (f nil nil),Total.comp seed t,?_,?_⟩
  · change go f (index (enum 0)) nil (f nil nil) = _
    rw [index_enum,go]
  · intro x
    obtain ⟨n,rfl⟩ := covers x
    change go f (index (enum (n+1))) nil (f nil nil) =
      f (enum (n+1)) (go f (index (enum n)) nil (f nil nil))
    rw [index_enum,index_enum]
    simpa only [Nat.zero_add,enum_zero] using go_succ f n 0 (f nil nil)

end HarnessLisp.TreeFold
