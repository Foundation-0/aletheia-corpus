import HarnessLisp.TreeBasic

/-! Compare two tree sizes using only ordinary data operations. Each
    step visits one node of each tree until a pending stack is empty.
    Bounded sizes also give a finite list containing every possible tree. -/
namespace HarnessLisp.TreeBound
open RichTree RichTree.X DataFlow

/- Lean's generated SizeOf instance has no executable code. Give the
   compiler a verified structural recursion locally for this module. -/
private def count : X → Nat
  | nil => 1
  | cell a b => 1 + count a + count b

private def nativeSize : SizeOf X := ⟨count⟩

@[local csimp] private theorem size_native : X._sizeOf_inst = nativeSize := by
  suffices h : (fun x : X => sizeOf x) = count from congrArg SizeOf.mk h
  funext x
  induction x with
  | nil => rfl
  | cell a b i j => simp only [count,X.cell.sizeOf_spec,i,j]

def bigger (z : X) : X :=
  if sizeOf (l z) < sizeOf (r z) then nil else cell nil nil

/-- The stack is a list of trees. Its spine does not count as work. -/
private def weight : X → Nat
  | nil => 0
  | cell x xs => sizeOf x + weight xs

private def visit (s : X) : X :=
  if l s = nil then r s else cell (l (l s)) (cell (r (l s)) (r s))

private theorem visit_total : Total visit :=
  .test .fst (.lit nil) .snd
    (.pair (.comp .fst .fst) (.pair (.comp .fst .snd) .snd))

private theorem shrink (x xs : X) :
    weight (cell x xs) = weight (visit (cell x xs)) + 1 := by
  cases x <;> simp [visit,weight,l,r] <;> omega

private def next (z : X) : X :=
  if l z = nil then cell nil (if r z = nil then cell nil nil else nil)
  else if r z = nil then cell nil (cell nil nil)
  else cell (cell nil nil) (cell (visit (l z)) (visit (r z)))

private theorem next_total : Total next :=
  .test .fst (.lit nil)
    (.pair (.lit nil) (.test .snd (.lit nil) (.lit (cell nil nil)) (.lit nil)))
    (.test .snd (.lit nil) (.lit (cell nil (cell nil nil)))
      (.pair (.lit (cell nil nil)) (.pair (.comp .fst visit_total) (.comp .snd visit_total))))

private def answer (z : X) : X :=
  if weight (l z) < weight (r z) then nil else cell nil nil

private theorem finish (z : X) : Trace next z (answer z) := by
  cases hx : l z with
  | nil =>
    apply Trace.done
    cases hy : r z with
    | nil => simp [next,answer,hx,hy]
    | cell y ys => simp [next,answer,hx,hy,shrink y ys,show weight nil = 0 from rfl]
  | cell x xs =>
    cases hy : r z with
    | nil =>
      apply Trace.done
      simp [next,answer,hx,hy,show weight nil = 0 from rfl]
    | cell y ys =>
      let t := cell (visit (cell x xs)) (visit (cell y ys))
      have e : answer z = answer t := by
        rw [answer,answer,hx,hy,shrink x xs,shrink y ys]
        simp only [t,l,r,Nat.add_lt_add_iff_right]
      rw [e]
      exact Trace.more (a := nil) (b := nil) (by simp [next,hx,hy,t]) (finish t)
termination_by weight (l z)
decreasing_by
  rw [hx,shrink x xs]
  exact Nat.lt_succ_self _

theorem bigger_total : Total bigger := by
  have start : Total (fun z => cell (cell (l z) nil) (cell (r z) nil)) :=
    .pair (.pair .fst (.lit nil)) (.pair .snd (.lit nil))
  have run : Total answer := .loop next_total finish
  exact Total.comp (f := fun z => cell (cell (l z) nil) (cell (r z) nil)) (g := answer)
    start run

private def bounded : Nat → List X
  | 0 => []
  | n + 1 =>
    let xs := bounded n
    nil :: xs.flatMap (fun x => xs.map (fun y => cell x y))

private theorem contains (n : Nat) (x : X) (h : sizeOf x ≤ n) : x ∈ bounded n := by
  induction n generalizing x with
  | zero =>
    have pos : 0 < sizeOf x := by
      cases x with
      | nil => exact Nat.zero_lt_one
      | cell a b => exact Nat.lt_add_right (sizeOf b) (Nat.lt_add_right (sizeOf a) Nat.zero_lt_one)
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le pos h))
  | succ n ih =>
    cases x with
    | nil => exact List.mem_cons_self
    | cell a b =>
      have small {z} (p : sizeOf z < sizeOf (cell a b)) :=
        ih z (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le p h))
      have ha := small (z := a) (Nat.lt_add_right (sizeOf b) (Nat.lt_add_of_pos_left Nat.zero_lt_one))
      have hb := small (z := b) (Nat.lt_add_of_pos_left (Nat.lt_add_right (sizeOf a) Nat.zero_lt_one))
      exact List.mem_cons_of_mem _ (List.mem_flatMap_of_mem ha (List.mem_map_of_mem hb))

/-- An injective sequence escapes any finite list beyond any given index. -/
private theorem escape (f : Nat → X) (h : Function.Injective f) (xs : List X) (n : Nat) :
    ∃ i, n ≤ i ∧ f i ∉ xs := by
  induction xs generalizing n with
  | nil => exact ⟨n,Nat.le_refl _,List.not_mem_nil⟩
  | cons x xs ih =>
    obtain ⟨i,lo,out⟩ := ih n
    by_cases e : f i = x
    · obtain ⟨j,hi,miss⟩ := ih (i + 1)
      have ne : f j ≠ x := fun k => Nat.ne_of_gt hi (h (k.trans e.symm))
      exact ⟨j,Nat.le_trans lo (Nat.le_of_lt hi),by simp [ne,miss]⟩
    · exact ⟨i,lo,by simp [e,out]⟩

theorem unbounded (f : Nat → X) (h : Function.Injective f) (n : Nat) :
    ∃ i, n < sizeOf (f i) := by
  obtain ⟨i,_,out⟩ := escape f h (bounded n) 0
  exact ⟨i,Nat.lt_of_not_ge (fun k => out (contains n _ k))⟩

end HarnessLisp.TreeBound
