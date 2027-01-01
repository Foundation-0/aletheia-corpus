import HarnessLisp.Relay
import HarnessLisp.PointTest
import HarnessLisp.TreeOrder

/-! In a synchronous product every success domain at a fixed snapshot
    is rectangular. Any universal reading must therefore ignore one
    entire coordinate. Only the finite tag can recover that coordinate. -/
namespace HarnessLisp.Relay
open Unmarked RichTree RichTree.X PointTest

private def compareWith : X → Flow.C
  | nil => .branch (.lit nil) (.lit (cell nil nil))
  | cell a b => .branch (.lit (cell nil nil))
      (.choose (.thenDo .fst (compareWith a)) (.thenDo .snd (compareWith b))
        (.lit (cell nil nil)))

private theorem compare_ok (c : Flow.C) (a x : X) :
    Flow.Step c (compareWith a) x (if x = a then nil else cell nil nil) := by
  induction a generalizing x with
  | nil =>
    cases x with
    | nil => exact .yes .lit
    | cell => exact .no .lit
  | cell a b l r =>
    cases x with
    | nil => exact .yes .lit
    | cell u v =>
      apply Flow.Step.no
      have test := l u
      by_cases e : u = a
      · rw [if_pos e] at test
        refine .chooseNil (.thenDo .fst test) (.thenDo .snd ?_)
        simpa only [X.cell.injEq, e, true_and] using r v
      · rw [if_neg e] at test
        rw [if_neg (fun q => e (X.cell.inj q).1)]
        exact .chooseCell (.thenDo .fst test) .lit

/-- A finite circuit rejects precisely the given tree. -/
private theorem test (a : X) :
    ∃ b : Flow.C, ∀ x, (∃ y, Flow.Step b b x y) ↔ x ≠ a := by
  let b := Flow.C.choose (compareWith a) .stop .copy
  refine ⟨b, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, h⟩ rfl
    have eq := compare_ok b x x
    rw [if_pos rfl] at eq
    unfold b at h
    cases h with
    | chooseNil _ bad => cases bad
    | chooseCell hit _ => cases FlowEqual.det hit eq
  · intro ne
    have hit := compare_ok b a x
    rw [if_neg ne] at hit
    exact ⟨x, .chooseCell hit .copy⟩

variable {A B : System} {d : (sync A B).X → X}

private theorem corner (h : Reads (sync A B) d) (a a' : A.X) (b b' : B.X) :
    d (a,b) = d (a,b') ∨ d (a,b) = d (a',b) := by
  obtain ⟨c, reject⟩ := test (d (a,b))
  obtain ⟨p, law⟩ := h.2 c
  have hit (x) : (sync A B).Succeeds (sync A B).start p x ↔ d x ≠ d (a,b) := by
    rw [← reject]
    constructor
    · rintro ⟨y, t, run⟩
      exact ⟨d y, (law _ _ _).mpr ⟨y, t, run, rfl⟩⟩
    · rintro ⟨_, accepted⟩
      obtain ⟨y, t, run, _⟩ := (law (sync A B).start _ _).mp accepted
      exact ⟨y, t, run⟩
  by_cases e : d (a,b) = d (a,b')
  · exact .inl e
  right
  apply Classical.byContradiction
  intro ne
  obtain ⟨y, t, l, _⟩ := (hit (a,b')).mpr (Ne.symm e)
  obtain ⟨z, u, _, r⟩ := (hit (a',b)).mpr (Ne.symm ne)
  exact (hit (a,b)).mp ⟨(y.1,z.2), (t.1,u.2), l, r⟩ rfl

/-- Every universal reading of a synchronous product factors through
    a coordinate projection. The reading need not be computable. -/
theorem one_coordinate (h : Reads (sync A B) d) :
    (∀ (a : A.X) (b b' : B.X), d (a,b) = d (a,b')) ∨
    (∀ (b : B.X) (a a' : A.X), d (a,b) = d (a',b)) := by
  by_cases rows : ∀ (a : A.X) (b b' : B.X), d (a,b) = d (a,b')
  · exact .inl rows
  right
  obtain ⟨a, row⟩ := Classical.not_forall.mp rows
  obtain ⟨u, diff⟩ := Classical.not_forall.mp row
  obtain ⟨v, ne⟩ := Classical.not_forall.mp diff
  intro b x y
  have same (i : A.X) : d (a,b) = d (i,b) := by
    rcases corner h a i b u with e | e
    · rcases corner h a i b v with f | f
      · exact (ne (e.symm.trans f)).elim
      · exact f
    · exact e
  exact (same x).symm.trans (same y)

/-- Each tag recovers at most one number, so the union of their
    domains has a strict upper bound. -/
private theorem escape {k} (p : Fin k → Nat → Prop)
    (single : ∀ i n m, p i n → p i m → n = m) :
    ∃ u, ∀ n, u ≤ n → ∀ i, ¬ p i n := by
  induction k with
  | zero => exact ⟨0, fun _ _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨u, bound⟩ := ih (fun i => p i.succ) (fun i => single i.succ)
    have first : ∃ v, ∀ n, v ≤ n → ¬ p 0 n := by
      by_cases hit : ∃ n, p 0 n
      · obtain ⟨m, h⟩ := hit
        refine ⟨m+1, fun n hn a => ?_⟩
        have := single 0 m n h a
        omega
      · exact ⟨0, fun n _ h => hit ⟨n, h⟩⟩
    obtain ⟨v, small⟩ := first
    refine ⟨max u v, fun n hn i => ?_⟩
    cases i using Fin.cases with
    | zero => exact small n (by omega)
    | succ i => exact bound n (by omega) i

private theorem missing (M : System) (a : Nat → M.X) (inj : Function.Injective a)
    {k} (recv : Fin k → M.X) :
    ∃ n, ∀ i t, ¬ M.run M.start (recv i) (a 0) (a n) t := by
  obtain ⟨u, bound⟩ := escape (fun i n => ∃ t, M.run M.start (recv i) (a 0) (a n) t)
    (by
      rintro _ _ _ ⟨_, f⟩ ⟨_, g⟩
      exact inj (M.det f g).1)
  exact ⟨u, fun i t h => bound u (Nat.le_refl _) i ⟨t, h⟩⟩

/-- A finite tag cannot recover an unbounded coordinate from a channel
    that may substitute any representative of the same datum. -/
theorem no_product (A B : System) (l : ∃ a : Nat → A.X, Function.Injective a)
    (r : ∃ b : Nat → B.X, Function.Injective b)
    {d : (sync A B).X → X} {k : Nat} (h : Reads (sync A B) d) :
    ¬ Routes (sync A B) d k := by
  rintro ⟨_, recv, law⟩
  obtain ⟨a, ha⟩ := l
  obtain ⟨b, hb⟩ := r
  rcases one_coordinate h with left | right
  · obtain ⟨n, miss⟩ := missing B b hb (fun i => (recv i).2)
    obtain ⟨i, y, _, _, restore⟩ := law (sync A B).start (a 0, b n)
    exact miss i B.start (restore (sync A B).start (y.1, b 0) (left y.1 (b 0) y.2)).2
  · obtain ⟨n, miss⟩ := missing A a ha (fun i => (recv i).1)
    obtain ⟨i, y, _, _, restore⟩ := law (sync A B).start (a n, b 0)
    exact miss i A.start (restore (sync A B).start (a 0, y.2) (right y.2 (a 0) y.1)).1

theorem no_pair {d : Product.D.X → X} {k : Nat} (h : Reads Product.D d) :
    ¬ Routes Product.D d k :=
  no_product T T ⟨TreeOrder.enum, TreeOrder.injective⟩
    ⟨TreeOrder.enum, TreeOrder.injective⟩ h

end HarnessLisp.Relay
