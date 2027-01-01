import HarnessLisp.TreeBasic

/-! An enumeration of all finite trees by a single data transition.
    Nonempty trees are ordered by diagonals of their children's indices. -/
namespace HarnessLisp.TreeOrder
open RichTree RichTree.X DataFlow Flow

/-- Compute both neighbours together by structural recursion.
    The predecessor of the starting point is taken to be itself. -/
private def neighbours : X → X × X
  | nil => (cell nil nil,nil)
  | cell a b =>
    let u := neighbours a
    let v := neighbours b
    let forward := match b with
      | nil => cell nil u.1
      | cell _ _ => cell u.1 v.2
    let backward := match a,b with
      | nil,nil => nil
      | nil,cell _ _ => cell v.2 nil
      | cell _ _,_ => cell u.2 v.1
    (forward,backward)

def next (x : X) := (neighbours x).1
def prev (x : X) := (neighbours x).2

@[simp] theorem next_nil : next nil = cell nil nil := rfl
@[simp] theorem next_end (a : X) : next (cell a nil) = cell nil (next a) := rfl
@[simp] theorem next_move (a b c : X) :
    next (cell a (cell b c)) = cell (next a) (prev (cell b c)) := rfl

@[simp] theorem prev_nil : prev nil = nil := rfl
@[simp] theorem prev_start : prev (cell nil nil) = nil := rfl
@[simp] theorem prev_begin (a b : X) :
    prev (cell nil (cell a b)) = cell (prev (cell a b)) nil := rfl
@[simp] theorem prev_move (a b c : X) :
    prev (cell (cell a b) c) = cell (prev (cell a b)) (next c) := rfl

theorem next_cell (x : X) : ∃ a b, next x = cell a b := by
  cases x with
  | nil => exact ⟨_,_,rfl⟩
  | cell a b => cases b <;> exact ⟨_,_,rfl⟩

private theorem inverse (x : X) : prev (next x) = x ∧ (x ≠ nil → next (prev x) = x) := by
  induction x with
  | nil => exact ⟨rfl,fun h => (h rfl).elim⟩
  | cell a b i j =>
    constructor
    · obtain ⟨u,v,e⟩ := next_cell a
      cases b with
      | nil => rw [next_end,e,prev_begin,← e,i.1]
      | cell b c => rw [next_move,e,prev_move,← e,i.1,j.2 (by intro h; cases h)]
    · intro _
      cases a with
      | nil =>
        cases b with
        | nil => rfl
        | cell b c => rw [prev_begin,next_end,j.2 (by intro h; cases h)]
      | cell a d =>
        obtain ⟨u,v,e⟩ := next_cell b
        rw [prev_move,e,next_move,← e,j.1,i.2 (by intro h; cases h)]

@[simp] theorem prev_next (x : X) : prev (next x) = x := (inverse x).1

theorem next_prev (x : X) (h : x ≠ nil) : next (prev x) = x := (inverse x).2 h

def enum : Nat → X
  | 0 => nil
  | n+1 => next (enum n)

@[simp] theorem enum_zero : enum 0 = nil := rfl
@[simp] theorem enum_succ (n : Nat) : enum (n+1) = next (enum n) := rfl

private theorem advance (a b : X) :
    next (cell a (next b)) = cell (next a) b := by
  obtain ⟨u,v,e⟩ := next_cell b
  rw [e,next_move,← e,prev_next]

/-- The point (0,n) is followed by all (i,j) with i+j=n. -/
private theorem diagonal (n : Nat) :
    ∀ i j, i + j = n → ∃ k, enum k = cell (enum i) (enum j) := by
  induction n with
  | zero =>
    intro i j h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    exact ⟨1,rfl⟩
  | succ n ih =>
    intro i
    induction i with
    | zero =>
      intro j h
      have e : j = n+1 := by omega
      subst j
      obtain ⟨k,a⟩ := ih n 0 (Nat.add_zero _)
      exact ⟨k+1,by rw [enum_succ,a,enum_zero,next_end,enum_succ]⟩
    | succ i rec =>
      intro j h
      obtain ⟨k,a⟩ := rec (j+1) (by omega)
      exact ⟨k+1,by rw [enum_succ,a,enum_succ,advance,enum_succ]⟩

theorem covers (x : X) : ∃ n, enum n = x := by
  induction x with
  | nil => exact ⟨0,rfl⟩
  | cell a b l r =>
    obtain ⟨i,rfl⟩ := l
    obtain ⟨j,rfl⟩ := r
    exact diagonal (i+j) i j rfl

theorem injective : Function.Injective enum := by
  intro i
  induction i with
  | zero =>
    intro j e
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨u,v,h⟩ := next_cell (enum j)
      rw [enum_succ,h] at e
      cases e
  | succ i ih =>
    intro j e
    cases j with
    | zero =>
      obtain ⟨u,v,h⟩ := next_cell (enum i)
      rw [enum_succ,h] at e
      cases e
    | succ j =>
      have k := congrArg prev e
      rw [enum_succ,enum_succ,prev_next,prev_next] at k
      exact congrArg Nat.succ (ih k)

/-- The circuit returns the successor on the left and the predecessor
    on the right. Recursive calls operate on strict subtrees. -/
private def circuit : C :=
  let a := C.thenDo .fst .recur
  let b := C.thenDo .snd .recur
  let forward := C.choose .snd
    (.pair (.lit nil) (.thenDo a .fst))
    (.pair (.thenDo a .fst) (.thenDo b .snd))
  let backward := C.choose .fst
    (.choose .snd (.lit nil) (.pair (.thenDo b .snd) (.lit nil)))
    (.pair (.thenDo a .snd) (.thenDo b .fst))
  .branch (.lit (cell (cell nil nil) nil)) (.pair forward backward)

private theorem circuit_ok (x : X) :
    Step circuit circuit x (cell (next x) (prev x)) := by
  induction x with
  | nil => exact .yes .lit
  | cell a b i j =>
    have qa : Step circuit (.thenDo .fst .recur) (cell a b) (cell (next a) (prev a)) :=
      .thenDo .fst (.recur i)
    have qb : Step circuit (.thenDo .snd .recur) (cell a b) (cell (next b) (prev b)) :=
      .thenDo .snd (.recur j)
    refine .no (.pair ?_ ?_)
    · cases b with
      | nil => exact .chooseNil .snd (.pair .lit (.thenDo qa .fst))
      | cell => exact .chooseCell .snd (.pair (.thenDo qa .fst) (.thenDo qb .snd))
    · cases a with
      | nil =>
        cases b with
        | nil => exact .chooseNil .fst (.chooseNil .snd .lit)
        | cell => exact .chooseNil .fst (.chooseCell .snd (.pair (.thenDo qb .snd) .lit))
      | cell => exact .chooseCell .fst (.pair (.thenDo qa .snd) (.thenDo qb .fst))

private theorem both : Total (fun x => cell (next x) (prev x)) :=
  TreeBasic.of_circuit circuit circuit_ok

theorem step : Total next := by
  exact (Total.comp (f := fun x => cell (next x) (prev x)) (g := l) both Total.fst)

theorem previous : Total prev := by
  exact (Total.comp (f := fun x => cell (next x) (prev x)) (g := r) both Total.snd)

end HarnessLisp.TreeOrder
