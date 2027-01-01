import HarnessLisp.RichTree

/-! The software reference can inspect its own growing image, invoke
    installed code and synthesize new code. Each witness is a tree
    interpreted by the same transition rules as any other program. -/
namespace HarnessLisp.RichLive
open RichTree RichTree.X

def log : X → List X
  | nil => []
  | cell a b => a :: log b

def atIndex : Nat → X
  | 0 => left
  | n + 1 => seq right (atIndex n)

def reader (i : Nat) := seq peek (atIndex i)
def push := seq nil (seq save left)
def build := fork (lit (num 7)) (fork (reader 0) keep)
def diag := app keep keep

theorem atIndex_ok {i : Nat} {x p : X} (h : (log x)[i]? = some p) (s : X) :
    T.run s (atIndex i) x p s := by
  induction i generalizing x with
  | zero =>
    cases x with
    | nil => simp [log] at h
    | cell a b =>
      simp [log] at h
      subst p
      exact Use.left
  | succ i ih =>
    cases x with
    | nil => simp [log] at h
    | cell a b =>
      have g : (log b)[i]? = some p := by simpa [log] using h
      exact Use.seq (p := right) (q := atIndex i) Use.right (ih g)

theorem reader_ok {i : Nat} {s p : X} (h : (log s)[i]? = some p) (x : X) :
    T.run s (reader i) x p s :=
  Use.seq (p := peek) (q := atIndex i) Use.peek (atIndex_ok h s)

theorem push_ok (s p : X) : T.run s push p p (cell p s) :=
  Use.seq (p := nil) (q := seq save left) Use.cons
    (Use.seq (p := save) (q := left) Use.save Use.left)

theorem serial (p q : X) : T.Serial p q (seq p q) := by
  intro s x z v
  change Use s (.seq p q) x z v ↔ _
  constructor
  · intro h
    cases h with | seq a b => exact ⟨_,_,a,b⟩
  · rintro ⟨_,_,a,b⟩
    exact Use.seq a b

theorem build_ok {s p : X} (h : (log s)[0]? = some p) (q : X) :
    T.run s build q (seq p q) s :=
  Use.fork (p := lit (num 7)) (q := fork (reader 0) keep) Use.lit
    (Use.fork (p := reader 0) (q := keep) (reader_ok h q) Use.keep)

/-- Both operands are evaluated on the original input, with the effects
    of the first computation visible to the second. -/
theorem apply_iff {s p q x a t b u : X}
    (l : T.run s p x a t) (r : T.run t q x b u) (y v : X) :
    T.run s (app p q) x y v ↔ T.run u a b y v := by
  change Use s (.app p q) x y v ↔ _
  constructor
  · intro h
    cases h with
    | app first second last =>
      obtain ⟨rfl,rfl⟩ := T.det l first
      obtain ⟨rfl,rfl⟩ := T.det r second
      exact last
  · exact fun h => Use.app l r h

theorem diag_iff (s p y u : X) : T.run s diag p y u ↔ T.run s p p y u :=
  apply_iff (p := keep) (q := keep) (a := p) (t := s) (x := p) (s := s)
    (b := p) (u := s) Use.keep Use.keep y u

def image : T.Image where
  log := log
  empty := rfl
  inspect i := ⟨reader i,fun _ _ h => reader_ok h⟩
  invoke i := by
    refine ⟨app (reader i) keep,?_⟩
    intro s p h x y u
    exact apply_iff (p := reader i) (q := keep) (a := p) (b := x)
      (s := s) (t := s) (u := s) (x := x) (reader_ok h x) Use.keep y u
  grow s p := ⟨push,p,cell p s,push_ok s p,rfl⟩

def strong : T.Strong where
  image := image
  install := ⟨push, fun s p => ⟨cell p s,push_ok s p,rfl⟩⟩
  build := ⟨build, fun _ p h q => ⟨seq p q,build_ok h q,serial p q⟩⟩
  execute := by
    refine ⟨app keep (reader 0),?_⟩
    intro s x h p y u
    exact apply_iff (p := keep) (q := reader 0) (a := p) (b := x)
      (s := s) (t := s) (u := s) (x := p) Use.keep (reader_ok h p) y u

theorem capable : T.Capable :=
  ⟨⟨nil⟩,⟨diag,diag_iff⟩,⟨image⟩,fun p q => ⟨seq p q,serial p q⟩⟩

private theorem descent {s o x y u} (h : Use s o x y u) :
    o = .app keep keep → x = diag → False := by
  induction h with
  | app l r _ _ _ ih =>
    intro e f
    cases e
    subst_vars
    obtain ⟨rfl,rfl⟩ := deterministic l Use.keep
    obtain ⟨rfl,rfl⟩ := deterministic r Use.keep
    exact ih rfl rfl
  | _ => intro e; cases e

/-- The diagonal on itself would require a strictly smaller finite
    derivation of the same execution. -/
theorem diverges (s : X) : ¬ T.Succeeds s diag diag := by
  rintro ⟨y,u,h⟩
  exact descent h rfl rfl

end HarnessLisp.RichLive
