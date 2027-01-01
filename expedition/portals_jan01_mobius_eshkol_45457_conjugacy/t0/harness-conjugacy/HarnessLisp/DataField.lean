import HarnessLisp.DataFlow
import HarnessLisp.RichLive

/-! A software artifact carries the parameter as a quoted subtree.
    It packages the initial snapshot and argument for a data computation,
    then commits the returned snapshot only for a well-formed result. -/
namespace HarnessLisp.DataField
open RichTree RichTree.X DataFlow

private theorem left_room (a b : X) : sizeOf a ≤ sizeOf (cell a b) :=
  Nat.le_trans (Nat.le_add_left _ 1) (Nat.le_add_right _ (sizeOf b))

private theorem right_room (a b : X) : sizeOf b ≤ sizeOf (cell a b) :=
  Nat.le_add_left _ (1 + sizeOf a)

def field : Field where
  pack k p := seq (fork (lit p) (fork peek keep)) k
  payload z := r (l (r (l (r z))))
  extract _ _ := rfl
  room k p := by
    apply Nat.le_trans _ (right_room _ _)
    apply Nat.le_trans _ (left_room _ _)
    apply Nat.le_trans _ (right_room _ _)
    apply Nat.le_trans _ (left_room _ _)
    exact right_room _ _
  make := .pair (.lit (num 7)) (.pair
    (.pair (.lit (num 8)) (.pair (.pair (.lit (num 6)) .snd) (.lit (fork peek keep)))) .fst)
  get := .comp (.comp (.comp (.comp .snd .fst) .snd) .fst) .snd

private theorem prepare (s p x : X) :
    T.run s (fork (lit p) (fork peek keep)) x (cell p (cell s x)) s :=
  Use.fork (p := lit p) (q := fork peek keep) Use.lit
    (Use.fork (p := peek) (q := keep) Use.peek Use.keep)

private def commit := seq (fork left (seq right save)) left

private theorem commit_pair (s y t : X) : T.run s commit (cell y t) y t :=
  Use.seq (p := fork left (seq right save)) (q := left)
    (Use.fork (p := left) (q := seq right save) Use.left
      (Use.seq (p := right) (q := save) Use.right Use.save)) Use.left

private theorem commit_exact {s x y t : X} (h : T.run s commit x y t) : x = cell y t := by
  cases x with
  | nil =>
    obtain ⟨_,_,k,_⟩ := (RichLive.serial _ _ _ _ _ _).mp h
    change Use _ (.fork left (seq right save)) _ _ _ at k
    cases k with
    | fork f _ =>
      change Use _ .left nil _ _ at f
      cases f
  | cell a b =>
    obtain ⟨rfl,rfl⟩ := T.det h (commit_pair s a b)
    rfl

theorem specialize {F : X → X → Prop} {c : X}
    (g : ∀ s x y u : X, T.run s c x y u ↔ F x y ∧ u = s) :
    ∃ k, ∀ s p x y t : X, T.run s (field.pack k p) x y t ↔ Action F p s x y t := by
  refine ⟨seq c commit,?_⟩
  intro s p x y t
  change T.run s (seq (fork (lit p) (fork peek keep)) (seq c commit)) x y t ↔ _
  refine Iff.trans (RichLive.serial ..) ?_
  constructor
  · rintro ⟨_,_,prep,h⟩
    obtain ⟨rfl,rfl⟩ := T.det prep (prepare s p x)
    obtain ⟨_,_,call,finish⟩ := (RichLive.serial _ _ _ _ _ _).mp h
    rw [commit_exact finish] at call
    exact ((g _ _ _ _).mp call).1
  · intro h
    exact ⟨_,_,prepare s p x,(RichLive.serial _ _ _ _ _ _).mpr
      ⟨_,_,(g _ _ _ _).mpr ⟨h,rfl⟩,commit_pair s y t⟩⟩

end HarnessLisp.DataField
