import HarnessLisp.DataCompile
import HarnessLisp.FlowEval
import HarnessLisp.DataInternal

/-! Compile the effective graph of a serialized stateful evaluator to
    one circuit. This avoids using stateful conjugacy to establish the
    paper's completeness conditions for a new evaluator. -/
namespace HarnessLisp.DataInternal
open Flow FlowEval DataFlow RichTree RichTree.X

/-- A recursive input (z,nil) is disjoint from every external request
    (p,(s,x)). Only the recursive calls need a tag. -/
private def tagged : C → C
  | .pair p q => .pair (tagged p) (tagged q)
  | .thenDo p q => .thenDo (tagged p) (tagged q)
  | .branch p q => .branch (tagged p) (tagged q)
  | .choose t p q => .choose (tagged t) (tagged p) (tagged q)
  | .recur => .thenDo (.pair .copy (.lit nil)) .recur
  | c => c

private def circuit (p : X) : C :=
  .choose .snd (.thenDo .fst (tagged evaluator))
    (.thenDo (.pair (.lit p) (.pair (.lit nil) .copy)) (.thenDo (tagged evaluator) .fst))

private theorem embed (p : X) {c x y} (h : Step evaluator c x y) :
    Step (circuit p) (tagged c) x y := by
  induction h with
  | copy => exact .copy
  | lit => exact .lit
  | fst => exact .fst
  | snd => exact .snd
  | pair _ _ l r => exact .pair l r
  | thenDo _ _ l r => exact .thenDo l r
  | yes _ l => exact .yes l
  | no _ r => exact .no r
  | chooseNil _ _ t l => exact .chooseNil t l
  | chooseCell _ _ t r => exact .chooseCell t r
  | recur _ e =>
    exact .thenDo (.pair .copy .lit) (.recur (.chooseNil .snd (.thenDo .fst e)))

/-- Reflect each translated instruction. The second induction claim handles
    the three stages of a recursive call on a tagged input. -/
private theorem strip {p d x y} (h : Step (circuit p) d x y) :
    (∀ c, d = tagged c → Step evaluator c x y) ∧
    (d = .thenDo .fst (tagged evaluator) ∨ d = circuit p ∨ d = .recur →
      ∀ z, x = cell z nil → Step evaluator evaluator z y) := by
  induction h with
  | copy | lit | fst | snd =>
    constructor
    · intro c e
      cases c <;> cases e <;> constructor
    · simp [circuit]
  | pair _ _ f g =>
    constructor
    · intro c e
      cases c <;> cases e
      exact .pair (f.1 _ rfl) (g.1 _ rfl)
    · simp [circuit]
  | yes _ f =>
    constructor
    · intro c e
      cases c <;> cases e
      exact .yes (f.1 _ rfl)
    · simp [circuit]
  | no _ f =>
    constructor
    · intro c e
      cases c <;> cases e
      exact .no (f.1 _ rfl)
    · simp [circuit]
  | chooseNil _ _ t f =>
    constructor
    · intro c e
      cases c <;> cases e
      exact .chooseNil (t.1 _ rfl) (f.1 _ rfl)
    · rintro (e|e|e) <;> cases e
      exact f.2 (.inl rfl)
  | chooseCell test _ t f =>
    constructor
    · intro c e
      cases c <;> cases e
      exact .chooseCell (t.1 _ rfl) (f.1 _ rfl)
    · rintro (e|e|e) z rfl <;> cases e
      cases test
  | thenDo start _ f g =>
    constructor
    · intro c e
      cases c <;> cases e
      · exact .thenDo (f.1 _ rfl) (g.1 _ rfl)
      · cases start with | pair a b =>
        cases a
        cases b
        exact .recur (g.2 (.inr (.inr rfl)) _ rfl)
    · rintro (e|e|e) z rfl <;> cases e
      cases start
      exact g.1 _ rfl
  | recur _ f =>
    constructor
    · intro c e
      cases c <;> cases e
    · exact fun _ => f.2 (.inr (.inl rfl))

/-- Every effective serialized call graph has a single recursive circuit
    with exactly the required behavior on well-formed requests. -/
theorem computed_of_effective {R : Run} (e : DataFlow.Effective R) : Computed R := by
  obtain ⟨F, hf, law⟩ := e
  obtain ⟨p, hp⟩ := DataCompile.compile hf
  refine ⟨circuit p, fun s c x y t => ?_⟩
  rw [law]
  constructor
  · intro a
    have ok := (exact_run p nil (cell c (cell s x)) (cell y t) nil).mpr
      ((hp ..).mpr ⟨a, rfl⟩)
    exact .chooseCell .snd (.thenDo (.pair .lit (.pair .lit .copy))
      (.thenDo (embed p ok) .fst))
  · intro hit
    unfold Executes circuit at hit
    cases hit with
    | chooseNil test _ => cases test
    | chooseCell _ body =>
      cases body with | thenDo prep action =>
      cases prep with | pair a b =>
      cases a
      cases b with | pair d f =>
      cases d
      cases f
      cases action with | thenDo eval out =>
      cases out
      have ok := (strip (p := p) eval).1 evaluator rfl
      exact ((hp ..).mp ((exact_run ..).mp ok)).1

end HarnessLisp.DataInternal
