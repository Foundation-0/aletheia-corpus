import HarnessLisp.DataCompile
import HarnessLisp.FlowEval

/-! Finite iterations of a partial transition are themselves partial
    computations. Only a tagged pair advances the iteration. -/
namespace HarnessLisp.DataFlow
open RichTree RichTree.X

inductive Iterate (F : X → X → Prop) : X → X → Prop where
  | done {x y} : F x (cell nil y) → Iterate F x y
  | more {x a b z y} : F x (cell (cell a b) z) → Iterate F z y → Iterate F x y

namespace Iterate

variable {F : X → X → Prop} {c : X}

/-- On (self,x), run c on x. The flag selects the program to execute
    on (self,next), either the right projection or self. -/
private def choose (c : X) : X :=
  app (seq (seq (seq right c) left) (cond (lit (lit right)) (lit left))) keep

private def advance (c : X) : X := fork left (seq (seq right c) right)

private def body (c : X) : X := app (choose c) (advance c)

private theorem dispatch {s x flag z : X} (a : T.run s c x (cell flag z) s) :
    T.run s (choose c) (cell (body c) x) (if flag = nil then right else body c) s ∧
    T.run s (advance c) (cell (body c) x) (cell (body c) z) s := by
  have k : T.run s (seq right c) (cell (body c) x) (cell flag z) s :=
    Use.seq (p := right) (q := c) Use.right a
  have test : T.run s (seq (seq right c) left) (cell (body c) x) flag s :=
    Use.seq (p := seq right c) (q := left) k Use.left
  refine ⟨?_, Use.fork (p := left) (q := seq (seq right c) right) Use.left
    (Use.seq (p := seq right c) (q := right) k Use.right)⟩
  cases flag with
  | nil =>
    exact Use.app (a := lit right) (p := seq (seq (seq right c) left)
      (cond (lit (lit right)) (lit left))) (q := keep)
      (Use.seq (p := seq (seq right c) left) (q := cond (lit (lit right)) (lit left))
        test (Use.yes (p := lit (lit right)) (q := lit left) Use.lit)) Use.keep Use.lit
  | cell a b =>
    exact Use.app (a := left) (p := seq (seq (seq right c) left)
      (cond (lit (lit right)) (lit left))) (q := keep)
      (Use.seq (p := seq (seq right c) left) (q := cond (lit (lit right)) (lit left))
        test (Use.no (p := lit (lit right)) (q := lit left) Use.lit)) Use.keep Use.left

private theorem extract {s x y t : X}
    (a : T.run s (advance c) (cell (body c) x) y t) :
    ∃ f z, T.run s c x (cell f z) t := by
  change Use s (.fork left (seq (seq right c) right)) _ _ _ at a
  cases a with | fork first step =>
  cases first
  obtain ⟨_, _, run, proj⟩ := (RichLive.serial _ _ _ _ _ _).mp step
  change Use _ .right _ _ _ at proj
  cases proj
  obtain ⟨_, _, head, ok⟩ := (RichLive.serial _ _ _ _ _ _).mp run
  change Use _ .right _ _ _ at head
  cases head
  exact ⟨_, _, ok⟩

private theorem sound (ev : ∀ s x y t, T.run s c x y t ↔ F x y ∧ t = s)
    {s o w y t} (h : Use s o w y t) :
    ∀ x, o = .app (choose c) (advance c) → w = cell (body c) x → Iterate F x y := by
  induction h with
  | app choice next last _ _ ih =>
    intro x e g
    cases e
    subst_vars
    obtain ⟨f, z, step⟩ := extract next
    obtain ⟨hit, rfl⟩ := (ev ..).mp step
    obtain ⟨rfl, _⟩ := deterministic next (dispatch step).2
    obtain ⟨rfl, _⟩ := deterministic choice
      (dispatch ((ev _ _ _ _).mpr ⟨hit, rfl⟩)).1
    cases f with
    | nil => cases last; exact .done hit
    | cell a b => exact .more hit (ih _ rfl rfl)
  | _ => intro x e; cases e

private theorem complete (ev : ∀ s x y t, T.run s c x y t ↔ F x y ∧ t = s)
    {x y} (a : Iterate F x y) (s : X) : T.run s (body c) (cell (body c) x) y s := by
  induction a with
  | done hit =>
    obtain ⟨p, q⟩ := dispatch ((ev s _ _ s).mpr ⟨hit, rfl⟩)
    exact Use.app (p := choose c) (q := advance c) p q Use.right
  | more hit _ ih =>
    obtain ⟨p, q⟩ := dispatch ((ev s _ _ s).mpr ⟨hit, rfl⟩)
    exact Use.app (p := choose c) (q := advance c) p q ih

end Iterate

/-- Carry out a finite number of partial transitions. A malformed
    transition or an infinite run produces no result. -/
theorem Program.iterate {F} (p : Program F) : Program (Iterate F) := by
  obtain ⟨c, ev⟩ := DataCompile.compile p
  let b := Iterate.body c
  have input := Total.pair (.lit b) (.pair (.lit nil) (.pair (.lit b) .copy))
  have work := Program.comp (.comp (.total input) (.base FlowEval.evaluator)) (.total .fst)
  refine Eq.mp (congrArg Program ?_) work
  funext x y
  apply propext
  simp only [exists_eq_left']
  constructor
  · rintro ⟨z, ok, rfl⟩
    obtain ⟨_, _, _, _, _, e, rfl, hit⟩ := (FlowEval.exact_step ..).mp ok
    cases e
    exact Iterate.sound ev hit x rfl rfl
  · intro a
    exact ⟨_, (FlowEval.exact_run ..).mpr (Iterate.complete ev a nil), rfl⟩

end HarnessLisp.DataFlow
