import HarnessLisp.Relay
import HarnessLisp.DataCompile
import HarnessLisp.FlowEval

/-! A composition-closed machine realizing the first-order circuits
    also realizes their data-program closure on the same reading. The
    verified compiler factors a partial data program into three circuits. -/
namespace HarnessLisp.Relay
open Unmarked DataFlow RichTree RichTree.X

variable {M : System} {d : M.X → X}

private def Acts (M : System) (d : M.X → X) (F : X → X → Prop) :=
  ∃ p : M.X, ∀ (s : M.S) x z, F (d x) z ↔ ∃ y t, M.run s p x y t ∧ d y = z

private theorem chain (c : M.Closed) {F G : X → X → Prop}
    (a : Acts M d F) (b : Acts M d G) :
    Acts M d (fun x z => ∃ y, F x y ∧ G y z) := by
  obtain ⟨p, f⟩ := a
  obtain ⟨q, g⟩ := b
  obtain ⟨r, law⟩ := c p q
  refine ⟨r, fun s x z => ⟨?_, ?_⟩⟩
  · rintro ⟨y, left, right⟩
    obtain ⟨v, t, l, rfl⟩ := (f s x y).mp left
    obtain ⟨u, w, k, eq⟩ := (g t v z).mp right
    exact ⟨u, w, (law ..).mpr ⟨_, _, l, k⟩, eq⟩
  · rintro ⟨u, w, run, rfl⟩
    obtain ⟨v, t, l, k⟩ := (law ..).mp run
    exact ⟨d v, (f s x _).mpr ⟨_, _, l, rfl⟩, (g t v _).mpr ⟨_, _, k, rfl⟩⟩

theorem data (h : Reads M d) (c : M.Closed) {F : X → X → Prop} (f : Program F) :
    ∃ p : M.X, ∀ (s : M.S) x z, F (d x) z ↔ ∃ y t, M.run s p x y t ∧ d y = z := by
  obtain ⟨p, eval⟩ := DataCompile.compile f
  let prep := Flow.C.pair (.lit p) (.pair (.lit nil) .copy)
  have a : Acts M d (Flow.Step prep prep) := h.2 prep
  have b : Acts M d (Flow.Step FlowEval.evaluator FlowEval.evaluator) := h.2 _
  have e : Acts M d (Flow.Step .fst .fst) := h.2 _
  obtain ⟨q, law⟩ := chain c (chain c a b) e
  refine ⟨q, fun s x z => ?_⟩
  rw [← law]
  constructor
  · intro ok
    have run := (eval nil (d x) z nil).mpr ⟨ok, rfl⟩
    exact ⟨_, ⟨_, .pair .lit (.pair .lit .copy), (FlowEval.exact_run ..).mpr run⟩, .fst⟩
  · rintro ⟨_, ⟨_, pack, run⟩, out⟩
    unfold prep at pack
    cases pack with | pair l r =>
    cases l
    cases r with | pair a b =>
    cases a
    cases b
    cases out
    exact ((eval ..).mp ((FlowEval.exact_run ..).mp run)).1

end HarnessLisp.Relay
