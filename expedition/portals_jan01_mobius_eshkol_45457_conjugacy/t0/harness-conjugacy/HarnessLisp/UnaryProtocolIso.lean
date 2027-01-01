import HarnessLisp.UnaryProtocolEval
import HarnessLisp.UnaryProtocolCompile
import HarnessLisp.UnaryEncoding
import HarnessLisp.DataCircuit
import HarnessLisp.UniversalIso

/-! Simultaneous renamings preserve each application and each equality
    test in the protocol. The state map fixes the empty snapshot and
    acts by the same renaming on the payload of a nonempty snapshot. -/
namespace HarnessLisp.Unary.Protocol
open DataFlow RichTree RichTree.X TreeOrder

variable {U V : Graph}

/-- To observe a pair, apply its code z to itself, obtaining a selector
    r strictly larger than z. The two distinct arguments z and r then
    select the two components. -/
theorem builder (u : Godel U) : Nonempty (Builder U) := by
  obtain ⟨A, host⟩ := padding u
  have select := Total.test .snd (.comp .fst .fst)
    ((Total.fst.comp .snd).comp .fst) ((Total.fst.comp .snd).comp .snd)
  obtain ⟨k, law⟩ := host _ (.total select)
  have mk := (Total.pair (.lit k) (.pair .snd .fst)).comp A.make
  obtain ⟨j, tj, make⟩ := u.2 _ (.total mk)
  refine ⟨j, tj, fun a b => ?_⟩
  let z := j (cell a b)
  let p := cell z (cell a b)
  have ne : A.pack k p ≠ z := by
    intro eq
    have bound := A.room k p
    rw [eq] at bound
    simp only [p, X.cell.sizeOf_spec] at bound
    omega
  refine ⟨A.pack k p, (make _ _ _).mpr rfl, (law ..).mpr ?_, (law ..).mpr ?_⟩
  · simp only [p, z, l, r, if_true]
  · change (if A.pack k p = z then a else b) = b
    exact if_neg ne

theorem acceptable (u : Godel U) : DataCriterion.Acceptable (run U) := by
  obtain ⟨j⟩ := builder u
  exact ⟨effective u, universal u j⟩

def state (f : X → X) (s : X) := if s = nil then nil else next (f (prev s))

@[simp] theorem state_nil (f : X → X) : state f nil = nil := by simp [state]

@[simp] theorem state_next (f : X → X) (x : X) :
    state f (next x) = next (f x) := by
  have ne : next x ≠ nil := by
    obtain ⟨_, _, eq⟩ := next_cell x
    rw [eq]
    exact X.noConfusion
  simp only [state, ne, if_false, prev_next]

theorem state_total {f : X → X} (t : Total f) : Total (state f) :=
  .test .copy (.lit nil) (.lit nil) ((previous.comp t).comp step)

theorem state_inverse {f g : X → X} (e : ∀ x, f (g x) = x) (s : X) :
    state f (state g s) = s := by
  by_cases h : s = nil
  · simp [h]
  · rw [← next_prev s h, state_next, state_next, e]

theorem send_split (h : Renaming U V) {x a b : X} (s : Split U x a b) :
    Split V (h.code x) (h.code a) (h.code b) := by
  obtain ⟨r, e, f, g⟩ := s
  exact ⟨_, (h.calls ..).mp e, (h.calls ..).mp f, (h.calls ..).mp g⟩

private theorem send_packet (h : Renaming U V) {p x s w : X} (a : packet U p x s w) :
    packet V (h.code p) (h.code x) (state h.code s) (h.code w) := by
  obtain ⟨z, k, m, call, pair, use⟩ := a
  refine ⟨_, _, _, (h.calls ..).mp call, send_split h pair, ?_⟩
  by_cases e : s = nil
  · rw [if_pos e] at use
    rw [e, state_nil, if_pos rfl]
    exact (h.calls ..).mp use
  · rw [if_neg e] at use
    have ne : state h.code s ≠ nil := by
      intro same
      apply e
      rw [← state_inverse h.left s, same, state_nil]
    rw [if_neg ne, state, if_neg e, prev_next]
    exact (h.calls ..).mp use

private theorem send_unpack (h : Renaming U V) {w y t : X} (e : unpack U w y t) :
    unpack V (h.code w) (h.code y) (state h.code t) := by
  obtain ⟨d, a, b, outer, inner, rfl⟩ := e
  refine ⟨_, _, _, send_split h outer, send_split h inner, ?_⟩
  have eq : h.code a = h.code b ↔ a = b :=
    ⟨fun same => by simpa only [h.left] using congrArg h.undo same, congrArg h.code⟩
  simp only [eq]
  split <;> simp

theorem transport (h : Renaming U V) :
    Transports (run U) (run V) h.code (state h.code) := by
  rintro s p x y t ⟨_, a, b⟩
  exact ⟨_, send_packet h a, send_unpack h b⟩

def inverse (h : Renaming U V) : Renaming V U where
  code := h.undo
  undo := h.code
  encode := h.decode
  decode := h.encode
  left := h.right
  right := h.left
  calls p x y := by simpa only [h.right] using (h.calls (h.undo p) (h.undo x) (h.undo y)).symm

/-- Every witness works under the multi-call interpretation. -/
theorem lift_calls (h : Renaming U V) (s p x y t : X) :
    run U s p x y t ↔
      run V (state h.code s) (h.code p) (h.code x) (h.code y) (state h.code t) := by
  refine ⟨transport h s p x y t, fun ok => ?_⟩
  have back := transport (inverse h) _ _ _ _ _ ok
  simpa only [inverse, state_inverse h.left, h.left] using back

open Unmarked Recovery

def system (u : Godel U) : System where
  X := X
  S := X
  start := nil
  run := run U
  det := by
    intro s p x y t z w h k
    obtain ⟨_, hf, e⟩ := effective u
    exact X.cell.inj (DataFresh.unique_output hf ((e ..).mp h) ((e ..).mp k))

def lift (u : Godel U) (v : Godel V) (h : Renaming U V) : Iso (system u) (system v) where
  toHom := ⟨h.code, state h.code, state_nil _, fun a => transport h _ _ _ _ _ a⟩
  invHom := ⟨h.undo, state h.undo, state_nil _, fun a => transport (inverse h) _ _ _ _ _ a⟩
  leftX := h.left
  rightX := h.right
  leftS := state_inverse h.left
  rightS := state_inverse h.right

/-- The protocol defines a complete system in the sense of the paper. -/
theorem complete (u : Godel U) : UniversalHarness.Complete (system u) := by
  let a : DataModel.Format (system u) :=
    ⟨id, id, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have eval := DataInternal.computed_of_effective (effective u)
  exact ⟨a, eval, (UniversalIso.conditions eval).mpr (acceptable u)⟩

end HarnessLisp.Unary.Protocol
