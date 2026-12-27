import DA10
open Lean.Grind Std
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace UniversalCertUnification

namespace IR
/-! ### Which obligation fails, and what range was computed -/

/-- `[0]` when the program part fails (an edge, a trap, a division), otherwise one plus the position of
every claim that fails on its own. -/
def faults (C : Cert) : List Nat :=
  if check { C with claims := [] } then
    ((List.range C.claims.length).filter fun i => !check { C with claims := (C.claims[i]?).toList }).map (· + 1)
  else [0]

def joinO (f : Rat → Rat → Rat) : Option Rat → Option Rat → Option Rat
  | some a, some b => some (f a b)
  | _, _ => none
def hull : List (Option Rat × Option Rat) → Option Rat × Option Rat
  | [] => (none, none)
  | [a] => a
  | a :: l => (joinO (fun x y => minO (some x) y) a.1 (hull l).1, joinO (fun x y => maxO (some x) y) a.2 (hull l).2)
def cellRange (is : List Inst) (r : Nat) (c : Box) : Option Rat × Option Rat :=
  match enter 0 c with
  | none => (none, none)
  | some (N, vs) => match run is N vs with
    | none => (none, none)
    | some (_, env) => ((aget env r).lo, (aget env r).hi)
/-- The range computed for the register of each claim, joined over the cells of its block. -/
def enclosures (C : Cert) : List (Option Rat × Option Rat) :=
  C.claims.map fun q => match C.blocks[q.block]?, C.states[q.block]? with
    | some B, some (some (box, ks)) => hull ((cells box ks).map (cellRange B.insts q.reg))
    | _, _ => (none, none)

theorem cellOK_split (C : Cert) (i : Nat) (B : Block) (c : Box) : cellOK C i B c = true ↔
    cellOK { C with claims := [] } i B c = true ∧ ∀ q, q ∈ C.claims → cellOK { C with claims := [q] } i B c = true := by
  simp only [cellOK]
  cases enter 0 c with
  | none => simp
  | some p =>
    obtain ⟨N, vs⟩ := p
    simp only
    cases run B.insts N vs with
    | none => simp
    | some r => simp [List.all_eq_true]; grind

theorem blocksOK_split (C : Cert) : ∀ (Bs : List Block) (n : Nat), blocksOK C n Bs = true ↔
    blocksOK { C with claims := [] } n Bs = true ∧ ∀ q, q ∈ C.claims → blocksOK { C with claims := [q] } n Bs = true
  | [], n => by simp [blocksOK]
  | B :: Bs, n => by
    have ih := blocksOK_split C Bs (n + 1)
    have k : blockOK C n B = true ↔ blockOK { C with claims := [] } n B = true ∧
        ∀ q, q ∈ C.claims → blockOK { C with claims := [q] } n B = true := by
      simp only [blockOK]
      split
      · rename_i box ks _
        simp only [Bool.and_eq_true, List.all_eq_true]
        constructor
        · rintro ⟨t, h⟩
          exact ⟨⟨t, fun c hc => ((cellOK_split C n B c).1 (h c hc)).1⟩, fun q hq => ⟨t, fun c hc => ((cellOK_split C n B c).1 (h c hc)).2 q hq⟩⟩
        · rintro ⟨⟨t, h⟩, k⟩
          exact ⟨t, fun c hc => (cellOK_split C n B c).2 ⟨h c hc, fun q hq => (k q hq).2 c hc⟩⟩
      · simp
      · simp
    simp only [blocksOK, Bool.and_eq_true, ih, k]; grind

/-- The fault list is complete: it is empty exactly on accepted certificates. -/
theorem faults_nil_iff (C : Cert) : faults C = [] ↔ check C = true := by
  have b := blocksOK_split C C.blocks 0
  have split : check C = true ↔ check { C with claims := [] } = true ∧
      ∀ q, q ∈ C.claims → check { C with claims := [q] } = true := by
    simp only [check, Bool.and_eq_true, b]
    simp only [preOK, claimsOK, List.all_nil, List.all_cons, List.all_eq_true, Bool.and_true]; grind
  rw [split]; simp only [faults]
  by_cases h : check { C with claims := [] } = true
  · simp only [h, ite_true, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_range, true_and]
    constructor
    · intro k q hq
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem hq
      have := k i hi
      rw [List.getElem?_eq_getElem hi, e] at this
      simpa using this
    · intro k i hi
      rw [List.getElem?_eq_getElem hi]
      simpa using k _ (List.getElem_mem hi)
  · simp [h]
end IR
end UniversalCertUnification
