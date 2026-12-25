import Conjectures.SylverCoinage16.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# The first numbers in the eight odd columns, and the walk through the layers

All statements in this file are finite computations modulo sixteen.
-/

namespace SylverCoinage16

open Finset

/-- The eight odd residues modulo sixteen. -/
def oddRes : Finset (ZMod 16) := Finset.univ.filter fun c => c.val % 2 = 1

/-- Pairs `(number of odd summands, number of copies of the larger member)`, in order. -/
def words : List (ℕ × ℕ) :=
  [(1,0), (1,1),
   (3,0), (3,1), (3,2), (3,3),
   (5,0), (5,1), (5,2), (5,3), (5,4), (5,5),
   (7,0), (7,1), (7,2), (7,3), (7,4), (7,5), (7,6), (7,7)]

/-- The first word with label `l` when the larger member of the pair has label `s`. -/
def first (s l : ZMod 16) : ℕ × ℕ :=
  (words.find? fun p => decide ((p.1 : ZMod 16) + (s - 1) * (p.2 : ZMod 16) = l)).getD (0, 0)

/-- The layer of a label. -/
def lay (s l : ZMod 16) : ℕ := (first s l).1

/-- The number of copies of the larger member in the first word. -/
def idx (s l : ZMod 16) : ℕ := (first s l).2

theorem first_spec : ∀ s ∈ oddRes, s ≠ 1 → ∀ l ∈ oddRes,
    (lay s l = 1 ∨ lay s l = 3 ∨ lay s l = 5 ∨ lay s l = 7) ∧ idx s l ≤ lay s l ∧
      (lay s l : ZMod 16) + (s - 1) * (idx s l : ZMod 16) = l := by decide

theorem first_min : ∀ s ∈ oddRes, ∀ h ∈ ([1, 3, 5, 7] : List ℕ), ∀ j < h + 1,
    let l : ZMod 16 := (h : ZMod 16) + (s - 1) * (j : ZMod 16)
    l ∈ oddRes ∧ (lay s l < h ∨ lay s l = h ∧ idx s l ≤ j) := by decide

/-- Ratios for which every layer has even size. -/
def good : Finset (ZMod 16) := {5, 7, 9, 13, 15}

theorem good_sub : good ⊆ oddRes := by decide

theorem ratio_cases : ∀ s ∈ oddRes, s ≠ 1 → s ∈ good ∨ s = 3 ∨ s = 11 := by decide

theorem bad_layers : ∀ s ∈ ({3, 11} : Finset (ZMod 16)),
    (oddRes.filter fun l => 3 < lay s l).card = 3 ∧ ∀ l ∈ oddRes, lay s l ≤ 5 := by decide

theorem good_layers : ∀ s ∈ good, ∀ h ∈ ([1, 3, 5, 7] : List ℕ),
    (oddRes.filter fun l => lay s l ≤ h).card % 2 = 0 := by decide

theorem lay_one : ∀ s ∈ oddRes, s ≠ 1 → ∀ l ∈ oddRes,
    (lay s l = 1 ↔ l = 1 ∨ l = s) := by decide

theorem first_one : ∀ s ∈ oddRes, s ≠ 1 → first s 1 = (1, 0) ∧ first s s = (1, 1) := by decide

/-- The layer used for the next step, and the label with the largest index in it. -/
def star (s : ZMod 16) : ℕ × ZMod 16 :=
  if s = 5 then (3, 15) else if s = 7 then (5, 13) else if s = 9 then (3, 11)
  else if s = 13 then (5, 9) else (7, 9)

theorem star_spec : ∀ s ∈ good, (star s).1 ∈ ([3, 5, 7] : List ℕ) ∧ (star s).2 ∈ oddRes ∧
    lay s (star s).2 = (star s).1 ∧ ∀ l ∈ oddRes, lay s l = (star s).1 → l ≠ (star s).2 →
      idx s l < idx s (star s).2 := by decide

/-- The labels which can answer, with the new ratio and the factor on the difference. -/
def moves (s : ZMod 16) : List (ZMod 16 × ZMod 16 × ℕ) :=
  (([1, 3, 5, 7, 9, 11, 13, 15] : List (ZMod 16)).filter fun l =>
      decide (lay s l = (star s).1 ∧ l ≠ (star s).2)).map fun l =>
    (l, (star s).2 * l ^ 3, idx s (star s).2 - idx s l)

theorem mem_oddList : ∀ l ∈ oddRes, l ∈ ([1, 3, 5, 7, 9, 11, 13, 15] : List (ZMod 16)) := by
  decide

theorem mem_moves {s l : ZMod 16} (hl : l ∈ oddRes) (h1 : lay s l = (star s).1)
    (h2 : l ≠ (star s).2) :
    (l, (star s).2 * l ^ 3, idx s (star s).2 - idx s l) ∈ moves s :=
  List.mem_map.2 ⟨l, List.mem_filter.2 ⟨mem_oddList l hl, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩

/-- Whether the current ordered residues repeat an earlier pair in a usable way. -/
def hit (hist : List ((ZMod 16 × ZMod 16) × Bool)) (cur : ZMod 16 × ZMod 16) : Bool :=
  hist.any fun e => (decide (e.1.2 = cur.1) && decide (e.1.1 = cur.2)) ||
    (decide (e.1 = cur) && e.2)

/-- Every continuation reaches a usable repetition within `fuel` steps. -/
def walk : ℕ → List ((ZMod 16 × ZMod 16) × Bool) → ZMod 16 → ZMod 16 → Bool
  | 0, hist, r, s => hit hist (r, r * s)
  | fuel + 1, hist, r, s => hit hist (r, r * s) ||
      (moves s).all fun m =>
        walk fuel ((((r, r * s), false) :: hist).map fun e => (e.1, e.2 || decide (1 < m.2.2)))
          (r * m.1) m.2.1

set_option maxRecDepth 20000 in
theorem walk_all : ∀ r ∈ oddRes, ∀ s ∈ good, walk 20 [] r s = true := by decide

theorem moves_good : ∀ s ∈ good, ∀ m ∈ moves s, m.2.1 ∈ oddRes ∧ m.1 ∈ oddRes := by decide

end SylverCoinage16
