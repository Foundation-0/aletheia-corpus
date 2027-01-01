import Erdos1183.CleanBoardShort
import Erdos1183.CleanRoute

/-!
A fresh actual comparison has private late-mask paths even when a
single old admission is reused at many heights. The old hit process
is kept fixed throughout this certificate.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*} [DecidableEq ι]
  {a : Board s ι κ} {p : Bank ι} {b : ℕ → ℕ} {old : Finset ι} {S : Sites s}

theorem MainFree.routes (h : a.MainFree old S) :
    Avoids (fun j => a.event.times.biUnion (a.route j)) S old := by
  intro j hj
  apply disjoint_left.mpr
  intro i hi he
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp he
  rcases mem_union.mp he with he|he
  · exact disjoint_left.mp (h.residual _ (late hu).1.le (late hu).2 j hj) hi he
  obtain ⟨k,hk,rfl⟩ := ordinary_slot he
  exact h.trials k _ (late hu).1.le (listed_late hu hk) j hj hi

namespace Wired
variable [Fintype ι] (w : a.Wired p b)
include w

theorem public_paths (S : Sites s) :
    openSlots (fun j => a.event.times.biUnion (a.route j)) S ⊆ a.nonsign := by
  intro i hi
  obtain ⟨j,_,hi⟩ := mem_biUnion.mp hi
  obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro k he
  rcases mem_union.mp hi with hi|hi
  · exact w.noSign u (a.scale.epoch.trans (late hu).1.le) (late hu).2
      (a.key u 0 j) k (he ▸ hi)
  obtain ⟨l,hl,rfl⟩ := ordinary_slot hi
  exact w.distinct u l (listed_late hu hl) (a.key u l j) k he

theorem seen_edits :
    Reads (κ := fun _ => Bool) a.nonsign
      (fun x => projected a.h (a.edited x) (a.event.moves x)) := by
  intro x y he
  dsimp only
  rw [a.moves_unsigned,a.moves_unsigned]
  unfold edited bare
  rw [w.plain x y he]

theorem seen_outside :
    Reads (κ := fun _ => Bool) a.nonsign
      (fun x => outside (group a.i) (a.event.moves x)) := by
  intro x y he
  dsimp only
  rw [a.moves_unsigned,a.moves_unsigned,w.plain x y he]

def actual_term (h : a.MainFree old S) (ha : a.actual) :
    a.event.Actual p old where
  active := ha
  sign := a.fresh S
  fresh := w.valid h
  ext := a.nonsign
  away := h.away
  privateSign := a.away_sign S
  base := a.edited
  split x _ := a.settled_word x
  word := w.seen_edits
  target := w.plain_target
  outsideRead := w.seen_outside
  path := a.route
  openY j u := a.allowed u j
  sep := w.routes h
  privatePath := h.routes
  pathExt := w.public_paths S
  permission _ _ _ _ _ ht := permitted ht

end Wired
end
end Erdos1183.Near.Schedule.Board
