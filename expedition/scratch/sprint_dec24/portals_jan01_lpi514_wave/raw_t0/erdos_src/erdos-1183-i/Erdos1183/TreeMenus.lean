import Erdos1183.TreeBins

/-! Segment lists defined before any stopping choice. A cap violation
disables the segment. Each actual crossing with enough shift control
guarantees that its own segment has not been disabled. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P Q : Node α} {wt : α → ℕ} {X Y : Finset α} {x : α}
    {A T G s t j : ℕ} {U : Tile}

namespace Node

def enabled (P : Node α) (wt : α → ℕ) (T A G j t : ℕ) :=
  groupAt (P.subwt wt) T t = j ∧
    (P.rounded wt T t).card ≤ G*(A+2) ∧ (P.projected wt T t).card ≤ G

def binsAt (P : Node α) (wt : α → ℕ) (T A G j : ℕ) :=
  if h : ∃ t, P.enabled wt T A G j t then P.rounded wt T h.choose else ∅

def knownAt (P : Node α) (wt : α → ℕ) (T A G j : ℕ) :=
  if h : ∃ t, P.enabled wt T A G j t then (P.projected wt T h.choose).image wt else ∅

theorem bins_count (P : Node α) (wt : α → ℕ) (T A G j : ℕ) :
    (P.binsAt wt T A G j).card ≤ G*(A+2) := by
  unfold binsAt
  split
  · next h => exact h.choose_spec.2.1
  · simp

theorem known_count (P : Node α) (wt : α → ℕ) (T A G j : ℕ) :
    (P.knownAt wt T A G j).card ≤ G := by
  unfold knownAt
  split
  · next h => exact card_image_le.trans h.choose_spec.2.2
  · simp

theorem enabled.names (h : P.enabled wt T A G j t) :
    P.binsAt wt T A G j = P.rounded wt T t ∧
    P.knownAt wt T A G j = (P.projected wt T t).image wt := by
  have he : ∃ z, P.enabled wt T A G j z := ⟨t,h⟩
  have hg := he.choose_spec.1.trans h.1.symm
  rw [binsAt,knownAt,dite_eq_left he,dite_eq_left he,rounded_eq hg,projected_eq hg]
  exact ⟨rfl,rfl⟩

end Node

theorem Bridge.enabled (B : Bridge P Q wt U T A) (hw : ∀ x, 0 < wt x)
    (hg : (Q.shifts wt).card ≤ G) :
    P.enabled wt T A G (groupAt (P.subwt wt) T U.b) U.b :=
  ⟨rfl,B.count.trans (Nat.mul_le_mul_right _ hg),(B.item_count hw).trans hg⟩

end
end Erdos1183.Tree

