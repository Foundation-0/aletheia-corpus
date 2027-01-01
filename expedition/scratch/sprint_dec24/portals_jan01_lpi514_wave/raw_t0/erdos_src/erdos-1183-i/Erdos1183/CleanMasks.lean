import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
A finite row has sites Fin s. The incoming word is compared to any
prescribed target. Future G cuts are part of that target. Only the last
gate acts on the word. Every shorter mask contains its actual changes.
-/
namespace Erdos1183.Near
open Finset

abbrev Sites (s : ℕ) := Finset (Fin s)
abbrev Word (s : ℕ) := Fin s → Bool

variable {s h k m n : ℕ}

def flip (w : Word s) (M : Sites s) : Word s :=
  fun i => if i ∈ M then !(w i) else w i

def errors (w target : Word s) : Sites s := univ.filter (fun i => w i ≠ target i)

@[simp] theorem mem_errors {w z : Word s} {i : Fin s} :
    i ∈ errors w z ↔ w i ≠ z i := by simp [errors]

theorem flip_off {w : Word s} {M : Sites s} {i : Fin s} (hi : i ∉ M) :
    flip w M i = w i := by simp [flip,hi]

theorem flip_on {w : Word s} {M : Sites s} {i : Fin s} (hi : i ∈ M) :
    flip w M i = !(w i) := by simp [flip,hi]

theorem errors_off (w z : Word s) {M N : Sites s} (h : M ⊆ N) :
    errors (flip w M) z \ N = errors w z \ N := by
  ext i
  by_cases hi : i ∈ N
  · simp [hi]
  · simp [hi, flip_off (show i ∉ M from fun hm => hi (h hm))]

theorem shortage_survives {w z : Word s} {M N : Sites s} (h : M ⊆ N)
    (he : m < (errors w z \ N).card) : m < (errors (flip w M) z).card := by
  rw [← errors_off w z h] at he
  exact he.trans_le (card_le_card sdiff_subset)

theorem cut_cost {A I : Sites s} : A.card ≤ (A \ I).card + I.card := by
  exact (card_le_card (show A ⊆ A \ I ∪ I from by
    intro i hi
    by_cases hx : i ∈ I
    · exact mem_union_right _ hx
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hx⟩))).trans (card_union_le _ _)

theorem cut_cost_right {A I : Sites s} : A.card ≤ (A \ I).card + (A ∩ I).card :=
  (card_sdiff_add_card_inter A I).symm.le

/-- The zeroth mask is the W-only admission. Positive gates are independent
inputs at successively longer prefixes. -/
structure Masks (s : ℕ) where
  base : Sites s
  trial : ℕ → Sites s

namespace Masks

def through (g : Masks s) : ℕ → Sites s
  | 0 => g.base
  | h+1 => g.through h ∩ g.trial (h+1)

@[simp] theorem through_zero (g : Masks s) : g.through 0 = g.base := rfl

@[simp] theorem through_succ (g : Masks s) (h : ℕ) :
    g.through (h+1) = g.through h ∩ g.trial (h+1) := rfl

theorem nested (g : Masks s) {h k : ℕ} (hk : h ≤ k) : g.through k ⊆ g.through h := by
  induction k, hk using Nat.le_induction with
  | base => exact Subset.rfl
  | succ i _ ih => exact Subset.trans inter_subset_left ih

theorem hit (g : Masks s) (hp : 0 < h) (hk : h ≤ k) : g.through k ⊆ g.trial h := by
  have he := g.nested hk
  cases h with
  | zero => omega
  | succ i => exact Subset.trans he inter_subset_right

theorem extend_eq (g : Masks s) (hp : 0 < h) :
    g.through h = g.through (h-1) ∩ g.trial h := by
  cases h <;> first | omega | rfl

theorem gate_read {g g' : Masks s} (hb : g.base = g'.base)
    (ht : ∀ k, 0 < k → k ≤ h → g.trial k = g'.trial k) :
    g.through h = g'.through h := by
  induction h with
  | zero => exact hb
  | succ i ih =>
    rw [through_succ, through_succ, ht _ (by omega) le_rfl, ih (fun k hk he => ht _ hk (by omega))]

end Masks

structure State (s : ℕ) where
  word : Word s
  ignored : Sites s
  level : ℕ

namespace State

def openErrors (q : State s) (z : Word s) := errors q.word z \ q.ignored
def Good (q : State s) (z : Word s) (m : ℕ) := m < (q.openErrors z).card

theorem Good.actual {q : State s} {z : Word s} (h : q.Good z m) :
    m < (errors q.word z).card := h.trans_le (card_le_card sdiff_subset)

def clear (w : Word s) (h : ℕ) : State s := ⟨w,∅,h⟩

@[simp] theorem clear_errors (w z : Word s) (h : ℕ) :
    (clear w h).openErrors z = errors w z := by simp [openErrors, clear]

theorem initial_shortage {w z : Word s} {M N : Sites s} (h : M ⊆ N)
    (he : n < (errors w z \ N).card) (hm : m ≤ n) :
    (clear (flip w M) k).Good z m := by
  rw [Good, clear_errors]
  exact lt_of_le_of_lt hm (shortage_survives h he)

end State

end Erdos1183.Near
