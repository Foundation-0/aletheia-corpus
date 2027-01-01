import Erdos1183.CleanRisk

/-!
The first mask is Z. Gate h (including the W-only gate at h=0)
is test h+1. Only the first short mask is tested for disagreements.
Changes from before the Z check until the row is activated lie inside Z.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

theorem Test.pass {K : Type*} {r : Test K} {E : Prop} {x : K → Bool}
    (h : x ∉ (r.active E).bad) (he : E) : x ∉ r.bad :=
  fun hx => h ⟨he,hx⟩

structure Origin (s : ℕ) where
  last : ℕ
  positive : 0 < last
  Z : Sites s
  masks : Masks s
  entered : masks.base ⊆ Z
  early : Word s
  word : Word s
  changes : ∀ i ∉ Z, early i = word i
  quota : ℕ → ℕ
  large : ℕ

namespace Origin

variable {s j k m : ℕ} (o : Origin s) {z : Word s}

def mask : ℕ → Sites s
  | 0 => o.Z
  | j+1 => o.masks.through j

def input : ℕ → Sites s
  | 0 => univ
  | j+1 => o.mask j

def prior : ℕ → Word s
  | 0 => o.early
  | _+1 => o.word

def covered (k : ℕ) := ∀ j < k, o.quota j ≤ (o.mask j).card

def initial := State.clear (flip o.word (o.masks.through o.last)) o.last

def guarded (z : Word s) (k : ℕ) :=
  ∀ j < k, o.covered j →
    o.quota j ≤ (o.mask j).card ∨ o.large < (errors (o.prior j) z \ o.mask j).card

def shortTest {K : Type*} (z : Word s) (j : ℕ) (key : Fin s → K) :=
  (Test.shortage key (o.input j) (o.prior j) z (o.quota j) o.large).active (o.covered j)

def finalTest {K : Type*} (z : Word s) (m : ℕ) (key : Fin s → K) :=
  (Test.settle key (o.mask o.last) o.word z m).active (o.covered (o.last+1))

theorem keeps (hj : j ≤ o.last) : o.masks.through o.last ⊆ o.mask j := by
  cases j with
  | zero => exact Subset.trans (o.masks.nested (Nat.zero_le _)) o.entered
  | succ j => exact o.masks.nested (by omega)

theorem off (z : Word s) (j : ℕ) :
    errors (o.prior j) z \ o.mask j = errors o.word z \ o.mask j := by
  cases j with
  | zero =>
    ext i
    by_cases hi : i ∈ o.Z
    · simp [mask,hi]
    · simp [mask,prior,hi,o.changes i hi]
  | succ j => rfl

theorem extend : o.masks.through o.last = o.mask o.last ∩ o.masks.trial o.last := by
  rw [o.masks.extend_eq o.positive]
  have hp := o.positive
  generalize o.last = a at *
  cases a with
  | zero => omega
  | succ a => rfl

theorem fork (h : o.guarded z k) :
    o.covered k ∨ ∃ j < k, o.covered j ∧ (o.mask j).card < o.quota j ∧
      o.large < (errors o.word z \ o.mask j).card := by
  induction k with
  | zero => exact Or.inl (fun j hj => by omega)
  | succ k ih =>
    rcases ih (fun j hj => h j (by omega)) with hc|⟨j,hj,r⟩
    · by_cases he : o.quota k ≤ (o.mask k).card
      · refine Or.inl (fun j hj => ?_)
        by_cases h' : j = k
        · exact h' ▸ he
        · exact hc j (by omega)
      · refine Or.inr ⟨k, by omega, hc, lt_of_not_ge he, ?_⟩
        rw [← o.off]
        exact (h k (by omega) hc).resolve_left he
    · exact Or.inr ⟨j, by omega, r⟩

theorem final_support (h : o.covered (o.last+1)) :
    o.quota o.last ≤ (o.masks.through (o.last-1)).card := by
  have he := h o.last (Nat.lt_succ_self _)
  have hp := o.positive
  generalize o.last = a at *
  cases a with
  | zero => omega
  | succ a => exact he

theorem prior_support (h : o.covered (j+1)) : o.quota j ≤ (o.input (j+1)).card :=
  h j (Nat.lt_succ_self _)

theorem checked {K : ℕ → Type*} {key : ∀ j, Fin s → K j} {x : ∀ j, K j → Bool}
    (hm : ∀ j < k, o.mask j = o.input j ∩ draw (key j) (x j))
    (h : ∀ j < k, x j ∉ (o.shortTest z j (key j)).bad) :
    o.guarded z k := by
  intro j hj hc
  rw [hm j hj]
  exact Test.no_shortage (Test.pass (h j hj) hc)

theorem finish {K : Type*} {key : Fin s → K} {x : K → Bool}
    (hm : m ≤ o.large) (hg : o.guarded z (o.last+1))
    (ht : o.masks.trial o.last = draw key x)
    (hf : x ∉ (o.finalTest z m key).bad) :
    o.initial.Good z m := by
  rcases o.fork hg with hc|⟨j,hj,_,_,he⟩
  · rw [initial, State.Good, State.clear_errors, o.extend, ht]
    exact Test.settled (Test.pass hf hc)
  · exact State.initial_shortage (o.keeps (by omega)) he hm

/-- Failure of the actual row at any later time. In the second case
the original final trial is absent from the discrepancy bound. -/
theorem failure {L : List (Step s)} (h : ordered o.last L) (hg : o.guarded z (o.last+1))
    (hf : ¬(run o.initial L).Good z m) :
    (o.quota o.last ≤ (o.masks.through (o.last-1)).card ∧
      (errors o.initial.word z \ touched o.last L).card ≤ m) ∨
    ∃ j ≤ o.last, o.large < (errors o.word z \ o.mask j).card ∧
      ((errors o.word z \ o.mask j) \ touched o.last L).card ≤ m := by
  rcases o.fork hg with hc|⟨j,hj,_,_,he⟩
  · exact Or.inl ⟨o.final_support hc, outside_later h o.positive le_rfl _ hf⟩
  · exact Or.inr ⟨j, by omega, he, shortage_outside_later h o.positive le_rfl _
      (o.keeps (by omega)) hf⟩

end Origin
end
end Erdos1183.Near
