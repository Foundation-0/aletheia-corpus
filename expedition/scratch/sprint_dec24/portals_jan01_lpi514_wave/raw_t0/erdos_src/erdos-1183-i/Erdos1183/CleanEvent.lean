import Erdos1183.CleanFailure
import Erdos1183.CleanCredits

/-!
A literal event in the comparison bank contains the current table
copy in the slot being tested. It may include further exterior cuts.
Admissible original guards are needed only for a later repeated term.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Event (s : ℕ) (ι : Type*) (κ : ℕ → ℕ → Type*) where
  J : ℕ
  i : ℕ
  t : ℕ
  h : ℕ
  A : ℕ → ℝ
  scale : Scale J i s (A i)
  lower : i ≤ t
  upper : t ≤ i^2
  slot : h ≤ group t
  sample : (ι → Bool) → Epoch s κ
  target : (ι → Bool) → Word s
  bad : Set (ι → Bool)
  failed : ∀ x ∈ bad, (sample x).Failed J i (A i) (target x) t h

namespace Event
variable {s : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*} (r : Event s ι κ)

def R := r.A r.i

def actual := r.i < r.t ∨ r.h = group r.i

def age := r.t-r.i

def original (x : ι → Bool) := (r.sample x).origin r.J r.i r.R

def moves (x : ι → Bool) := (r.sample x).span r.i r.R (r.i+1) r.age

def terminal (x : ι → Bool) := (r.sample x).incoming r.J r.i r.R r.age

def guards := ∀ x ∈ r.bad, (r.original x).guarded (r.target x) (group r.i + 1)

theorem order (x : ι → Bool) : ordered (group r.i) (r.moves x) :=
  (r.sample x).span_order (Nat.succ_pos _) (group_mono r.scale.large.1 (Nat.le_succ _))

theorem live (x : ι → Bool) : shortLive (group r.i) (r.moves x) :=
  (r.sample x).span_live _ _ _ _

theorem status (ha : r.actual) {x : ι → Bool} (hx : x ∈ r.bad) :
    (r.terminal x).level = r.h ∧ ¬(r.terminal x).Good (r.target x) (quotaErrors r.R r.i) := by
  have hb := r.failed x hx
  rcases r.lower.eq_or_lt with he|he
  · have hh : r.h = group r.i := ha.resolve_left (not_lt_of_ge he.ge)
    rw [← he,hh] at hb
    rw [terminal,age,← he,Nat.sub_self,hh]
    exact ⟨rfl,hb.final⟩
  · let d := r.t-(r.i+1)
    have ht : r.t = r.i+(d+1) := by unfold d; omega
    have hd : r.age = d+1 := by unfold age d; omega
    rw [ht] at hb
    rw [terminal,hd]
    have hf := hb.later
    exact ⟨hf.1,fun hg => hf.2 ((allowance_upper _ _).trans_lt hg)⟩

theorem reached (ha : r.actual) {x : ι → Bool} (hx : x ∈ r.bad) :
    group r.i ≤ r.h ∧ r.h ≤ group r.i + 1 := by
  rw [← (r.status ha hx).1]
  exact ⟨((r.sample x).incoming_levels r.scale.large.1 r.J r.age r.R).1,
    (r.sample x).incoming_bound _ _ _ _⟩

theorem short (ha : ¬r.actual) {x : ι → Bool} (hx : x ∈ r.bad) :
    r.h < group r.i ∧ quota r.J r.i s r.R 0 ≤ (r.sample x).Z.card ∧
    ((r.original x).mask (r.h+1)).card < quota r.J r.i s r.R (r.h+1) ∧
    (errors ((r.original x).word) (r.target x) \ (r.original x).mask (r.h+1)).card ≤
      excess r.R r.i := by
  have he := r.lower.eq_or_lt.resolve_right (fun ht => ha (Or.inl ht))
  have hu := r.slot
  have hb := r.failed x hx
  rw [← he] at hb hu
  have hh := lt_of_le_of_ne hu (fun h => ha (Or.inr h))
  exact ⟨hh,hb.shortage hh⟩

end Event
end
end Erdos1183.Near.Schedule
