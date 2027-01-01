import Erdos1183.CleanLidPatrol

/-!
Concrete opening data at any actual epoch with an arbitrary
finite assignment slab. The one index set includes every
dyadic group whose protection is due by that epoch.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n D B C A : ℕ} {G Ω : Type*}

def launch (h : P.Batch J S L) (hz : Near.Opening.Ready J)
    (c : Calendar P.B C) (hn : first P.B n = J) :
    Setup P S L J n (Groups P.B C J) where
  batch := h
  ready := hz
  groups := {
    band := fun g => g.val
    distinct := by
      intro g g' he
      exact Subtype.ext ((mem_groups g).1.symm.trans
        ((congrArg (fun x => (2:ℕ)^x) he).trans (mem_groups g').1))
    ready := fun g => c.ready _ (mem_groups g).2.1 _ (mem_groups g).2.2.1
      (mem_groups g).2.2.2 _ (hn ▸ index P.B n) }

namespace Setup
variable {v : Setup P S L J n G}

structure Scheduled (v : Setup P S L J n G) (C : ℕ) : Prop where
  calendar : Calendar P.B C
  timed : first P.B n = J
  active : ∀ g, Due P C J (v.groups.band g)
  complete : ∀ A, Due P C J A → ∃ g, v.groups.band g = A

theorem scheduled (h : P.Batch J S L) (hz : Near.Opening.Ready J)
    (c : Calendar P.B C) (hn : first P.B n = J) :
    (launch h hz c hn).Scheduled C := by
  refine ⟨c,hn,?_,?_⟩
  · intro g
    obtain ⟨hr,hb,hl,hu⟩ := mem_groups g
    refine ⟨hr,hb,?_,hu⟩
    exact ((begins_iff (n := n) hb).mpr (hl.trans_eq hn.symm)).trans_eq hn
  intro A ha
  have ht := (begins_low ..).trans ha.ready
  have hs : 3*A ≤ remoteStart A := Nat.le_mul_of_pos_right _ (by positivity)
  exact ⟨⟨A,mem_filter.mpr ⟨mem_range.mpr (by omega),ha.dyadic,ha.large,ht,ha.live⟩⟩,rfl⟩

theorem Scheduled.indexed (h : v.Scheduled C) : n ≤ 32*(lg J+1) :=
  h.timed ▸ index P.B n

theorem Scheduled.time (h : v.Scheduled C) (g : G) :
    nextEpoch (v.priorTime g) ≤ horizon (v.groups.band g) :=
  h.calendar.before (h.active g).large

theorem Scheduled.late (h : v.Scheduled C) {i : ℕ} (hi : P.B < i)
    (hl : horizon i < J) (hu : J ≤ 2^(C*root i)) :
    ∃ g, v.groups.band g ≤ i ∧ i < 2*v.groups.band g := by
  obtain ⟨g,hg⟩ := h.complete _ (Due.of_band hi
    ((h.calendar.begins_safe hi).trans hl.le) hu)
  exact ⟨g,hg.symm ▸ root_low (Nat.zero_lt_of_lt hi),hg.symm ▸ root_high i⟩

variable [Fintype G] [DecidableEq G] [Fintype Ω]

def Scheduled.division (h : v.Scheduled C) (R : Ω → Record) (μ : Law Ω) (hf : Funded P)
    (hd : OldSigns P D B) :
    v.Division ((v.built R).kernel hf) R μ D B :=
  v.divide R μ hf hd h.time

end Setup
end
end Erdos1183.World.Lid
