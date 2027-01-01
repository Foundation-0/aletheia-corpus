import Goldberg.Chronicle

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

structure Over (M X I H N Y J G : Z) (f : Z → Z) : Prop where
  passage : Passage M N f
  ledger : Ledger M X I H
  seed : f X = Y
  time : f I = J
  book : f H = G

namespace Over
variable (ov : Over M X I H N Y J G f)
include ov

theorem minute (b : i ∈ M) : i ∈ I ↔ f i ∈ J :=
  ov.time ▸ ov.passage.elem.mem b ov.ledger.time

theorem read (b : i ∈ I) : f (ev H i) = ev G (f i) := by
  rw [ov.ledger.raised ov.passage b,ov.book]

theorem test (c : i ∈ I) (t : x ∈ M) : x ∈ ev H i ↔ f x ∈ ev G (f i) := by
  rw [ov.passage.elem.mem t (ov.ledger.old c),ov.read c]

theorem entry (h : Chronicle M X I H) (c : i ∈ I) (t : x ∈ M) (a : f x ∈ ev G (f i)) :
    f x ∈ Y ∨ ∃ j ∈ f i, Construct.Definable (ev G j) ∅ (f x) := by
  rcases (h.rule c).mp ((ov.test c t).mpr a) with b|⟨j,v,d⟩
  · exact .inl (by rw [← ov.seed]; exact (ov.passage.elem.mem t h.seed).mp b)
  have b := h.ord.mem_trans v c
  have e := (ov.passage.elem.mem (h.display b) (h.display c)).mp v
  exact .inr ⟨_,e,by rw [← ov.read b]; exact ov.passage.defines (h.old b) t d⟩

theorem realize (h : Chronicle M X I H) (c : i ∈ I) (q : x ∈ M) (t : f x ∈ Y) :
    f x ∈ ev G (f i) := by
  rw [← ov.seed] at t
  exact (ov.test c q).mp ((h.rule c).mpr (.inl ((ov.passage.elem.mem q h.seed).mpr t)))
end Over

end
end VerificationMaster.Goldberg
