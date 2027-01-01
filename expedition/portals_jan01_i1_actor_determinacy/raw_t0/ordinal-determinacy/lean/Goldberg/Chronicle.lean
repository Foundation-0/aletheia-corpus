import Goldberg.Expressions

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

def strata (X i : Z) := stage X ∅ i.rank

theorem mem_strata (o : i.IsOrdinal) :
    x ∈ strata X i ↔ x ∈ X ∨ ∃ j ∈ i, Construct.Definable (strata X j) ∅ x := by
  rw [strata,mem_stage]
  apply or_congr_right
  constructor
  · rintro ⟨β,b,d⟩
    have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr b
    rw [o.toZFSet_rank_eq] at e
    exact ⟨_,e,by rwa [strata,Ordinal.rank_toZFSet]⟩
  rintro ⟨j,t,v⟩
  exact ⟨_,rank_lt_of_mem t,v⟩

structure Ledger (M X I H : Z) : Prop where
  trans : M.IsTransitive
  seed : X ∈ M
  time : I ∈ M
  book : H ∈ M
  ord : I.IsOrdinal
  unique : UniqueValues H
  lines : ∀ i ∈ I, pair i (ev H i) ∈ H

structure Chronicle (M X I H : Z) : Prop extends Ledger M X I H where
  stages : ∀ i ∈ I, ev H i = strata X i

theorem Ledger.old (u : Ledger M X I H) (j : i ∈ I) :
    ev H i ∈ M := snd_in u.trans (u.trans _ u.book (u.lines _ j))

theorem Ledger.display (u : Ledger M X I H) (j : i ∈ I) :
    i ∈ M := u.trans _ u.time j

theorem Ledger.raised (u : Ledger M X I H) (ps : Passage M N f) (j : i ∈ I) :
    f (ev H i) = ev (f H) (f i) :=
  (ev_eq (ps.elem.unique ps.source ps.target u.book u.unique)
    (ps.elem.entry ps.source ps.target u.book (u.lines _ j))).symm

theorem Chronicle.rule (u : Chronicle M X I H) (j : i ∈ I) :
    x ∈ ev H i ↔ x ∈ X ∨ ∃ k ∈ i, Construct.Definable (ev H k) ∅ x := by
  rw [u.stages _ j,mem_strata (u.ord.mem j)]
  apply or_congr_right
  apply exists_congr
  intro k
  apply and_congr_right
  intro s
  rw [u.stages _ (u.ord.mem_trans s j)]

theorem Ledger.build (u : Ledger M X I H)
    (h : ∀ i ∈ I, ∀ x, x ∈ ev H i ↔ x ∈ X ∨ ∃ k ∈ i, Construct.Definable (ev H k) ∅ x) :
    Chronicle M X I H := by
  refine ⟨u,?_⟩
  intro i
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro j
    ext x
    rw [h _ j,mem_strata (u.ord.mem j)]
    apply or_congr_right
    apply exists_congr
    intro k
    apply and_congr_right
    intro b
    rw [ih _ b (u.ord.mem_trans b j)]

end
end VerificationMaster.Goldberg
