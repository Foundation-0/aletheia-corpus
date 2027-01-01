import Descent.Charts
import Descent.Table

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000

open Classical
def readRow (D K L T R Q a : Z) :=
  decode D L R (mix D (prod K K) (ev T a) Q)
def rows (D K L T R Q U : Z) :=
  graphOn L fun a => if readRow D K L T R Q a ∈ measures D L then readRow D K L T R Q a else U

namespace Charts
variable (h : Charts D K L N T) (r : Table D K L N R)
include h

theorem above (q : Family D (prod K K) (prod K K) Q) (i : a ∈ L)
    (p : AE (ev T a) fun z => AE (ev Q z) fun w => left w = left z) :
    Above N (mix D (prod K K) (ev T a) Q) := by
  intro A t
  have m := h.zf
  have l := left_fn m
  have w := (h.base.parts t).1
  have z := h.list.atIndex i
  have v := (h.left_event i (p := fun i => i ∈ A) (by model)).mpr (AE.of_mem t)
  rw [mix_ae m z h.square q (by model)]
  exact (p.and z v).mono z fun _ b c => c.1.mono (q.atIndex b) fun _ _ y => y.symm ▸ c.2

include r

theorem family (u : IsMeasure D L U) (q : Family D (prod K K) (prod K K) Q) :
    Family D L L (rows D K L T R Q U) := by
  have m := h.zf
  have a := h.list.1
  have t : Fn D (readRow D K L T R Q) := r.read_fn.use
    ((mix_fn m h.square q.1).use (by model))
  have p := measures_internal m h.source
  have b := u.internal
  unfold rows
  apply family_graph m h.source
  · generalize readRow D K L T R Q = f at t ⊢
    model
  intro i _
  split
  · exact measures_iff.mp (by assumption)
  exact u

theorem row_iff (q : Family D (prod K K) (prod K K) Q) (i : a ∈ L)
    (p : AE (ev T a) fun z => AE (ev Q z) fun w => left w = left z)
    (t : A ∈ powers D L) (c : C ∈ powers D (prod K K)) (e : pair C A ∈ R) :
    A ∈ ev (rows D K L T R Q U) a ↔ AE (ev T a) fun z => C ∈ ev Q z := by
  have y := mixed h.zf (h.list.atIndex i) h.square q
  have l := h.above q i p
  have d : readRow D K L T R Q a ∈ measures D L := measures_iff.mpr (r.measure y l)
  rw [rows,ev_graph i,ite_eq_left d]
  exact (r.read_iff y l t c e).trans (mix_iff c)

end Charts

end
end VerificationMaster.Descent
