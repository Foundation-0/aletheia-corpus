import Descent.Represent
import Descent.Charts

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

def atCell (D K C H z : Z) := reps D K C H (left z) (right z)
def move (D K C H S : Z) := (prod K K).sep fun z =>
  ∃ f ∈ atCell D K C H z, AE (ev H (left z)) fun i => node f i ∈ S

theorem at_fn (m : ModelsZF D) (k : K ∈ D) (c : C ∈ D) (p : H ∈ D) :
    Fn D (atCell D K C H) := by
  have b := reg_old m k
  have n := nil_old m k
  have l := left_fn m
  have r : Fn D right := by unfold right; model
  unfold atCell reps common key
  model

theorem move_fn (m : ModelsZF D) (k : K ∈ D) (c : C ∈ D) (p : H ∈ D) :
    Fn D (move D K C H) := by
  have d := m.product k k
  have g := at_fn m k c p
  have l := left_fn m
  unfold move node
  generalize atCell D K C H = f at g ⊢
  model

namespace Atlas
variable (h : Atlas D K M N H C)
include h

theorem moved_on (s : S ∈ D) : move D K C H S ∈ powers D (prod K K) :=
  mem_powers.mpr ⟨(move_fn h.zf (dom h.last) h.compress.1 h.fibres.1).val s,sep_subset⟩

theorem move_iff (i : a ∈ K) (b : x ∈ K) (f : F ∈ reps D K C H a x) :
    pair a x ∈ move D K C H S ↔ AE (ev H a) fun j => node F j ∈ S := by
  rw [move,mem_sep,and_iff_right (pair_mem_prod.mpr ⟨i,b⟩),atCell,left_pair,right_pair]
  refine ⟨?_,fun z => ⟨_,f,z⟩⟩
  rintro ⟨g,e,d⟩
  have q := h.fibres.atIndex i
  exact ((h.eqv i f e).and q d).mono q (fun _ _ t => by unfold node; rw [t.1]; exact t.2)

theorem complement (s : S ∈ D) :
    move D K C H (prod K K \ S) = prod K K \ move D K C H S := by
  ext z
  by_cases b : z ∈ prod K K
  · obtain ⟨i,l,x,a,rfl⟩ := mem_prod.mp b
    obtain ⟨f,g⟩ := some_rep (D := D) (K := K) (C := C) (H := H) i x
    have q := h.fibres.atIndex l
    have m := h.zf
    have t := reg_typed (h.reg_rep g)
    have u := t.1
    rw [mem_sdiff,and_iff_right (pair_mem_prod.mpr ⟨l,a⟩),h.move_iff l a g,h.move_iff l a g]
    constructor
    · intro r e
      obtain ⟨_,_,d,y⟩ := (r.and q e).get q
      exact (mem_sdiff.mp d).2 y
    exact fun e => (AE.other e m q (by unfold node; model)).mono q fun _ j y =>
      mem_sdiff.mpr ⟨pair_mem_prod.mpr ⟨j,value t.2 j⟩,y⟩
  exact ⟨fun x => (b (mem_sep.mp x).1).elim,fun x => (b (mem_sdiff.mp x).1).elim⟩

end Atlas

end
end VerificationMaster.Descent
