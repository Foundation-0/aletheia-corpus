import Descent.Rename

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

namespace Atlas
variable (h : Atlas D K M N H C)
include h

theorem no_point (t : E ∈ traces D (prod K K))
    (d : ∀ X ∈ E, move D K C H X ∈ B)
    (p : AE M fun i => ¬ ∃ z ∈ prod K K, left z = i ∧ ∀ X ∈ E, z ∈ X) :
    AE N fun i => ¬ ∃ z ∈ prod K K, left z = i ∧ ∀ X ∈ B, z ∈ X := by
  have m := h.zf
  have u := (countable_parts t).1
  have b := left_fn m
  have y := m.product (dom h.last) (dom h.last)
  rw [h.law _ (by model)] at p
  refine p.mono h.last ?_
  rintro i l e ⟨z,c,v,q⟩
  obtain ⟨j,a,x,g,rfl⟩ := mem_prod.mp c
  rw [left_pair] at v
  subst j
  obtain ⟨f,w⟩ := some_rep (D := D) (K := K) (C := C) (H := H) i x
  have k := reg_typed (h.reg_rep w)
  have f' := k.1
  have n := h.fibres.atIndex l
  have r := AE.count m n t (P := fun X j => node f j ∈ X) (by unfold node; model)
    (fun _ a => (h.move_iff l g w).mp (q _ (d _ a)))
  obtain ⟨j,hj,z,r⟩ := (e.and n r).get n
  exact z ⟨_,pair_mem_prod.mpr ⟨hj,value k.2 hj⟩,left_pair,r⟩

theorem retable (r : Table D K L M R) : Table D K L N (recode D K L C H R) := by
  have m := h.zf
  refine ⟨m,r.dc,h.last,r.source,h.recoded r.source r.table,?_,?_,?_⟩
  · intro A a
    obtain ⟨B,b,y⟩ := r.total A a
    exact ⟨_,h.moved_on (mem_powers.mp b).1,h.into a b y⟩
  · intro A a X _ x
    obtain ⟨B,b,y,rfl⟩ := source x
    have k := dom h.last
    rw [← h.complement (mem_powers.mp b).1]
    exact h.into (mem_powers.mpr ⟨m.difference r.source (mem_powers.mp a).1,
      fun _ e => (mem_sdiff.mp e).1⟩)
      (mem_powers.mpr ⟨m.difference (m.product k k) (mem_powers.mp b).1,fun _ e =>
        (mem_sdiff.mp e).1⟩) (r.neg _ a _ b y)
  intro A a B b v z
  obtain ⟨E,t,j,d⟩ := h.descend_list r a b v
  exact h.no_point t d (r.empty _ a _ t j z)

end Atlas

end
end VerificationMaster.Descent
