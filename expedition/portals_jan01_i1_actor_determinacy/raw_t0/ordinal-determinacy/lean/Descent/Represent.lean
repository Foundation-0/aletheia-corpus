import Descent.Book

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

omit h in
theorem some_rep (i x : Z) : (reps D K C H i x).Nonempty := by
  unfold reps
  split
  · rename_i e
    obtain ⟨f,y,_⟩ := e
    exact ⟨_,y⟩
  exact ⟨_,mem_singleton.mpr rfl⟩

theorem reg_rep (e : F ∈ reps D K C H i x) : F ∈ reg D K := by
  unfold reps at e
  split at e
  · exact (mem_sep.mp e).1
  exact (mem_singleton.mp e).symm ▸ h.nil_reg

omit h in
theorem represents (f : F ∈ reg D K) (e : a ∈ ev H a) :
    F ∈ reps D K C H a (label C H F a) := by
  have v : F ∈ common D K C H a (label C H F a) :=
    mem_sep.mpr ⟨f,e,(ite_eq_left e).symm⟩
  unfold reps
  rwa [ite_eq_left (show ∃ f ∈ common D K C H a (label C H F a), f = f from ⟨_,v,rfl⟩)]

theorem eqv (i : a ∈ K) (f : F ∈ reps D K C H a x) (g : G ∈ reps D K C H a x) :
    AE (ev H a) fun j => ev F j = ev G j := by
  unfold reps at f g
  split at f
  · rename_i r
    rw [ite_eq_left r] at g
    obtain ⟨b,d,u⟩ := mem_sep.mp f
    obtain ⟨t,_,v⟩ := mem_sep.mp g
    obtain ⟨j,w⟩ := mem_sep.mp b
    obtain ⟨l,z⟩ := mem_sep.mp t
    exact ((h.compress.2 _ (h.fibres.atIndex i) ⟨_,i,d⟩).2 _ j w _ l z).mp
      (u.trans v.symm)
  rename_i r
  rw [ite_eq_right r] at g
  rw [mem_singleton.mp f,mem_singleton.mp g]
  exact AE.of_all (h.fibres.atIndex i) fun _ _ => rfl

end Atlas

end
end VerificationMaster.Descent
