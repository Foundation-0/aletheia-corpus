import Descent.Relations
import Descent.Retable
import Descent.Section

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

def Matches (D K L M B R : Z) (p q : Z → Z → Prop) :=
  ∀ a ∈ L, ∃ f ∈ reg D K, pair f a ∈ B ∧
    ∃ S ∈ powers D (prod K K), pair S (L.sep (p a)) ∈ R ∧
      AE M fun i => ∀ x ∈ K, pair i x ∈ S ↔ q (node f i) (pair i x)

def TwoSided (D K L M B R : Z) :=
  ∀ E ∈ powers D (prod L L), ∃ A ∈ D,
    Matches D K L M B R (fun x y => pair x y ∈ E) (fun i j => pair i j ∈ A) ∧
    Matches D K L M B R (fun y x => pair x y ∈ E) (fun j i => pair i j ∈ A)

namespace Atlas
variable (h : Atlas D K M N H C)
include h

theorem up {p : Z → Prop} (e : AE M p) : AE N fun i => AE (ev H i) p := by
  obtain ⟨S,b,w⟩ := e
  have m := h.zf
  have y := (h.first.parts b).1
  exact ((h.law (fun i => i ∈ S) (by model)).mp (AE.of_mem b)).mono h.last fun _ a u =>
    u.mono (h.fibres.atIndex a) (fun _ _ i => w _ i)

theorem lifted {p q : Z → Z → Prop} (v : Lifts D K C H p q)
    (f : F ∈ reg D K)
    (e : AE M fun i => ∀ x ∈ K, pair i x ∈ S ↔ p (node F i) (pair i x)) :
    AE N fun i => ∀ w ∈ prod K K, left w = left (liftPoint C H F i) →
      (w ∈ move D K C H S ↔ q (liftPoint C H F i) w) := by
  refine (h.earlier.and h.last (h.up e)).mono h.last ?_
  rintro i a ⟨t,l⟩ w b d
  obtain ⟨j,_,x,y,rfl⟩ := mem_prod.mp b
  rw [left_pair,(h.at_key f a).2] at d
  subst j
  obtain ⟨g,r⟩ := some_rep (D := D) (K := K) (C := C) (H := H) i x
  have u := (pair_mem_prod.mp (h.at_key f a).1).2
  have z := v i a _ u _ y F (represents f t) g r
  refine (h.move_iff a y r).trans (Iff.trans ?_ z.symm)
  have k := h.fibres.atIndex a
  exact AE.by_agreement k (l.mono k fun _ i p => p _ (value (reg_typed (h.reg_rep r)).2 i))

variable (w : Points D K L M B)
include w

theorem transport {q q' p : Z → Z → Prop} (u : Lifts D K C H q q')
    (l : Pred₂ D p) (e : Matches D K L M B R p q) :
    Sections D K L (setOfCharts D K L N H C B) (recode D K L C H R) p q' := by
  intro a i
  obtain ⟨f,b,d,S,x,y,z⟩ := e a i
  have m := h.zf
  have s : L.sep (p a) ∈ powers D L :=
    mem_powers.mpr ⟨Rel.sep m w.source (pin l (m.trans _ w.source i)),sep_subset⟩
  refine ⟨_,h.moved_on (mem_powers.mp x).1,h.into s x y,?_⟩
  rw [h.identifies w i b d]
  obtain ⟨A,r,t⟩ := h.lifted u b z
  have fn := point_fn m h.compress.1 h.fibres.1 (reg_typed b).1
  have g := im_mem m (h.last.parts r).1 fn
  refine ⟨_,(push_iff (mem_powers.mpr ⟨g,?_⟩)).mpr ?_,?_⟩
  · intro z j
    obtain ⟨_,v,rfl⟩ := im_iff.mp j
    exact (h.at_key b ((h.last.parts r).2 v)).1
  · exact (AE.of_mem r).mono h.last fun _ _ a => im_iff.mpr ⟨_,a,rfl⟩
  intro z j
  obtain ⟨_,v,rfl⟩ := im_iff.mp j
  exact t _ v

theorem transfer (e : TwoSided D K L M B R) :
    Binary D K L (setOfCharts D K L N H C B) (recode D K L C H R) := by
  intro E t
  obtain ⟨A,a,l,r⟩ := e _ t
  have m := h.zf
  have v := (mem_powers.mp t).1
  exact ⟨_,h.relocate_old a,h.transport w (h.realization A)
    (p := fun x y => pair x y ∈ E) (by unfold Pred₂; model) l,
    h.transport w (h.realization A).swap
      (p := fun y x => pair x y ∈ E) (by unfold Pred₂; model) r⟩

end Atlas

end
end VerificationMaster.Descent
