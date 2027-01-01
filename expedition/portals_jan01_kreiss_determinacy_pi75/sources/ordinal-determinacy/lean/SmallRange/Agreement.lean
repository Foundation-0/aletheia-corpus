import SmallRange.Preserve

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Construct
namespace Frame
variable (w : Frame M I K U)
include w

def Aligned (_w : Frame M I K U) : Prop :=
  ∀ α : Ord, α.toZFSet ∈ M → _w.up α.toZFSet = _w.full.up α.toZFSet

theorem all_equal (a : A ∈ M) (h : M = L M A) (e : w.up A = w.full.up A)
    (t : w.Aligned) (b : x ∈ M) : w.up x = w.full.up x := by
  have l : x ∈ L M A := by rw [← h]; exact b
  obtain ⟨α,u,v⟩ := (mem_section w.model w.model.empty a).mp l
  clear l
  induction α using WellFoundedLT.induction generalizing x with
  | ind α ih =>
    rcases mem_stage.mp v with j|⟨β,d,s,n,p,r,q,y⟩
    · exact (notMem_empty _ j).elim
    have z := Limit.Packing.low w.model u d
    have j := (stage_value w.model w.model.empty a z).1
    have z' : InModel M r := fun i => w.model.trans _ j (q i)
    have ar : w.up ∘ r = w.full.up ∘ r :=
      funext fun i => ih β d (z' i) z (q i)
    have g : Defined (stage ∅ A β) A x p r := ⟨fun _ k => s k,y⟩
    have fixed := w.take_def j a b z' g
    rw [w.take_layer a z,e,t _ z,ar,← w.full.take_layer a z] at fixed
    exact fixed.unique (w.full.take_def j a b z' g)

theorem at_link {H : Z} (h : H ∈ M) (f : Rep M I K F) (g : Rep M I K G)
    (r : ∀ i ∈ I, pair (ev F i) (ev G i) ∈ H) : pair (w.valueOf F) (w.valueOf G) ∈ w.up H := by
  have c : Expressible (fun _ (v : Fin 3 → Z) => pair (v 0) (v 1) ∈ v 2) := by firstOrder
  obtain ⟨p,t⟩ := c
  let a : Fin 3 → Z := ![F,G,con I H]
  have ar (i : Fin 3) : Rep M I K (a i) := by
    fin_cases i; exact f; exact g; exact w.constant h
  have d : InModel w.target (w.valueOf ∘ a) := fun j => w.in_target (w.node (ar j))
  apply (t _ w.trans (fun _ => False) _ d).mp
  apply (w.los p a ar).mpr
  apply AE.of_all w.law
  intro i u
  have k : InModel M (read a i) := fun j => (ar j).at u
  apply (t _ w.model.trans (fun _ => False) _ k).mpr
  change pair (ev F i) (ev G i) ∈ ev (con I H) i
  rw [at_con u]; exact r _ u

theorem enumerate (r : Regular M K) (f : Rep M I K F) :
    ∃ H ∈ M, UniqueValues H ∧ ∃ G, Rep M I K G ∧ w.valueOf G ∈ w.up K ∧
      ∀ i ∈ I, pair (ev G i) (ev F i) ∈ H := by
  obtain ⟨b,p,H,h,v,t⟩ := f.few.resolve_left r.nonzero
  have m := w.model
  have d := m.trans _ w.index p
  obtain ⟨s⟩ := selection_exists m w.zfc.2 d
  let C := fun i => b.sep fun j => pair j (ev F i) ∈ H
  have u := f.old
  have e := s.member
  have c : Fn M C := by unfold C; model
  let j := fun i => ev s.graph (C i)
  have q : Fn M j := Tm.app m (Tm.const e) c
  have a (i : Z) (l : i ∈ I) : j i ∈ C i := by
    obtain ⟨j,k,o⟩ := t _ (im_iff.mpr ⟨i,l,rfl⟩)
    exact SC.selection s (c.val (m.trans _ w.dom l)) sep_subset ⟨_,mem_sep.mpr ⟨k,o⟩⟩
  have g := w.factors f q (by intro i _ k _ y; unfold j C; rw [y])
  refine ⟨_,h,v,_,g,(w.belongs g w.index).mpr (.of_all w.law ?_),?_⟩
  · intro i l
    rw [ev_graph l]
    exact r.ordinal.isTransitive _ p (mem_sep.mp (a _ l)).1
  intro i l
  rw [ev_graph l]
  exact (mem_sep.mp (a _ l)).2

theorem all_fixed (r : Regular M K) (e : ∀ x ∈ M, w.up x = w.full.up x)
    (f : Rep M I K F) : w.valueOf F = w.full.valueOf F := by
  obtain ⟨H,h,t,G,g,l,b⟩ := w.enumerate r f
  have z := w.at_link h g f b
  rw [e _ h,w.fixed r g l] at z
  exact (w.full.elem.unique w.model.trans w.full.trans h t) z
    (w.full.at_link h (lift g) (lift f) b)
end Frame

end
end VerificationMaster.SmallRange
