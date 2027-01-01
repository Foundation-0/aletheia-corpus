import SieveInventory
import TransportCriterion

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


variable {p q : Z → Z}

structure Correspondence (W X Y : Z) (p q : Z → Z) : Prop where
  left : X ∈ W
  right : Y ∈ W
  toFn : Fn W p
  invFn : Fn W q
  forward : ∀ x ∈ X, p x ∈ Y
  back : ∀ y ∈ Y, q y ∈ X
  cancel : ∀ x ∈ X, q (p x) = x
  reverse : ∀ y ∈ Y, p (q y) = y

namespace Correspondence
theorem symm (e : Correspondence W X Y p q) : Correspondence W Y X q p :=
  ⟨e.right,e.left,e.invFn,e.toFn,e.back,e.forward,e.reverse,e.cancel⟩

theorem onto (e : Correspondence W X Y p q) (m : ModelsZF W) : ImageOf W X Y :=
  image_fn m e.left e.toFn e.forward (fun _ h => ⟨_,e.back _ h,e.reverse _ h⟩)

theorem push (e : Correspondence W X Y p q) (m : ModelsZF W) (v : IsMeasure W X V) :
    IsMeasure W Y (Boundary.push W Y V p) :=
  push_measure m v e.right e.toFn (.of_all v e.forward)

theorem pushed (e : Correspondence W X Y p q) (m : ModelsZF W) (v : IsMeasure W X V)
    {a : Z → Prop} (h : Pred W a) : AE (Boundary.push W Y V p) a ↔ AE V (fun i => a (p i)) :=
  push_event m v e.right e.toFn (.of_all v e.forward) h

theorem undo (e : Correspondence W X Y p q) (m : ModelsZF W) (v : IsMeasure W X V) :
    Boundary.push W X (Boundary.push W Y V p) q = V := by
  apply agree m (e.symm.push m (e.push m v)) v
  intro B t
  have h := (mem_sep.mp t).1
  have hb := (mem_powers.mp h).1
  have hq := e.invFn
  rw [push_iff h,e.pushed m v (by model)] at t
  obtain ⟨A,a,g⟩ := t
  exact v.upward _ a _ h (fun i b => e.cancel i ((v.parts a).2 b) ▸ g i b)

theorem send (e : Correspondence W X Y p q) (m : ModelsZF W) (v : IsMeasure W X V)
    (u : IsMeasure W I U) (h : ProductTest W I X U V) :
    ProductTest W I Y U (Boundary.push W Y V p) := by
  obtain ⟨Q,P,c⟩ := h
  have hp := e.toFn
  have hq := e.invFn
  have a := c.row.1
  have b := c.col.1
  have y : powers W Y ∈ W := m.power _ e.right
  let r := fun i => Boundary.push W Y (ev Q i) p
  let s := fun j => ev P (q j)
  have hr : Fn W r := by unfold r Boundary.push; model
  have hs : Fn W s := by unfold s; model
  refine ⟨_,_,family_graph m (dom u) hr (fun _ t => e.push m (c.row.atIndex t)),
    family_graph m e.right hs (fun _ t => c.col.atIndex (e.back _ t)),?_⟩
  intro B t
  have hb := (mem_powers.mp t).1
  have k := c.flip m u v (E := fun i j => pair i (p j) ∈ B) (by unfold Pred₂; model)
  refine Iff.trans (AE.congr u ?_) (k.trans ?_)
  · intro i hi
    have iw := m.trans _ (dom u) hi
    rw [ev_graph hi]
    exact e.pushed m (c.row.atIndex hi) (by model)
  · symm
    have g := graph_mem m e.right hs
    rw [e.pushed m v (by model)]
    apply AE.congr v
    intro j hj
    rw [ev_graph (e.forward _ hj)]
    unfold s
    rw [e.cancel _ hj]
end Correspondence


end
end SieveTransport
