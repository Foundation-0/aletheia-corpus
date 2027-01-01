import UniversalDet.LimitHomogeneous
import UniversalDet.CofinalCuts

/-!
# Descent of the actual structural cut interface

The smaller and larger named universes are related at all parameters
of the smaller one. The upper elementary cut may contain additional
parameters. Elementarity of the lower cut follows by composition.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Search.Code Forcing
variable {M N P R D A S t : Z} {π : Z → Z} {b : Ord} {s : Presentation}

theorem cut_elementary (e : Elementary (fun _ => False) M N π)
    (m : ModelsZF M) (n : N.IsTransitive) (hb : b.toZFSet ∈ M)
    (upper : Elementary (fun _ => False) (rankIn N (up π b)) N id) :
    Elementary (fun _ => False) (rankIn M b) M id := by
  have lower := Iteration.rank_restrict e m n hb
  have sub : rankIn M b ⊆ M := fun _ hx => (rankIn_iff.mp hx).1
  refine ⟨fun _ hx => sub hx,?_⟩
  intro k p v hv
  exact (lower.2 _ p v hv).trans ((upper.2 _ p _ (fun i => lower.maps (hv i))).trans
    (e.2 _ p v (fun i => sub (hv i))).symm)

theorem Map.cut (e : Map M N π) (hd : D ∈ M) (hp : P ∈ M) (hr : R ∈ M)
    (hb : b.toZFSet ∈ M) (ha : A ∈ M) (hs : S ∈ M) (ht : t ∈ M)
    (n : ModelsZF (π D))
    (h : CutOrder s (π D) (π P) (π R) (up π b) (π A) (π S) (π t)) :
    CutOrder s D P R b A S t := by
  have m := e.zf hd n
  have high : b.toZFSet ∈ D := (e.elem.mem hb hd).mpr (by rw [e.ord hb]; exact h.high)
  have ed := Iteration.restriction e.elem e.left e.right hd
  have image := Iteration.map_rankIn ed m n.trans high
  have hA := (e.elem.mem ha hd).mpr h.base.conditions
  have hS := (e.elem.mem hs hd).mpr h.base.order
  have b' := (e.laws_down ha hs (laws h.base)).order hA hS
  have union := e.union (s := s) (e.left _ hd (m.rank_mem high)) ha hs (laws h.base)
    (by rw [image]; exact h.union)
  obtain ⟨top,hom⟩ := e.weak hd ha hs ht m (m.trans _ hA) h.top h.hom
  exact ⟨high,(e.lim hb).mpr h.limit,cut_elementary ed m n.trans high h.elem,
    b',e.project hp hr ha hs h.proj,union,top,hom,(e.literal hd ha hs).mpr h.closed⟩

namespace PresentedFrame
variable {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord}
    (c : PresentedFrame s E g Θ K P R)

theorem cut (hb : b < c.θ) (ha : A ∈ c.M) (hs : S ∈ c.M) (ht : t ∈ c.M)
    (h : CutOrder s (E K) P R (up c.π b) (c.π A) (c.π S) (c.π t)) :
    CutOrder s (c.D c.κ) c.carrier c.relation b A S t := by
  apply c.collapse.cut c.presented.ground c.presented.order.conditions
    c.presented.order.order (c.collapse.mem hb) ha hs ht
  · rw [c.collapse.stage _ c.frame.bound]
    exact c.collapse.tower.zf (c.collapse.below c.frame.bound)
  · rwa [c.stage,c.carrier_eq,c.relation_eq]

theorem point_iff (i : Ord) : i < c.θ ↔ i.toZFSet ∈ c.D c.κ :=
  c.frame.tower.ords _ c.frame.bound i

include c in
theorem outer_iff (i : Ord) : i < Θ ↔ i.toZFSet ∈ E K := by
  have eq : K < Θ := c.point.symm.trans_lt (c.collapse.below c.frame.bound)
  exact c.collapse.tower.ords K eq i

end PresentedFrame
end
end UniversalDet.Limit
