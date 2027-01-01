import SieveInventory
import TransportIso

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


variable {p q : Z → Z}

namespace Correspondence
local notation "C" => CountableIn
def lift (p : Z → Z) (a : Z) := im a p

theorem lift_fn (m : ModelsZF W) (hp : Fn W p) : Fn W (lift p) := by
  unfold Fn lift
  apply Tm.image m (Tm.var ())
  exact hp.use (Tm.var none)

theorem lift_old (e : Correspondence W X Y p q) (m : ModelsZF W) (t : A ∈ C W X) :
    lift p A ∈ C W Y := by
  have a := im_count m t e.toFn
  refine mem_sep.mpr ⟨mem_powers.mpr ⟨(countable_parts a).1,?_⟩,(mem_sep.mp a).2⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := im_iff.mp hy
  exact e.forward _ ((countable_parts t).2 hx)

theorem lift_cancel (e : Correspondence W X Y p q) (t : A ∈ C W X) :
    lift q (lift p A) = A := by
  ext x
  rw [lift,im_iff]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨x,a,rfl⟩ := im_iff.mp h
    rw [e.cancel _ ((countable_parts t).2 a)]
    exact a
  · intro a
    exact ⟨_,im_iff.mpr ⟨_,a,rfl⟩,e.cancel _ ((countable_parts t).2 a)⟩

theorem sample (e : Correspondence W X Y p q) (m : ModelsZF W) :
    Correspondence W (C W X) (C W Y) (lift p) (lift q) :=
  ⟨countable_in m e.left,countable_in m e.right,lift_fn m e.toFn,lift_fn m e.invFn,
    fun _ => e.lift_old m,fun _ => e.symm.lift_old m,
    fun _ => e.lift_cancel,fun _ => e.symm.lift_cancel⟩

theorem fine (e : Correspondence W X Y p q) (m : ModelsZF W) (v : FineMeasure W X V) :
    FineMeasure W Y (Boundary.push W (C W Y) V (lift p)) := by
  have d := e.sample m
  have w := d.push m v.measure
  have h := d.right
  have l := d.toFn
  have a := e.toFn
  refine ⟨w,?_,?_⟩
  · intro y hy
    have o := m.trans _ e.right hy
    apply (push_iff (mem_powers.mpr ⟨Rel.sep m h (p := fun s => y ∈ s) (by model),sep_subset⟩)).mpr
    apply (AE.of_mem (v.fine _ (e.back _ hy))).mono v.measure
    exact fun s hs t => mem_sep.mpr ⟨d.forward _ hs,im_iff.mpr ⟨_,(mem_sep.mp t).2,e.reverse _ hy⟩⟩
  · intro F hf f
    have b : AE V (fun s => ∀ x ∈ s, lift p s ∈ ev F (p x)) := by
      apply diag m e.left v (by unfold Pred₂; model)
      intro x hx
      exact (mem_sep.mp (value f (e.forward _ hx))).2
    have k := diagonal_mem m e.right w.internal hf
    apply (push_iff (mem_powers.mpr ⟨k,sep_subset⟩)).mpr
    apply b.mono v.measure
    intro s hs r
    refine mem_sep.mpr ⟨d.forward _ hs,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := im_iff.mp hy
    have py := e.forward _ ((countable_parts hs).2 hx)
    exact ⟨_,value f py,entry f py,r x hx⟩

theorem via (e : Correspondence W X Y p q) (m : ModelsZF W) (u : IsMeasure W I U)
    (v : IsMeasure W X V) (h : ImageOf W A X) (ha : A ∈ W)
    (z : Criterion W I U A Y (Boundary.push W Y V p)) : Criterion W I U A X V :=
  Boundary.criterion m u v ha h (fun t => z.2.1.mp (e.send m v u t))
end Correspondence


end
end SieveTransport
