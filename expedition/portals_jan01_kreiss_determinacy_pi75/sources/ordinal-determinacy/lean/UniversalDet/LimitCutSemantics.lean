import UniversalDet.LimitAction

/-!
# Truth and names in all generic extensions at a linked cut

The transformed generic need only be generic for the internal ground.
All uses of the exterior chain condition here are via the uncollapse
of the order. The unbounded class generic need not belong to its own
extension, but its intersection with any ground set does.
-/
namespace UniversalDet
noncomputable section
open ZFSet Forcing
variable {s : Forcing.Presentation} {D U G P R A S t : Z} {b : Ord}

theorem Forcing.Presented.partial_mem (u : Presented s U D G P R)
    (cuts : CofinalCuts s D G P R) (hA : A ∈ D) : G ∩ A ∈ extension D G := by
  have m := u.union.model
  obtain ⟨i,hi,X,Y,z,h,k⟩ := cuts _ (m.rankOrdinal hA)
  have o : Base D X Y := ⟨m,h.base⟩
  have gen := u.prefix_generic h
  have eq : G ∩ A = (G ∩ X) ∩ A := by
    ext p
    rw [mem_inter,mem_inter]
    refine ⟨fun k => ⟨?_,k.2⟩,fun k => ⟨(mem_inter.mp k.1).1,k.2⟩⟩
    exact (u.restrict h p (rankIn_iff.mpr
      ⟨m.trans _ hA k.2,(rank_lt_of_mem k.2).trans hi⟩)).mpr k.1
  have e : G ∩ A ∈ rankIn (PrefixWorld D G X) i := by
    apply rankIn_iff.mpr
    refine ⟨?_,(rank_mono (show G ∩ A ⊆ A from fun _ p => (mem_inter.mp p).2)).trans_lt hi⟩
    rw [eq]
    exact k.model.intersection (o.generic_mem gen) (o.ground gen hA)
  rw [(u.result h k).2.1] at e
  exact (rankIn_iff.mp e).1

namespace Limit
variable {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord} {B : Ord → Prop}

/-- Remaining structural iteration interface at a bounded order.
Q may be the subtype of the actual set of condition codes. -/
def Realization (D A S : Z) (i : Ord) (B : Ord → Prop) :=
  ∃ (Q : Type 1) (_ : Preorder Q) (T : Iteration.Frame Ord Q Z Z)
    (C : Iteration.Frame.Coding D T) (a : Iteration.Frame.Alphabet C)
    (worlds : Iteration.Frame.Tower C) (γ : Ord → Ord),
    Nonempty (Iteration.Frame.Concrete a worlds γ B) ∧
      T.endPt = i ∧ C.poset = A ∧ a.relation = S

namespace PresentedFrame
variable (c : PresentedFrame s E g Θ K P R)

def Structured (B : Ord → Prop) :=
  ∀ i < c.θ, B i → ∀ A S t, c.Cut i A S t → Realization (c.D c.κ) A S i B

theorem structure_estimates (h : c.Cut b A S t)
    (w : Realization (c.D c.κ) A S b B) (good : B b) :
    Estimates (c.D c.κ) c.G A b := by
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := w
  obtain ⟨subs,cols⟩ := r.local_data good (c.presented.prefix_generic h.toCutOrder)
  exact c.estimates h.toCutOrder h.regular subs cols

theorem all_cuts (links : c.HasLinks B) (w : c.Structured B) :
    CofinalCuts s (c.D c.κ) c.G c.carrier c.relation := by
  intro i hi
  obtain ⟨k,lt,hk,good,X,Y,z,h⟩ := c.cofinal_orders links i ((c.point_iff _).mpr hi)
  exact ⟨k,lt,X,Y,z,h.toCutOrder,c.structure_estimates h (w k hk good _ _ _ h) good⟩

theorem semantics (h : c.Cut b A S t)
    (w : Realization (c.D c.κ) A S b B) (good : B b)
    (gen : Generic (c.D c.κ) A S G) :
    Iteration.CutSemantics s.code.uniform (c.D c.κ) G (extension (c.D c.κ) G) b := by
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := w
  have n : ModelsZF (c.π (c.D c.κ)) := by
    rw [c.collapse.stage _ c.frame.bound]
    exact c.collapse.tower.zf (c.collapse.below c.frame.bound)
  have d : Base (c.D c.κ) C.poset a.relation := ⟨r.model,h.base⟩
  have e : BoundedExtension (c.D c.κ) (extension (c.D c.κ) G) G T.endPt :=
    ⟨d.prefixExtension gen,d.model,h.high,h.limit,
      c.collapse.regular c.presented.ground n h.high d gen h.regular⟩
  have names := e.names (r.local_data good gen).1
  exact ⟨names,h.union.truth r.model.trans r.model.sep (r.model.rank_mem h.high)
    h.base gen names⟩

end PresentedFrame
end Limit
end
end UniversalDet
