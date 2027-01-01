import UniversalDet.LimitCutModel
import UniversalDet.LimitCuts

/-!
# From the exterior chain condition to the two cut estimates

Only Columns and LocalSubsets are needed from the collapse iteration
in addition to the structural properties in CutOrder. These assertions
concern each particular named prefix of the common outer generic.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

variable {Ω : Cardinal.{0}} {E : Ord → Z} {a b Θ K : Ord} {F g : Ord → Ord}
    {A S t P R : Z} {s : Presentation}

/-- The exterior chain condition at a good cut. -/
theorem Good.regularOrder {B : ℕ → Ord → Z} (h : Good Ω E a B F b) :
    RegularOrder b (B 0 b) (B 1 b) :=
  ⟨h.initial,h.inaccessible,h.chain⟩

theorem RegularOrder.large (o : RegularOrder b A S) : Ordinal.omega0 < b := by
  have h := o.inaccessible.aleph0_lt
  rwa [← Cardinal.ord_lt_ord,Cardinal.ord_aleph0,o.initial] at h

namespace PresentedFrame
variable (c : PresentedFrame s E g Θ K P R)

theorem bounded (h : CutOrder s (c.D c.κ) c.carrier c.relation b A S t)
    (o : RegularOrder (up c.π b) (c.π A) (c.π S)) :
    BoundedExtension (c.D c.κ) (PrefixWorld (c.D c.κ) c.G A) (c.G ∩ A) b := by
  have n : ModelsZF (c.π (c.D c.κ)) := by
    rw [c.collapse.stage _ c.frame.bound]
    exact c.collapse.tower.zf (c.collapse.below c.frame.bound)
  have d : Base (c.D c.κ) A S := ⟨c.presented.union.model,h.base⟩
  have gen := c.presented.prefix_generic h
  exact ⟨d.prefixExtension gen,d.model,h.high,h.limit,
    c.collapse.regular c.presented.ground n h.high d gen o⟩

theorem estimates (h : CutOrder s (c.D c.κ) c.carrier c.relation b A S t)
    (o : RegularOrder (up c.π b) (c.π A) (c.π S))
    (subs : LocalSubsets (c.D c.κ) (c.G ∩ A) b)
    (cols : Columns (c.D c.κ) (c.G ∩ A) b) :
    Estimates (c.D c.κ) c.G A b := by
  have he : up c.π Ordinal.omega0 = Ordinal.omega0 :=
    Ordinal.toZFSet_injective ((c.collapse.ord c.collapse.omega).symm.trans c.collapse.fix)
  have hb := c.collapse.left _ c.presented.ground h.high
  have hω := (c.collapse.lt c.collapse.omega hb).mpr (he.trans_lt o.large)
  have e := c.bounded h o
  exact ⟨e.model,e.zfc hω subs cols,e.names subs⟩

theorem cofinal_estimates {H : CutData} (cuts : c.Cuts H)
    (reg : ∀ b A S t, H b A S t → RegularOrder b A S)
    (locality : ∀ b < c.θ, ∀ A ∈ c.M, ∀ S ∈ c.M, ∀ t ∈ c.M,
      CutOrder s (c.D c.κ) c.carrier c.relation b A S t →
      H (up c.π b) (c.π A) (c.π S) (c.π t) →
      LocalSubsets (c.D c.κ) (c.G ∩ A) b ∧ Columns (c.D c.κ) (c.G ∩ A) b) :
    CofinalCuts s (c.D c.κ) c.G c.carrier c.relation := by
  apply c.cofinal cuts
  intro b hb A hA S hS t ht h k
  obtain ⟨subs,cols⟩ := locality b hb A hA S hS t ht h k
  exact c.estimates h (reg _ _ _ _ k) subs cols

end PresentedFrame
end
end UniversalDet.Limit
