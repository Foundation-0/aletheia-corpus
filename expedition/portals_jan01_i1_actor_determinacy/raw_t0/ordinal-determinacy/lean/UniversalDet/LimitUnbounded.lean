import UniversalDet.LimitExtend

/-!
# One class of extendibles working in every restoration

No generic-dependent choice of critical point, uncollapse, cut, or
iteration structure is used. Only the images of the lifted graphs
and the resulting target ranks are allowed to vary with the generic.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing

def CriticalLinks (θ : Ord) (D : Z) (B : Ord → Prop) (δ : Ord) : Prop :=
  δ < θ ∧ B δ ∧ ∀ η < θ, ∃ b > η, ∃ c d,
    δ < b ∧ b < c ∧ c < d ∧ d < θ ∧ B b ∧ B c ∧ B d ∧
      ∃ j, Seed.Link D (rankIn D b) (rankIn D d) δ c j

namespace PresentedFrame
variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord}
    {P R G : Z} {B : Ord → Prop} {δ : Ord}
    (c : PresentedFrame s E g Θ K P R)

def restore (gen : Generic c.M c.carrier c.relation G) : PresentedFrame s E g Θ K P R :=
  {c with G := G, presented := {c.presented with generic := gen}}

theorem extendible (links : c.HasLinks B) (w : c.Structured B)
    (l : CriticalLinks c.θ (c.D c.κ) B δ) :
    ExtendibleIn (extension (c.D c.κ) c.G) δ := by
  have cuts := c.all_cuts links w
  have high (η : Ord) (hη : η < c.θ) : LiftedWitness (extension (c.D c.κ) c.G) δ η := by
    obtain ⟨b,lt,m,d,hb,hm,hd,dt,kb,_,kd,j,r⟩ := l.2.2 η hη
    have bt := (hm.trans hd).trans dt
    obtain ⟨A,S,t,u⟩ := links.2 _ bt kb
    obtain ⟨X,Y,z,v⟩ := links.2 _ dt kd
    exact c.lift cuts l.2.1 kb kd lt hb hm hd r u v
      (w b bt kb _ _ _ u) (w d dt kd _ _ _ v)
  obtain ⟨b,lt,A,S,t,u,k⟩ := cuts δ ((c.point_iff δ).mp l.1)
  have res := c.presented.result u k
  have m : ModelsZF (rankIn (extension (c.D c.κ) c.G) b) := by
    rw [← res.2.1]
    exact k.cut.1
  have card := (high b ((c.point_iff b).mpr u.high)).cardinal res.1.1
    (c.presented.sub u.high) lt m res.2.2.1
  exact ⟨card.1,card.2,fun η _ hη => high η ((c.point_iff η).mpr (c.presented.ordinals hη))⟩

theorem unbounded (links : c.HasLinks B) (w : c.Structured B) :
    UnboundedExtendibles (extension (c.D c.κ) c.G) := by
  intro α hα
  obtain ⟨δ,lt,l⟩ := links.1 α ((c.point_iff _).mpr (c.presented.ordinals hα))
  exact ⟨δ,lt,c.extendible links w l⟩

theorem common (links : c.HasLinks B) (w : c.Structured B)
    {α : Ord} (ha : α.toZFSet ∈ c.D c.κ) :
    ∃ δ > α, δ.toZFSet ∈ c.D c.κ ∧ B δ ∧ ∃ A S t, c.Cut δ A S t ∧
      ∀ H, Generic c.M c.carrier c.relation H →
        ExtendibleIn (extension (c.D c.κ) H) δ ∧ Estimates (c.D c.κ) H A δ := by
  obtain ⟨i,lt,l⟩ := links.1 α ((c.point_iff _).mpr ha)
  obtain ⟨A,S,t,h⟩ := links.2 i l.1 l.2.1
  refine ⟨i,lt,h.high,l.2.1,A,S,t,h,?_⟩
  intro H gen
  exact ⟨(c.restore gen).extendible links w l,(c.restore gen).structure_estimates h
    (w _ l.1 l.2.1 _ _ _ h) l.2.1⟩

end PresentedFrame
end
end UniversalDet.Limit
