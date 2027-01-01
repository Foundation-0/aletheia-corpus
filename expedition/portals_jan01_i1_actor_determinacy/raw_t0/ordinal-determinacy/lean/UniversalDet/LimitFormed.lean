import UniversalDet.LimitSection
import UniversalDet.LimitLaw

/-!
# The countable iteration data at the reflecting ranks

The first-order order formula uniquely identifies both the carrier
and the relation of a reflected cut. Consequently it suffices to
present just one bounded iteration at each reflected ordinal of the
countable ground. The construction need not mention an exterior
uncollapse, an eventual class generic, or the chosen lift witnesses.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing Search.Code
variable {s : Presentation} {D P R A S X Y t : Z} {B B' : Ord → Prop} {i : Ord}

theorem Realization.base (w : Realization D A S i B) : GroundOrder D A S := by
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := w
  exact a.groundOrder r.model

theorem Realization.restrict (w : Realization D A S i B)
    (inc : ∀ k ≤ i, B' k → B k) : Realization D A S i B' := by
  obtain ⟨Q,inst,T,C,a,worlds,γ,⟨r⟩,rfl,rfl,rfl⟩ := w
  exact ⟨Q,inst,T,C,a,worlds,γ,⟨{r with direct := fun k hk h => r.direct k hk (inc k hk h)}⟩,
    rfl,rfl,rfl⟩

structure FormedAt (s : Presentation) (D : Z) (i : Ord) (A S : Z) : Prop where
  small : A ⊆ rankIn D i
  order : ∀ p ∈ rankIn D i, ∀ q ∈ rankIn D i, s.le D p q ↔ relates S p q
  iteration : Realization D A S i (Reflected D)

def Formed (s : Presentation) (D : Z) : Prop :=
  ∀ i, Reflected D i → ∃ A S, FormedAt s D i A S

theorem formed_at (u : UnionOrder s D P R)
    (low : A ⊆ rankIn D i) (all : ∀ x ∈ P, x.rank < i → x ∈ A)
    (restricts : ∀ p ∈ A, ∀ q ∈ A, relates R p q ↔ relates S p q)
    (l : Laws P R) (w : Realization D A S i (Reflected D)) : FormedAt s D i A S := by
  refine ⟨low,?_,w⟩
  intro p hp q hq
  rw [u.order _ (rankIn_iff.mp hp).1 _ (rankIn_iff.mp hq).1]
  constructor
  · intro h
    obtain ⟨a,b⟩ := pair_mem_prod.mp (l.1 h)
    exact (restricts _ (all _ a (rankIn_iff.mp hp).2) _ (all _ b (rankIn_iff.mp hq).2)).mp h
  · intro h
    obtain ⟨a,b⟩ := pair_mem_prod.mp (w.base.domain h)
    exact (restricts _ a _ b).mpr h

theorem FormedAt.identify (w : FormedAt s D i X Y)
    (m : ModelsZF D) (h : CutOrder s D P R i A S t) : X = A ∧ Y = S := by
  have b := w.iteration.base
  have eq (p : Z) (hp : p ∈ rankIn D i) (q : Z) (hq : q ∈ rankIn D i) :
      relates Y p q ↔ relates S p q :=
    (w.order p hp q hq).symm.trans ((binary_down h.elem h.union.model.trans m.trans
      s.order hp hq).symm.trans (h.union.order p hp q hq))
  refine ⟨?_,?_⟩
  · ext p
    constructor
    · intro hp
      exact (pair_mem_prod.mp (h.base.domain
        ((eq _ (w.small hp) _ (w.small hp)).mp (b.refl _ hp)))).1
    · intro hp
      exact (pair_mem_prod.mp (b.domain
        ((eq _ (h.union.small hp) _ (h.union.small hp)).mpr (h.base.refl _ hp)))).1
  · ext z
    constructor
    · intro hz
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (b.domain hz)
      exact (eq _ (w.small hp) _ (w.small hq)).mp hz
    · intro hz
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp (h.base.domain hz)
      exact (eq _ (h.union.small hp) _ (h.union.small hq)).mpr hz

namespace PresentedFrame
variable {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord}
    (c : PresentedFrame s E g Θ K P R)

theorem structured_of (formed : Formed s (c.D c.κ))
    (good : ∀ i < c.θ, B i → Reflected (c.D c.κ) i) :
    c.Structured B := by
  intro i hi h A S t u
  obtain ⟨X,Y,w⟩ := formed _ (good _ hi h)
  obtain ⟨rfl,rfl⟩ := w.identify c.presented.union.model u.toCutOrder
  exact w.iteration.restrict (fun _ hk => good _ (hk.trans_lt hi))

end PresentedFrame
end
end UniversalDet.Limit
