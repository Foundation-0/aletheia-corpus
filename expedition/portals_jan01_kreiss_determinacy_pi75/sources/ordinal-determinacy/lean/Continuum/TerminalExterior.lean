import Continuum.ReflectUp

/- Strengthen the read-only lifting calculation at a reflecting cut.
   Keep the full graph before restricting to an arbitrary lower rank. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

theorem Supply.large (u : Supply D) : UnboundedExtendibles D := by
  intro α k
  obtain ⟨δ,l,w,_⟩ := u _ k
  exact ⟨δ,l,w.2⟩

theorem Supply.up (u : Supply D) (f : Base D P R) (g : Generic D P R G) :
    Supply V₁ := by
  intro α k
  obtain ⟨κ,l,p,r,y⟩ := High.above_order f u.large (Successor.old_ordinal f k)
  obtain ⟨δ,i,w,h⟩ := u _ y.2.1.1
  have a := p.trans i
  have b := r.trans i
  refine ⟨δ,l.trans i,⟨reflect_up w.1 f g a b,High.preserved f g u.large w.2 a b⟩,?_⟩
  intro η j
  obtain ⟨β,t,c,d,n,s,e,m,z,q,v⟩ := h _ (Successor.old_ordinal f j)
  obtain ⟨q',v',_⟩ := lift_link f g a b n s m z v
  exact ⟨β,t,c,d,n,s,e,f.ground g m,f.ground g z,q',v'⟩

variable {Ω : Cardinal.{0}}

theorem exterior (u : Integration.Joint Ω M N D) (s₀ : Supply D)
    (f : Base D P R) (g : Generic D P R G) :
    ModelsZFC V₁ ∧ (V₁ : Set Z).Countable ∧ UnboundedExtendibles V₁ ∧
    DC (Berkeley.N V₁).carrier ∧ Weak.Universal (Berkeley.N V₁).carrier ∧ Supply V₁ := by
  obtain ⟨v,c,l,d,t⟩ := Invariance.terminal u f g
  exact ⟨v,c,l,d,t,s₀.up f g⟩

end
end CanonicalContinuum.Reuse
