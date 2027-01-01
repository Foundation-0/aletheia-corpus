import Continuum.LiftedLink

/- Strengthen the read-only lifting calculation at a reflecting cut.
   Keep the full graph before restricting to an arbitrary lower rank. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

variable {E : Ord → Z} {g : Ord → Ord} {Θ k : Ord}
    {c : PresentedFrame s E g Θ k P R}
local notation "L₀" => c.D c.κ
local notation "L₁" => extension L₀ c.G

def Good (W : Z) (δ : Ord) := Reflects W δ ∧ ExtendibleIn W δ

def Supply (W : Z) :=
  ∀ α : Ord, α.toZFSet ∈ W → ∃ δ > α, Good W δ ∧
    ∀ η : Ord, η.toZFSet ∈ W → ∃ b > η, ∃ jmp d, δ < b ∧ b < jmp ∧ jmp < d ∧
      b.toZFSet ∈ W ∧ d.toZFSet ∈ W ∧ ∃ j, Seed.Link W (rankIn W b) (rankIn W d) δ jmp j

theorem supply (w : c.Supported B) : Supply L₁ := by
  intro α a
  have u := c.presented
  obtain ⟨δ,h,k,o,t⟩ := w.links.1 α ((c.point_iff _).mpr (u.ordinals a))
  obtain ⟨A,S,t₀,v⟩ := w.links.2 δ k o
  have e := c.structure_estimates v (w.structured _ k o _ _ _ v) o
  refine ⟨δ,h,⟨reflected u v.toCutOrder e,
    c.extendible w.links w.structured ⟨k,o,t⟩⟩,?_⟩
  intro η i
  obtain ⟨b,y,jmp,d,l,n,r,d',s,_,m,j,f⟩ := t η ((c.point_iff _).mpr (u.ordinals i))
  have b' := (n.trans r).trans d'
  obtain ⟨X,Y,z,x⟩ := w.links.2 _ b' s
  obtain ⟨P,R,p,q⟩ := w.links.2 _ d' m
  have a' := w.structured _ b' s _ _ _ x
  have h' := w.structured _ d' m _ _ _ q
  obtain ⟨j',j'',_⟩ := full_link u w.cuts o s l n r f x.toCutOrder q.toCutOrder
    (c.structure_estimates x a' s) (c.structure_estimates q h' m)
    h' (fun _ g => c.semantics q h' m g)
  exact ⟨b,y,jmp,d,l,n,r,u.sub x.high,u.sub q.high,j',j''⟩

end
end CanonicalContinuum.Reuse
