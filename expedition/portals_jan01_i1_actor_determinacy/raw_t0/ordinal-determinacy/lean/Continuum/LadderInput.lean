import Continuum.Adequate

/- Reflect to the parameter-free inner world before restricting the graph. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

def Rich (W : Z) (δ : Ord) := Good W δ ∧
  ∀ η : Ord, η.toZFSet ∈ W → ∃ b > η, ∃ jmp d, δ < b ∧ b < jmp ∧ jmp < d ∧
    b.toZFSet ∈ W ∧ d.toZFSet ∈ W ∧ ∃ j, Seed.Link W (rankIn W b) (rankIn W d) δ jmp j

structure LadderInput (W K : Z) (ρ τ : Ord) : Prop extends InnerWorld W K where
  supply : Supply W
  width : ρ.toZFSet ∈ W
  bound : τ.toZFSet ∈ W
  graphs : ∀ i : Ord, i.toZFSet ∈ W → Long.Graphs W (Berkeley.N W).carrier K ρ τ i

namespace LadderInput
variable (a : LadderInput W K ρ τ)
include a

theorem many : UnboundedSupercompacts W := by
  intro α h
  obtain ⟨δ,x,i,_⟩ := a.supply _ h
  exact ⟨δ,x,(i.high a.outer.1).2⟩

theorem above (h : α.toZFSet ∈ W) : ∃ δ > α, ρ < δ ∧ τ < δ ∧ Rich W δ := by
  obtain ⟨δ,x,r⟩ := a.supply _ (Width.max_mem h (Width.max_mem a.width a.bound))
  simp only [max_lt_iff] at x
  exact ⟨δ,x.1,x.2.1,x.2.2,r⟩

theorem jump (r : Rich W δ) (p : ρ < δ) (q : τ < δ) (x : HighCut W η) (h : δ < η) :
    ∃ b jmp d j, η < b ∧ b < jmp ∧ jmp < Limit.up j η ∧
      Seed.Link W (rankIn W b) (rankIn W d) δ jmp j ∧
      Seed.Link K (rankIn K η) (rankIn K (Limit.up j η)) δ jmp j := by
  obtain ⟨i,t,s,g⟩ := a.graphs _ x.1.1
  obtain ⟨b,e,jmp,d,_,z,_,k,_,j,l⟩ := r.2 _ t
  have y := s.trans_lt e
  have tag := tagged l k z r.1.2.1
  have st := inner (Berkeley.describes a.outer.1) l.leftCut (combined l)
  have gr := g _ _ _ _ _ _ p q e tag l.graph
    (fun _ v u => st.maps (rankIn_iff.mpr ⟨u,(rankIn_iff.mp v).2⟩))
    (fun _ v u => (a.toInnerWorld.map l).maps (rankIn_iff.mpr ⟨u,(rankIn_iff.mp v).2⟩))
  have link := a.toInnerWorld.link l x (sends l a.many x y) h y z gr.1
  exact ⟨b,jmp,d,j,y,z,(Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp link.high).2,l,link⟩

theorem critical (r : Rich W δ) (p : ρ < δ) (q : τ < δ) :
    CriticalLinks K.rank K (HighCut W) δ := by
  have i := r.1.high a.outer.1
  refine ⟨(points a.model).mpr (a.ords _ i.1.1),i,?_⟩
  intro α k
  obtain ⟨η,y,u,_⟩ := a.supply _ (Width.max_mem i.1.1 (a.sub ((points a.model).mp k)))
  have h := max_lt_iff.mp y
  have x := u.high a.outer.1
  obtain ⟨b,jmp,d,j,w,z,v,l,m⟩ := a.jump r p q x h.1
  have e := sends l a.many x w
  exact ⟨η,h.2,jmp,_,h.1,w.trans z,v,(points a.model).mpr (a.ords _ e.1.1),
    x,higher l a.many i,e,j,m⟩

theorem adequate (r : Rich W δ) (p : ρ < δ) (q : τ < δ) : Adequate W K δ :=
  ⟨r.1.high a.outer.1,fun _ f => f _ (a.critical r p q)⟩

theorem links : RankLinks K.rank K (Adequate W K) := by
  intro α t
  obtain ⟨δ,y,p,q,r⟩ := a.above (a.sub ((points a.model).mp t))
  have x := a.adequate r p q
  refine ⟨δ,y,(points a.model).mpr (a.ords _ x.1.1.1),x,?_⟩
  intro β h
  obtain ⟨η,k,f,o,m⟩ := a.above (Width.max_mem x.1.1.1 (a.sub ((points a.model).mp h)))
  have z := max_lt_iff.mp k
  have v := a.adequate m f o
  obtain ⟨b,jmp,d,j,s,i,u,l,link⟩ := a.jump r p q v.1 z.1
  have e := moves_adequate a.toInnerWorld l a.many v s
  have g := moves_adequate a.toInnerWorld l a.many x (z.1.trans s)
  rw [Limit.up,l.height,Ordinal.rank_toZFSet] at g
  exact ⟨η,z.2,jmp,_,z.1,s.trans i,u,(points a.model).mpr (a.ords _ e.1.1.1),
    v,g,e,j,link⟩

theorem seed : Seed.Supply K := by
  intro α t
  obtain ⟨δ,y,_,_,p⟩ := a.links _ ((points a.model).mpr t)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,j,l⟩ := p _ ((points a.model).mpr t)
  exact ⟨δ,y,_,_,_,j,l⟩

end LadderInput

end
end CanonicalContinuum.Reuse
