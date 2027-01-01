import Continuum.TransportQueries
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve

theorem higher (s : Short M κ P) (i : κ ≤ η) : Short M η P := by
  obtain ⟨a,l,y⟩ := s
  exact ⟨a,l.trans_le i,y⟩

theorem common_width (m : ModelsZFC M) (b : Base M P R) (g : Generic M P R G)
    (a : Geology.Ground N V₁) :
    ∃ κ δ, Omega.Big V₁ κ ∧ Next V₁ κ δ ∧ Short M κ P ∧ Minor N V₁ κ := by
  obtain ⟨α,β,l,s,u⟩ := width m b g
  obtain ⟨n,Q,S,H,o,t,e⟩ := a
  obtain ⟨η,θ,h,r,z⟩ := width n o t
  rcases le_total α η with x|x
  · exact ⟨η,θ,e.symm ▸ h,e.symm ▸ r,higher u x,n,Q,S,H,o,t,e,z⟩
  exact ⟨α,β,l,s,u,n,Q,S,H,o,t,e,higher z x⟩

def key (N : Z) (κ δ : UniversalDet.Ord) :=
  pair κ.toZFSet (pair δ.toZFSet (space N (prod δ.toZFSet δ.toZFSet)))

def visibleForm : Form (Fin 2) := (visible_code (0 : Fin 2) 1).choose

structure Window (M N P R G : Z) (κ δ : UniversalDet.Ord) (t T : Z) : Prop where
  model : ModelsZFC M
  base : Base M P R
  gen : Generic M P R G
  big : Omega.Big (extension M G) κ
  next : Next (extension M G) κ δ
  short : Short M κ P
  other : Minor N (extension M G) κ
  point : t ∈ G
  name : T ∈ M
  eq : val G T = key N κ δ

theorem prepare (m : ModelsZFC M) (b : Base M P R) (g : Generic M P R G)
    (a : Geology.Ground N V₁) : ∃ κ δ t T, Window M N P R G κ δ t T := by
  obtain ⟨κ,δ,l,r,q,w⟩ := common_width m b g a
  obtain ⟨t,u⟩ := g.nonempty
  have v := b.zf g
  have d := a.ordinal r.mem
  have h : key N κ δ ∈ V₁ :=
    v.ordered l.card.1 (v.ordered r.mem (a.sub (a.1.1.power _ (a.1.1.product d d))))
  obtain ⟨T,i,j⟩ := (eval_extension _ _ _).mp h
  exact ⟨κ,δ,t,T,m,b,g,l,r,q,w,u,i,j⟩

theorem Minor.context (m : Minor M V κ) (l : Omega.Big V κ) : Context M V κ := by
  obtain ⟨v,_,_,_,b,g,rfl,q⟩ := m
  exact Gap.context v b g l q

namespace Window
variable (c : Window M N P R G κ δ t T)
include c

theorem reads (f : Full W V₁) (p : val G T ∈ W)
    (i : α.toZFSet ∈ W) (x' : X ∈ W) (s' : X ⊆ prod α.toZFSet α.toZFSet) :
    Holds W visibleForm ![val G T,X] ↔ X ∈ N := by
  rw [c.eq] at p ⊢
  have q : InModel W ![key N κ δ,X] := by intro z; fin_cases z; exact p; exact x'
  exact ((visible_code (0 : Fin 2) 1).choose_spec W f.base.trans (fun _ => False) _ q).trans
    (local_ground f c.other.ground.zfc c.big c.next (c.other.context c.big) c.other.ground p i x' s')

end Window
end
end CanonicalContinuum.Width
