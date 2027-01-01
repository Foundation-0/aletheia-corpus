import Continuum.NewLinked

/- Lift the retained links at the actual cuts and derive the simultaneous comparison tags. -/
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

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

local notation "P₀" => Family.carrier K σ
local notation "R₀" => Family.relation K σ
local notation "P₁" => Stages.Data.P (σ δ)
local notation "R₁" => Stages.Data.R (σ δ)

local notation "V₂" => extension K G

open CanonicalContinuum.Long
variable {V : Z} {γ : Ord}

theorem second_pair (m : ModelsZFC V) (c : (V : Set Z).Countable) (supply : Supply V)
    (a : Limit.Packing.Next V Ordinal.omega0 α) (b : Limit.Packing.Next V α β)
    (o : Limit.Packing.Next V β γ) (high : Bool) :
    ∃ U f g G P R H Q T, ClassProduct V P R Q T G H ∧ Long.Pair91 high V U α β γ f g
      (listModel V (targetWidth high α β)) G P R H Q T := by
  obtain ⟨f,g,h,_,_,_,t⟩ := requested_levels
  obtain ⟨τ,x,y⟩ := two_grounds m c supply a b
  have u : Prepared V (listModel V (targetWidth high α β)) (targetWidth high α β) τ := by
    cases high
    · exact x
    exact y
  have y : Referee.ListsFrom (listModel V (targetWidth high α β)) V (targetWidth high α β) := by
    obtain ⟨e,r⟩ := list_models m a b
    cases high
    · exact e
    exact r
  obtain ⟨U,G,P,R,H,Q,T,i,cp,z⟩ := linked u c f (if high then h else g)
  let M := listModel V (targetWidth high α β)
  have s := t M V z.left.basis z.left.count _ _ _ a b o
  have k : (stages f M 0).γ = α ∧
      (stages (if high then h else g) M 0).γ = targetWidth high β γ := by
    cases high
    · exact s.1 y
    exact s.2 y
  have next : Limit.Packing.Next M Ordinal.omega0 α := (y.successor y.ground.omega_mem y.infinite).mpr a
  have r₁ := retained z.left (ρ := Ordinal.omega0) le_rfl y.ground.omega_mem
    ((a.above m.1 m.1.omega_mem).trans_eq k.1.symm)
  have lt : targetWidth high α β < targetWidth high β γ := by
    cases high
    · exact b.above m.1 a.mem
    exact o.above m.1 b.mem
  have r₂ := retained z.right y.infinite y.width (lt.trans_eq k.2.symm)
  refine ⟨U,f,_,G,P,R,H,Q,T,cp,m,c,supply.large,i,a,b,o,rfl,y,z,k.1,k.2,r₁,r₂,
    column_ch z.left next k.1,?_⟩
  rintro rfl
  exact (wide_split z y a b o k.1 k.2).2.2

end
end CanonicalContinuum.Reuse
