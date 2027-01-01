import Continuum.ShiftContinuum

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit
open UniversalDet.Limit.Family (carrier relation)
open CanonicalContinuum.Long (Restores)
variable {M V U G H X P R D F B : Z} {φ ψ : Form (Fin 1)}
variable {α β γ δ ε τ ρ κ i j k : Ord}
local notation "S₀" => stages φ M
local notation "W₀" => extension M G
open UniversalDet.Limit.Packing UniversalDet.Companion UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Definition CanonicalContinuum.Collapse
open CanonicalContinuum.Long (listModel targetWidth Linked Comparison91)
variable {K Q T A C : Z} {high : Bool}
local notation "Ω₀" => Ordinal.omega0
local notation "W₁" => extension M H
open CanonicalContinuum.Reuse (Prepared Supply ClassProduct two_grounds)

/- The two width specifications of Long.Pair91 and the comparison of LongConclusion
   with the mixed presentations and the ClassProduct of Reuse.second_pair. -/
structure Pair91 (high : Bool) (V U : Z) (α β γ : UniversalDet.Ord)
    (φ ψ : Form (Fin 1)) (M G P R H Q T : Z) : Prop where
  outer : ModelsZFC V
  count : (V : Set Z).Countable
  large : UnboundedExtendibles V
  ambient : V ∈ U
  first : Next V Ω₀ α
  second : Next V α β
  third : Next V β γ
  exactGround : M = listModel V (targetWidth high α β)
  before : ListsFrom M V (targetWidth high α β)
  link : Linked (pres φ) (pres ψ) U M G P R H Q T
  shortBound : (stages φ M 0).γ = α
  longBound : (stages ψ M 0).γ = targetWidth high β γ
  shortLists : ListsFrom M (extension M G) Ω₀
  longLists : ListsFrom M (extension M H) (targetWidth high α β)
  ch : CH (extension M G)
  split : high = true → Canonical.ContinuumTwo V →
    Canonical.ContinuumTwo (extension M H) ∧ ¬ CH (extension M H)


theorem Pair91.comparison (p : Pair91 high V U α β γ φ ψ D G P R H Q T) :
    Comparison91 V D (extension D G) (extension D H) := by
  have c := p.link
  have u := p.before
  have v := Long.auxiliary p.outer.1 (u.sub u.width)
  refine ⟨Long.common_data u.ground p.outer.1 u.sub u.plays ?_,c.left.leg,c.right.leg,?_,
    c.expanded,fun _ x _ a => c.verdicts x a,fun _ x n _ a => c.canonical_games x n a,c.psi,c.exact⟩
  · intro η h
    rw [p.exactGround]
    exact v.world_ord h
  ext x
  rw [mem_inter]
  exact ⟨fun a => c.meet a.1 a.2,fun a => ⟨c.left.present.sub a,c.right.present.sub a⟩⟩


theorem Pair91.same_hod (p : Pair91 high V U α β γ φ ψ D G P R H Q T) :
    HOD (extension D G) = HOD D ∧ HOD (extension D H) = HOD D :=
  ⟨coded p.link.left,coded p.link.right⟩

theorem second_pair (m : ModelsZFC V) (c : (V : Set Z).Countable) (supply : Supply V)
    (a : Limit.Packing.Next V Ordinal.omega0 α) (b : Limit.Packing.Next V α β)
    (o : Limit.Packing.Next V β γ) (high : Bool) :
    ∃ U f g G P R H Q T, ClassProduct V P R Q T G H ∧ Pair91 high V U α β γ f g
      (listModel V (targetWidth high α β)) G P R H Q T := by
  obtain ⟨f,g,h,t⟩ := requested_levels
  obtain ⟨τ,x,y⟩ := two_grounds m c supply a b
  have u : Prepared V (listModel V (targetWidth high α β)) (targetWidth high α β) τ := by
    cases high
    · exact x
    exact y
  have y : Referee.ListsFrom (listModel V (targetWidth high α β)) V (targetWidth high α β) := by
    obtain ⟨e,r⟩ := Long.list_models m a b
    cases high
    · exact e
    exact r
  obtain ⟨U,G,H,i,cp,z⟩ := linked u c f (if high then h else g)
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
  refine ⟨U,f,_,G,_,_,H,_,_,cp,m,c,supply.large,i,a,b,o,rfl,y,z,k.1,k.2,r₁,r₂,
    column_ch z.left next k.1,?_⟩
  rintro rfl
  exact (wide_split z y a b o k.1 k.2).2.2

end
end CanonicalContinuum.Flat.Shift
