import Continuum.ShiftCut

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

variable {S t : Z}

theorem directed_closed (b : Base M P R) (k : ρ.toZFSet ∈ M)
    (e : Directed.Bounded M P R ρ) : OrdinalClosed M P R ρ := by
  intro i hi f h fn desc
  have a : i.toZFSet ∈ M := by
    rcases hi.eq_or_lt with rfl|l
    · exact k
    exact b.model.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  let X := P.sep fun x => ∃ j ∈ i.toZFSet, pair j x ∈ f
  have pred : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ j ∈ v (some 0), pair j (v none) ∈ v (some 1)) := by firstOrder
  have x : X ∈ M := pred.sep b.model b.order.conditions ![i.toZFSet,f]
    (by intro j; fin_cases j; exact a; exact h)
  have l : Lists M ρ.toZFSet X := by
    refine ⟨f,h,isFunc_unique fn,?_⟩
    intro z hz
    obtain ⟨j,p,r⟩ := (mem_sep.mp hz).2
    exact ⟨j,Packing.sub hi p,r⟩
  have u : ∀ p ∈ X, ∀ q ∈ X, ∃ r ∈ X, relates R r p ∧ relates R r q := by
    intro p hp q hq
    obtain ⟨x,j,y,t⟩ := mem_sep.mp hp
    obtain ⟨w,k,z,r⟩ := mem_sep.mp hq
    rcases ((isOrdinal_toZFSet i).mem y).mem_trichotomous ((isOrdinal_toZFSet i).mem z) with v|v|v
    · exact ⟨q,hq,desc k z j v q w p x r t,b.order.refl q w⟩
    · subst k
      obtain rfl := isFunc_unique fn t r
      exact ⟨p,hp,b.order.refl _ x,b.order.refl _ x⟩
    exact ⟨p,hp,b.order.refl _ x,desc j y k v p x q w t r⟩
  obtain ⟨p,hp,s⟩ := e X x (fun _ v => (mem_sep.mp v).1) l u
  exact ⟨p,hp,fun j v z m q => s z (mem_sep.mpr ⟨m,j,v,q⟩)⟩

theorem exterior_cut (w : Restores (pres φ) U M G P R) (l : ListsFrom M V ρ)
    (a : V ∈ U) (small : ρ < (S₀ 0).γ) (c : CutOrder (pres φ) M P R κ A S t) :
    ListsFrom V (extension V (G ∩ A)) ρ := by
  obtain ⟨b,_,g,_⟩ := Positions.lift_prefix w l a c
  have j := l.sub l.width
  have f := directed_closed b j (cut_directed w l small c).2
  exact ⟨l.outer.1,b.zfc g l.outer.2,b.ground g,j,l.infinite,fun _ =>
    no_lists b j (Coding.history l.outer j) f g⟩

end
end CanonicalContinuum.Flat.Shift
