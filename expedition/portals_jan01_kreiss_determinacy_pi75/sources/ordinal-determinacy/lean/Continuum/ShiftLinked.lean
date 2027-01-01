import Continuum.ShiftTags
import Continuum.NewLinked

/- Lift the retained links at the actual cuts and derive the simultaneous comparison tags. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open CanonicalContinuum.Reuse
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

namespace Run
variable (w : Run W K ρ τ φ σ)
include w

theorem present (t : U.IsTransitive) (z : Separates U) (c : (U : Set Z).Countable)
    (k : K ∈ U) (p : P₀ ∈ U) (r : R₀ ∈ U) :
    ∃ G, Presented (presentation w.sys.code) U K G P₀ R₀ := by
  have o := w.sys.laws.order p r
  obtain ⟨G,h,_⟩ := Forcing.through c ⟨_,k⟩ (C := fun x => x ∈ P₀) (le := relates R₀)
    (fun _ i => t _ p i) o.refl (fun x y z _ _ _ => o.trans x y z) w.sys.zero
  exact ⟨G,t,z,k,o,h,w.sys.union⟩

theorem restores (c : (U : Set Z).Countable)
    (p : Presented (presentation w.sys.code) U K G P₀ R₀) :
    Long.Restores (presentation w.sys.code) U K G P₀ R₀ := by
  have k := w.valid.splices p.union (laws p.order)
  exact ⟨c,w.input.basis,p,w.common p,w.cuts p,w.sys.closed,k⟩

theorem double {ψ : Recurrence.Rule} {ξ : Stages.Series} (v : Run W K ρ τ ψ ξ)
    (cnt : (W : Set Z).Countable) :
    ∃ U G H, W ∈ U ∧ ClassProduct W P₀ R₀ (Family.carrier K ξ) (Family.relation K ξ) G H ∧
      Long.Linked (presentation w.sys.code) (presentation v.sys.code) U K
      G P₀ R₀ H (Family.carrier K ξ) (Family.relation K ξ) := by
  have a := w.input
  obtain ⟨U,t,e,c,i,u,p,r,q,s⟩ := separating a.outer.1.trans cnt a.sub
    (show P₀ ⊆ W from fun _ x => a.sub (mem_sep.mp x).1)
    (show R₀ ⊆ W from fun _ x => a.sub (mem_sep.mp x).1)
    (show Family.carrier K ξ ⊆ W from fun _ x => a.sub (mem_sep.mp x).1)
    (show Family.relation K ξ ⊆ W from fun _ x => a.sub (mem_sep.mp x).1)
  obtain ⟨G,y⟩ := w.present t e c u p r
  obtain ⟨_,z⟩ := v.present t e c u q s
  obtain ⟨H,g,f,prod⟩ := across_product y z c
  have b : Presented (presentation v.sys.code) U K H
      (Family.carrier K ξ) (Family.relation K ξ) := {z with generic := g}
  have left := w.restores c y
  have right := v.restores c b
  have cp := class_product t e i a.outer.1
    (show P₀ ⊆ W from fun _ x => a.sub (mem_sep.mp x).1)
    (show Family.carrier K ξ ⊆ W from fun _ x => a.sub (mem_sep.mp x).1) prod
  refine ⟨U,G,H,i,cp,left,right,f,Long.across_reverse y b left.cuts right.cuts c f,?_⟩
  intro α m
  obtain ⟨δ,l,d⟩ := a.ranks _ ((points a.model).mpr m)
  exact ⟨δ,l,w.tag y d,v.tag b d⟩

end Run

def pres (ψ : Form (Fin 1)) := Family.presentation (iteration_code ψ)

theorem linked (v : Prepared W K ρ τ) (c : (W : Set Z).Countable) (ψ χ : Form (Fin 1)) :
    ∃ U G H, W ∈ U ∧ ClassProduct W
      (carrier K (stages ψ K)) (relation K (stages ψ K))
      (carrier K (stages χ K)) (relation K (stages χ K)) G H ∧
      Long.Linked (pres ψ) (pres χ) U K G (carrier K (stages ψ K)) (relation K (stages ψ K))
        H (carrier K (stages χ K)) (relation K (stages χ K)) := by
  have a (f : Form (Fin 1)) : Run W K ρ τ (iteration f) (stages f K) :=
    ⟨v,legal f v.basis v.count,fun _ h => realization f v.basis v.count h.mem⟩
  exact (a ψ).double (a χ) c

end
end CanonicalContinuum.Flat.Shift
