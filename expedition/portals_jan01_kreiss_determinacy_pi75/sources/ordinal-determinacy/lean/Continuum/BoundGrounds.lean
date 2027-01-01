import Continuum.ClosedIndex
namespace CanonicalContinuum.Obstruction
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
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}


def Footprint (V p Y : Z) :=
  Listing.OrdinalTest Y ∧ ∃ P ∈ V, ∃ R ∈ V, ∃ G ∈ V, ∃ F ∈ V,
    Enumerates V p P ∧ Enumerates V p R ∧ Enumerates V p F ∧
    Ordered P R ∧ Meets V p P R G ∧ Validation.Generates V p G ∧ Approx.Surjects Y P F

theorem footprint_code : Definable (fun V (_ : Env Empty) p Y => Footprint V p Y) := by
  intro τ f i j
  unfold Footprint Listing.OrdinalTest Ordered Meets Validation.Generates
    Dense relates Evaluated PartialVal Approx.Surjects
  firstOrder

theorem footprint (v : ModelsZF V) (i : p ∈ V) (h : Pass V p) :
    ∃ Y ∈ V, Footprint V p Y := by
  have a := (pass_iff v i).mp h
  have j := a.sub
  obtain ⟨m,P,R,G,b,g,e⟩ := a
  have k := b.order.conditions
  have l := b.order.order
  have t : G ∈ V := by rw [e]; exact b.generic_mem g
  obtain ⟨x,x'⟩ := g.nonempty
  have n : P.Nonempty := ⟨x,g.cond _ x'⟩
  obtain ⟨α,d⟩ := Collapse.size_exists m k n
  obtain ⟨F,f,r,_⟩ := d.bijection m k n
  exact ⟨_,j d.mem,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),P,j k,R,j l,G,t,F,j f,
    (mem_sep.mp k).2,(mem_sep.mp l).2,(mem_sep.mp f).2,(ordered_iff k l).mpr b.order,
    meets_iff.mpr g,(generates_iff v t).mpr e,r⟩

theorem small_of_footprint (v : ModelsZF V) (i : p ∈ V) (h : Pass V p)
    (y : Footprint V p Y) (l : Y.rank < κ) : Minor (candidate V p) V κ := by
  have m := ((pass_iff v i).mp h).1
  obtain ⟨o,P,a,R,b,G,c,F,f,j,k,w,t,g,e,r⟩ := y
  exact ⟨m,P,R,G,⟨m.1,(ordered_iff (mem_sep.mpr ⟨a,j⟩) (mem_sep.mpr ⟨b,k⟩)).mp t⟩,
    meets_iff.mp g,(generates_iff v c).mp e,_,l,F,mem_sep.mpr ⟨f,w⟩,
    (Listing.ordinal_iff.mp o).toZFSet_rank_eq.symm ▸ r⟩

theorem bound_grounds (v : ModelsZF V) (j : J ∈ V) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧ ∀ κ > α, ∀ p ∈ J, Pass V p → Minor (candidate V p) V κ := by
  obtain ⟨B,b,r⟩ := Forcing.collection (T := fun V (_ : Env Empty) p Y => Footprint V p Y) v j @footprint_code (v := Empty.elim) (fun i => i.elim)
  refine ⟨_,v.rankOrdinal b,?_⟩
  intro κ l p i h
  have t := v.trans _ j i
  obtain ⟨Y,y,f⟩ := r p i (footprint v t h)
  exact small_of_footprint v t h f ((rank_lt_of_mem y).trans l)

end
end CanonicalContinuum.Obstruction
