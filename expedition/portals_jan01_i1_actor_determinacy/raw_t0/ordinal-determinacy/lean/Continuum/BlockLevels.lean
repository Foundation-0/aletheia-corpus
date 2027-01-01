import Continuum.BlockRule
namespace CanonicalContinuum.Diagram
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

namespace Blocks
open UniversalDet.Recurrence
variable {γ₀ : UniversalDet.Ord → UniversalDet.Ord}
variable {β₀ σ₀ : UniversalDet.Ord}
local notation "ℓ" => (fun i => Ordinal.toZFSet (γ₀ i))

variable (m : ModelsZF M) (g : Scheme M γ₀)
include m g

theorem picked (a : A₀ ∈ M) (e : Z → Z) (r : ∀ j < α, e j.toZFSet = ℓ j) :
    Recurrence.Single choice M (ℓ 0) A₀ (graphOn A₀ e) (ℓ α) := by
  constructor
  · refine ⟨Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),?_⟩
    induction α using Ordinal.limitRecOn with
    | zero => exact .inl ⟨Stages.vacant_iff.mpr rfl,rfl⟩
    | add_one i _ =>
      obtain ⟨δ,k,w⟩ := g.step i a
      have j : i < i+1 := Order.lt_succ _
      have v := Ordinal.toZFSet_mem_toZFSet_iff.mpr j
      exact .inr (.inl ⟨_,v,(Stages.last_iff j).mpr rfl,_,g.present i (m.trans _ a v),
        pair_graphOn.mpr ⟨v,(r i j).symm⟩,_,k.mem,(Rows.next_iff k.mem).mpr k,
        (Rows.next_iff w.mem).mpr w⟩)
    | limit i z _ =>
      obtain ⟨σ,b,u,q⟩ := g.limit i a z
      exact .inr (.inr ⟨(Limit.noLast_iff i).mpr z,_,b,(union_iff m g a u b b e r).mpr rfl,
        (Rows.limit_iff (g.present i a)).mpr q⟩)
  rintro y l ⟨o,hh⟩
  have t := (Listing.ordinal_iff.mp o).toZFSet_rank_eq
  rw [← t] at l hh ⊢
  rcases hh with ⟨v,c⟩|⟨j,d,u,x,_,q,b,k,w,h⟩|⟨v,x,f,q,h⟩
  · obtain rfl := Stages.vacant_iff.mp v
    exact c
  · obtain ⟨i,p,rfl⟩ := Ordinal.mem_toZFSet_iff.mp d
    obtain rfl := (Stages.last_iff p).mp u
    rw [(pair_graphOn.mp q).2,r i p] at w
    obtain ⟨δ,n,z⟩ := g.step i a
    have bt := (Listing.ordinal_iff.mp w.1).toZFSet_rank_eq
    rw [← bt] at w k h
    have d := Rows.next_unique ((Rows.next_iff k).mp w) n
    rw [d] at h
    exact congrArg Ordinal.toZFSet (Rows.next_unique ((Rows.next_iff l).mp h) z)
  obtain ⟨σ,b,u,d⟩ := g.limit α a ((Limit.noLast_iff α).mp v)
  rw [(union_iff m g a u b f e r).mp q] at h
  exact congrArg Ordinal.toZFSet (((Rows.limit_iff l).mp h).unique d)

theorem computed (a : A₀ ∈ M) : process choice M (ℓ 0) A₀ = ℓ α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    apply process_eq choice_code m (initial m g) (isOrdinal_toZFSet _) a (g.present _ a)
    exact picked m g a _ fun j k => ih j k (m.trans _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr k))

theorem at_iff (a : A₀ ∈ M) (x' : x ∈ M) :
    Recurrence.Value choice M (ℓ 0) A₀ x ↔ x = ℓ α := by
  rw [value_iff choice_code m (initial m g) (isOrdinal_toZFSet _) a x',computed m g a]

end Blocks
end
end CanonicalContinuum.Diagram
