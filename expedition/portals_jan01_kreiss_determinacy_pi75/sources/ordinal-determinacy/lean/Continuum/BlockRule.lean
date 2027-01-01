import Continuum.OrdinalBits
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

structure Scheme (M : Z) (g : UniversalDet.Ord → UniversalDet.Ord) : Prop where
  present : ∀ i : UniversalDet.Ord, i.toZFSet ∈ M → (g i).toZFSet ∈ M
  step : ∀ i : UniversalDet.Ord, (i+1).toZFSet ∈ M →
    ∃ δ, Next M (g i) δ ∧ Next M δ (g (i+1))
  limit : ∀ i : UniversalDet.Ord, i.toZFSet ∈ M → Order.IsSuccLimit i →
    ∃ σ : UniversalDet.Ord, σ.toZFSet ∈ M ∧
      IsLUB (g '' Set.Iio i) σ ∧ Rows.AtLimit M σ (g i)

def UnionAt (M H I X : Z) := ∀ x ∈ M, x ∈ X ↔ ∃ j ∈ I, ∃ a ∈ M, pair j a ∈ H ∧ x ∈ a

def choice : Recurrence.Rule := fun M z i H y =>
  Listing.OrdinalTest y ∧ ((Stages.Vacant i ∧ y = z) ∨
  (∃ j ∈ i, Stages.Last i j ∧ ∃ a ∈ M, pair j a ∈ H ∧
    ∃ b ∈ M, Rows.NextTest M a b ∧ Rows.NextTest M b y) ∨
  (Limit.NoLast i ∧ ∃ σ ∈ M, UnionAt M H i σ ∧ Rows.LimitTest M σ y))

theorem choice_code : Recurrence.Code choice := by
  intro ι z i h y
  unfold choice Stages.Vacant Listing.OrdinalTest Stages.Last Limit.NoLast UnionAt
  apply Expressible.conj (by firstOrder)
  apply Expressible.disj (by firstOrder)
  apply Expressible.disj
  · apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply Expressible.bound
    apply Expressible.conj (by firstOrder)
    apply Expressible.bound
    exact (Rows.next_code _ _).conj (Rows.next_code _ _)
  apply Expressible.conj (by firstOrder)
  apply Expressible.bound
  exact Expressible.conj (by firstOrder) (Rows.limit_code _ _)

variable (m : ModelsZF M) (g : Scheme M γ₀)
include m g

theorem initial : ℓ 0 ∈ M := g.present 0 (by rw [Ordinal.toZFSet_zero]; exact m.empty)

theorem union_iff (l : A₀ ∈ M) (u : IsLUB (γ₀ '' Set.Iio α) β)
    (b : β.toZFSet ∈ M) (v : X ∈ M) (e : Z → Z) (r : ∀ j < α, e j.toZFSet = ℓ j) :
    UnionAt M (graphOn A₀ e) A₀ X ↔ X = β.toZFSet := by
  have q : UnionAt M (graphOn A₀ e) A₀ β.toZFSet := by
    intro x _
    constructor
    · intro w
      obtain ⟨δ,d,rfl⟩ := Ordinal.mem_toZFSet_iff.mp w
      have h : ∃ j < α, δ < γ₀ j := by
        by_contra! no
        exact d.not_ge (u.2 (by rintro _ ⟨j,hj,rfl⟩; exact no j hj))
      obtain ⟨j,p,a⟩ := h
      have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr p
      exact ⟨_,k,_,g.present j (m.trans _ l k),pair_graphOn.mpr ⟨k,(r j p).symm⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr a⟩
    rintro ⟨j,hj,y,_,f,a⟩
    obtain ⟨j,p,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    rw [(pair_graphOn.mp f).2,r j p] at a
    obtain ⟨δ,d,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (d.trans_le (u.1 ⟨_,p,rfl⟩))
  refine ⟨fun h => ?_,fun a => a.symm ▸ q⟩
  ext x
  exact ⟨fun d => (q x (m.trans _ v d)).mpr ((h x (m.trans _ v d)).mp d),
    fun d => (h x (m.trans _ b d)).mpr ((q x (m.trans _ b d)).mp d)⟩

end Blocks
end
end CanonicalContinuum.Diagram
