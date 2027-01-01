import Continuum.LowProjected
namespace CanonicalContinuum.Low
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
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
theorem bounded_product (b : Base M P R) (q : Q ∈ M) (i : A₀ ∈ M)
    (p : Directed.Bounded M P R α) (y : Directed.Bounded M Q (reverse Q) α) :
    Directed.Bounded M BoxP BoxR α := by
  intro X a c l d
  have m := b.model
  obtain ⟨f,g⟩ := Reflection.graphs b q
  have k (x) (v : x ∈ X) : Validation.first x ∈ P ∧ Coding.second x ∈ Q := by
    obtain ⟨_,s,_,t,rfl⟩ := mem_prod.mp (c v)
    rw [Validation.first_pair,Coding.second_pair]
    exact ⟨s,t⟩
  have w (x) (h : x ∈ X) (y) (t : y ∈ X) (u : relates BoxR x y) :
      relates R (Validation.first x) (Validation.first y) ∧
      relates (reverse Q) (Coding.second x) (Coding.second y) := by
    obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (c h)
    obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (c t)
    rw [Validation.first_pair,Validation.first_pair,Coding.second_pair,Coding.second_pair]
    exact (Reflection.rectangle_iff b q).mp u
  obtain ⟨x,r,s⟩ := project_bound m i a b.order.conditions (m.restrictGraph f a c)
    (fun z h => (k z h).1) (fun _ h _ t u => (w _ h _ t u).1) l d p
  obtain ⟨z,v,e⟩ := project_bound m i a q (m.restrictGraph g a c)
    (fun t h => (k t h).2) (fun _ h _ t u => (w _ h _ t u).2) l d y
  refine ⟨_,pair_mem_prod.mpr ⟨r,v⟩,?_⟩
  intro t h
  obtain ⟨_,_,_,_,rfl⟩ := mem_prod.mp (c h)
  have r := s _ h
  have j := e _ h
  rw [Validation.first_pair] at r
  rw [Coding.second_pair] at j
  exact (Reflection.rectangle_iff b q).mpr ⟨r,j⟩

end
end CanonicalContinuum.Low
