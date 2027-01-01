import Continuum.LowSimultaneous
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
theorem product_generic (b : Base M P R) (q : Q ∈ M) (g : Forcing.Generic M P R G)
    (h : Forcing.Generic V₁ Q (reverse Q) H) :
    Forcing.Generic M BoxP BoxR (prod G H) := by
  have z : prod G H ⊆ BoxP := by
    intro x k
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp k
    exact pair_mem_prod.mpr ⟨g.cond _ i,h.cond _ j⟩
  obtain ⟨p,i⟩ := g.nonempty
  obtain ⟨u,j⟩ := h.nonempty
  refine ⟨⟨_,pair_mem_prod.mpr ⟨i,j⟩⟩,fun _ a => z a,?_,?_,?_⟩
  · intro x k y l t
    obtain ⟨_,a,_,c,rfl⟩ := mem_prod.mp k
    obtain ⟨_,r,_,d,rfl⟩ := mem_prod.mp l
    obtain ⟨v,w⟩ := (Reflection.rectangle_iff b q).mp t
    exact pair_mem_prod.mpr ⟨g.upward _ a _ r v,h.upward _ c _ d w⟩
  · intro x k y l
    obtain ⟨_,a,_,c,rfl⟩ := mem_prod.mp k
    obtain ⟨_,r,_,d,rfl⟩ := mem_prod.mp l
    obtain ⟨_,e,f,v⟩ := g.directed _ a _ r
    obtain ⟨_,m,n,s⟩ := h.directed _ c _ d
    exact ⟨_,pair_mem_prod.mpr ⟨e,m⟩,(Reflection.rectangle_iff b q).mpr ⟨f,n⟩,
      (Reflection.rectangle_iff b q).mpr ⟨v,s⟩⟩
  intro D d e
  let X := Q.sep fun y => ∃ p ∈ G, pair p y ∈ D
  have a : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), pair p (v none) ∈ v (some 1)) := by firstOrder
  have x : X ∈ V₁ := a.sep (b.zf g) (b.ground g q) ![G,D] (by
    intro k; fin_cases k; exact b.generic_mem g; exact b.ground g d)
  have v : Search.Code.Dense (fun z => z ∈ Q) (relates (reverse Q)) X := by
    refine ⟨fun _ k => (mem_sep.mp k).1,?_,?_⟩
    · intro y k
      obtain ⟨_,l,s,r⟩ := dense_section b q g d e k
      exact ⟨_,mem_sep.mpr ⟨l,r⟩,s⟩
    intro y k t l o
    obtain ⟨_,p,m,n⟩ := mem_sep.mp k
    have z := g.cond _ m
    exact mem_sep.mpr ⟨l,_,m,e.2.2 _ n _ (pair_mem_prod.mpr ⟨z,l⟩)
      ((Reflection.rectangle_iff b q).mpr ⟨b.reflexive z,o⟩)⟩
  obtain ⟨y,l,k⟩ := h.meet X x v
  obtain ⟨_,p,m,n⟩ := mem_sep.mp k
  exact ⟨_,pair_mem_prod.mpr ⟨m,l⟩,n⟩

end
end CanonicalContinuum.Low
