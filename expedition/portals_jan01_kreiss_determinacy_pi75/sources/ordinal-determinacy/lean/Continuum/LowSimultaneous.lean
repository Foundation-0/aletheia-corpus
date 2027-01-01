import Continuum.LowDirected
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
theorem through_both (a : Base M P R) (m : (M : Set Z).Countable)
    (n : (N : Set Z).Countable) (h : p ∈ P) :
    ∃ G, Forcing.Generic M P R G ∧ Forcing.Generic N P R G ∧ p ∈ G := by
  have u : ((M ∪ N : Z) : Set Z).Countable :=
    (m.union n).mono fun _ k => (mem_union.mp k)
  have k : (M ∪ N : Z).Nonempty := ⟨_,mem_union.mpr (.inl a.model.empty)⟩
  obtain ⟨G,g,i⟩ := Forcing.through u k (C := fun x => x ∈ P) (le := relates R)
    (fun _ s => a.point s) (fun _ s => a.reflexive s) (fun _ _ _ _ _ _ => a.chain) h
  exact ⟨G,generic_restrict (fun _ j => mem_union.mpr (.inl j)) g,
    generic_restrict (fun _ j => mem_union.mpr (.inr j)) g,i⟩

theorem dense_section (b : Base M P R) (q : Q ∈ M) (g : Forcing.Generic M P R G)
    (d : D ∈ M) (e : Search.Code.Dense (fun z => z ∈ BoxP) (relates BoxR) D)
    (a : x ∈ Q) : ∃ y ∈ Q, relates (reverse Q) y x ∧ ∃ p ∈ G, pair p y ∈ D := by
  let Y := P.sep fun p => ∃ y ∈ Q, (∀ z ∈ x, z ∈ y) ∧ pair p y ∈ D
  have m := b.model
  have z : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ y ∈ v (some 0), (∀ z ∈ v (some 1), z ∈ y) ∧ pair (v none) y ∈ v (some 2)) := by firstOrder
  have i : Y ∈ M := z.sep m b.order.conditions ![Q,x,D] (by
    intro k; fin_cases k; exact q; exact m.trans _ q a; exact d)
  have s : Search.Code.Dense (fun z => z ∈ P) (relates R) Y := by
    refine ⟨fun _ h => (mem_sep.mp h).1,?_,?_⟩
    · intro p k
      obtain ⟨t,l,u⟩ := e.2.1 _ (pair_mem_prod.mpr ⟨k,a⟩)
      obtain ⟨r,h,y,v,rfl⟩ := mem_prod.mp (e.1 _ l)
      obtain ⟨o,w⟩ := (Reflection.rectangle_iff b q).mp u
      exact ⟨_,mem_sep.mpr ⟨h,_,v,fun _ j => (reverse_mem.mp w).2.2 j,l⟩,o⟩
    intro p k r h l
    obtain ⟨_,y,v,o,j⟩ := mem_sep.mp k
    exact mem_sep.mpr ⟨h,_,v,o,e.2.2 _ j _ (pair_mem_prod.mpr ⟨h,v⟩)
      ((Reflection.rectangle_iff b q).mpr ⟨l,reverse_mem.mpr ⟨v,v,fun _ t => t⟩⟩)⟩
  obtain ⟨p,k,l⟩ := g.meet Y i s
  obtain ⟨_,y,v,o,j⟩ := mem_sep.mp l
  exact ⟨y,v,reverse_mem.mpr ⟨v,a,fun _ t => o _ t⟩,p,k,j⟩

end
end CanonicalContinuum.Low
