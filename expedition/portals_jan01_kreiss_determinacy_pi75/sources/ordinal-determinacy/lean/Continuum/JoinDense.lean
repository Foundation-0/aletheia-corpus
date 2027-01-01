import Continuum.JoinOrderTruth
namespace CanonicalContinuum.Composition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {v w : Z}
local notation "Z₁" => extension M G
local notation "F₀" => prod G H
local notation "C₀" => prod P K
local notation "K₂" => prod K K
local notation "R₀" => combined P R K T
local notation "V₀" => extension M (prod G H)
local notation "W₀" => extension (extension M G) H

def projected (K G D : Z) := K.sep fun i => ∃ p ∈ G, pair p i ∈ D

theorem projected_mem (m : ModelsZF M) (k : K ∈ M) (g : G ∈ M) (a : D ∈ M) :
    projected K G D ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ p ∈ v (some 0), pair p (v none) ∈ v (some 1)) := by firstOrder
  exact e.sep m k ![G,D] (by intro i; fin_cases i; exact g; exact a)

def seek (P K D O x : Z) := P.sep fun p => ∃ j ∈ K, pair p j ∈ D ∧ pair (pair p j) x ∈ O

theorem seek_mem (m : ModelsZF M) (p : P ∈ M) (k : K ∈ M) (a : D ∈ M) (u : U ∈ M)
    (b : x ∈ M) : seek P K D U x ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ j ∈ v (some 0), pair (v none) j ∈ v (some 1) ∧
        pair (pair (v none) j) (v (some 3)) ∈ v (some 2)) := by
    firstOrder; apply Limit.pair_link
  exact e.sep m p ![K,D,U,x] (by intro i; fin_cases i; exact k; exact a; exact u; exact b)

namespace Data
variable (d : Data M P R G K S T)
include d

theorem projects (a : D ∈ M) (v : Dense (fun x => x ∈ C₀) (relates R₀) D)
    (u : i ∈ K) : ∃ j ∈ projected K G D, relates S j i := by
  have b := d.base
  have g := d.generic
  obtain ⟨p,l⟩ := g.nonempty
  have w := d.order
  have y := seek_mem b.model b.order.conditions d.carrier a w.order.order
    (w.point (pair_mem_prod.mpr ⟨g.cond _ l,u⟩))
  have f (q) (k : q ∈ P) (r : relates R q p) :
      ∃ t ∈ seek P K D R₀ (pair p i), relates R t q := by
    obtain ⟨z,j,h⟩ := v.2.1 _ (pair_mem_prod.mpr ⟨k,u⟩)
    obtain ⟨t,e,x,n,rfl⟩ := mem_prod.mp (v.1 _ j)
    have s : relates R₀ (pair q i) (pair p i) :=
      (combined_iff b).mpr ⟨r,u,u,fun _ _ _ o c => ⟨_,b.left o,b.reflexive (b.left o),c⟩⟩
    exact ⟨t,mem_sep.mpr ⟨e,_,n,j,w.chain h s⟩,((combined_iff b).mp h).1⟩
  obtain ⟨t,j,k⟩ := b.below g y l f
  obtain ⟨_,x,e,n,h⟩ := mem_sep.mp k
  exact ⟨x,mem_sep.mpr ⟨e,_,j,n⟩,d.stronger j h⟩

theorem product_generic (g : Generic Z₁ K S H) : Generic M C₀ R₀ F₀ := by
  refine ⟨?_,?_,fun _ i _ _ l => d.upward g i l,fun _ i _ j => d.directed g i j,?_⟩
  · obtain ⟨_,p⟩ := d.generic.nonempty
    obtain ⟨_,i⟩ := g.nonempty
    exact ⟨_,pair_mem_prod.mpr ⟨p,i⟩⟩
  · intro x h
    obtain ⟨_,a,_,j,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨d.generic.cond _ a,g.cond _ j⟩
  intro D a v
  have k := d.base.ground d.generic
  have y := projected_mem d.second.model (k d.carrier) (d.base.generic_mem d.generic) (k a)
  obtain ⟨i,h,j⟩ := d.second.meet g y (fun _ l => d.projects a v (g.cond _ l))
  obtain ⟨_,p,b,e⟩ := mem_sep.mp j
  exact ⟨_,pair_mem_prod.mpr ⟨b,h⟩,e⟩

end Data

end
end CanonicalContinuum.Composition
