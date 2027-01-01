import Continuum.JoinModel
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

def pull (K Q F S : Z) := filterPairs (prod K K) fun i j =>
  ∃ x ∈ Q, ∃ y ∈ Q, pair i x ∈ F ∧ pair j y ∈ F ∧ pair x y ∈ S

structure Labelling (N K Q S F : Z) : Prop where
  base : Base N Q S
  domain : K ∈ N
  graph : F ∈ N
  onto : Approx.Surjects K Q F

namespace Labelling
local notation "O" => pull K Q F S
variable (d : Labelling N K Q S F)
include d

theorem lookup (a : i ∈ K) : ∃ x ∈ Q, pair i x ∈ F := by
  obtain ⟨_,k,_⟩ := d.onto.1.2 _ a
  exact ⟨_,(pair_mem_prod.mp (d.onto.1.1 k)).2,k⟩

theorem le (a : pair i x ∈ F) (b : pair j y ∈ F) :
    relates O i j ↔ relates S x y := by
  have u := isFunc_unique d.onto.1
  have w := pair_mem_prod.mp (d.onto.1.1 a)
  have v := pair_mem_prod.mp (d.onto.1.1 b)
  constructor
  · intro r
    obtain ⟨_,_,_,_,_,e,f,h⟩ := pair_filterPairs.mp r
    obtain rfl := u a e
    obtain rfl := u b f
    exact h
  exact fun h => pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨w.1,v.1⟩,_,w.2,_,v.2,a,b,h⟩

theorem order : Base N K O := by
  have m := d.base.model
  let f := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      ∃ x ∈ v (f 0), ∃ y ∈ v (f 0), pair (v (some none)) x ∈ v (f 1) ∧
        pair (v none) y ∈ v (f 1) ∧ pair x y ∈ v (f 2)) := by firstOrder
  have h : O ∈ N := Long.filter_in m (m.product d.domain d.domain) e (i := ![Q,F,S])
    (by intro i; fin_cases i; exact d.base.order.conditions; exact d.graph; exact d.base.order.order)
    (fun _ _ _ => Iff.rfl)
  have s : O ⊆ K₂ := by unfold pull filterPairs; exact sep_subset
  refine ⟨m,d.domain,h,s,?_,?_⟩
  · intro i a
    obtain ⟨_,k,j⟩ := d.lookup a
    exact (d.le j j).mpr (d.base.reflexive k)
  intro i j k a b
  obtain ⟨_,_,p⟩ := d.lookup (pair_mem_prod.mp (s a)).1
  obtain ⟨_,_,q⟩ := d.lookup (pair_mem_prod.mp (s a)).2
  obtain ⟨_,_,r⟩ := d.lookup (pair_mem_prod.mp (s b)).2
  exact (d.le p r).mpr (d.base.chain ((d.le p q).mp a) ((d.le q r).mp b))

theorem hit (h : pair i x ∈ F) : i ∈ readBits K H F ↔ x ∈ H := by
  constructor
  · intro t
    obtain ⟨_,_,k,l⟩ := mem_sep.mp t
    rwa [isFunc_unique d.onto.1 h l]
  exact fun t => mem_sep.mpr ⟨(pair_mem_prod.mp (d.onto.1.1 h)).1,_,t,h⟩

end Labelling

end
end CanonicalContinuum.Composition
