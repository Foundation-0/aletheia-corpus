import Continuum.Lottery
namespace CanonicalContinuum.Parameters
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
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L

theorem in_lot : x ∈ O₀ ↔ ∃ s ∈ L, ∃ p ∈ L, x = pair s p ∧
    ∃ P R t u, Site L s P R t u ∧ p ∈ P := by
  constructor
  · intro h
    have a : O₀ ⊆ prod L L := by unfold lot filterPairs; exact sep_subset
    obtain ⟨s,z,p,i,rfl⟩ := mem_prod.mp (a h)
    obtain ⟨_,_,_,_,_,_,_,_,_,d,k⟩ := pair_filterPairs.mp h
    exact ⟨_,z,_,i,rfl,_,_,_,_,d,k⟩
  rintro ⟨_,l,_,a,rfl,_,_,_,_,d,k⟩
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,a⟩,_,d.1,_,d.2.1,_,d.2.2.1,_,d.2.2.2.1,d,k⟩

theorem before : relates R₁ x y ↔ x ∈ O₀ ∧ y ∈ O₀ ∧ Earlier L x y := by
  rw [relates,prior,pair_filterPairs,pair_mem_prod,and_assoc]

namespace Site
variable (d : Site L s P R t u)
include d

theorem point (z : L.IsTransitive) (l : s ∈ L) (h : p ∈ P) : pair s p ∈ O₀ :=
  in_lot.mpr ⟨_,l,_,z _ d.1 h,rfl,_,_,_,_,d,h⟩

theorem domain (h : pair s p ∈ O₀) : p ∈ P := by
  obtain ⟨_,_,_,_,e,_,_,_,_,w,a⟩ := in_lot.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact (d.unique w).1.symm ▸ a

theorem left (h : relates R₁ x (pair s p)) : ∃ q ∈ P, x = pair s q ∧ relates R q p := by
  obtain ⟨a,_,_,_,_,_,_,_,rfl,e,_,_,_,_,_,_,_,_,w,r⟩ := before.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨_,d.domain a,rfl,(d.unique w).2.1.symm ▸ r⟩

theorem right (h : relates R₁ (pair s p) y) : ∃ q ∈ P, y = pair s q ∧ relates R p q := by
  obtain ⟨_,a,_,_,_,_,_,_,e,rfl,_,_,_,_,_,_,_,_,w,r⟩ := before.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨_,d.domain a,rfl,(d.unique w).2.1.symm ▸ r⟩

theorem lift (z : L.IsTransitive) (l : s ∈ L) (a : p ∈ P) (b : q ∈ P) (h : relates R p q) :
    relates R₁ (pair s p) (pair s q) :=
  before.mpr ⟨d.point z l a,d.point z l b,_,l,_,z _ d.1 a,_,z _ d.1 b,rfl,rfl,
    _,d.1,_,d.2.1,_,d.2.2.1,_,d.2.2.2.1,d,h⟩

end Site

theorem lot_base (c : Core M N) (z : L.IsTransitive) (l : L ∈ N) (a : OD M L) :
    Base N O₀ R₁ := by
  have h := c.absorb (c.inner.product l l) (lot_od c.ambient a)
    (by unfold lot filterPairs; exact sep_subset)
  have s : R₁ ⊆ prod O₀ O₀ := by unfold prior filterPairs; exact sep_subset
  refine ⟨c.inner,h,c.absorb (c.inner.product h h) (prior_od c.ambient a) s,s,?_,?_⟩
  · intro x i
    obtain ⟨_,b,_,_,rfl,_,_,_,_,d,k⟩ := in_lot.mp i
    exact d.lift z b k k ((d.base c.inner l).reflexive k)
  intro x y w i j
  obtain ⟨_,b,_,_,rfl,_,_,_,_,d,_⟩ := in_lot.mp (before.mp i).2.1
  obtain ⟨_,u,rfl,p⟩ := d.left i
  obtain ⟨_,v,rfl,q⟩ := d.right j
  exact d.lift z b u v ((d.base c.inner l).chain p q)

end
end CanonicalContinuum.Parameters
