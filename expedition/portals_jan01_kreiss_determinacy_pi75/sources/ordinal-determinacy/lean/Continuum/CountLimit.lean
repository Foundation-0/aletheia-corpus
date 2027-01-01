import Continuum.CofinalIndex
namespace CanonicalContinuum.Stationary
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

namespace Scale
variable (d : Scale M κ.toZFSet K f₁)
include d

theorem limit (m : ModelsZFC M) (l : Omega.Big M κ)
    (c : C ∈ M) (y : Omega.Closed Λ C) (a' : a ∈ K) (w : Omega.Count M omegaZ a)
    (hits : ∀ x ∈ a, ∃ i ∈ Λ, i ∈ C ∧ x ∈ f₁ i ∧ f₁ i ∈ a) :
    ∃ b ∈ Λ, b ∈ C ∧ Omega.Count M omegaZ b ∧ f₁ b = a := by
  obtain ⟨F,h,fn,p,q⟩ := d.select m l c a' w hits
  let S : Set Z := {b | b ∈ Λ ∧ ∀ n ∈ omegaZ, ∀ i, pair n i ∈ F → i ∈ b}
  have total := (isFunc_iff.mp fn).2.2
  obtain ⟨b,v,r⟩ := Gap.bounded m l m.1.omega_mem (small_ordinal m.1 l.card.1 l.uncountable) h total
  have j : b ∈ S := by
    refine ⟨v,?_⟩
    intro n t i u
    obtain ⟨i',e,k⟩ := r _ t
    exact isFunc_unique fn k u ▸ e
  obtain ⟨z,⟨g,s⟩,no⟩ := ZFSet.mem_wf.has_min S ⟨b,j⟩
  have co (x) (u : x ∈ z) : ∃ n ∈ omegaZ, ∃ i ∈ z, pair n i ∈ F ∧ x ∈ i := by
    by_contra bad
    have x' := (isOrdinal_toZFSet κ).mem_trans u g
    apply no x ⟨x',?_⟩ u
    intro n t i e
    obtain ⟨k,k',a,b',f',lt⟩ := q _ (p _ t _ e).2
    have ie := (d.lt _ (pair_mem_prod.mp (fn.1 e)).2 _ b').mp lt
    rcases ((isOrdinal_toZFSet κ).mem b').mem_trichotomous ((isOrdinal_toZFSet κ).mem x') with i'|i'|i'
    · exact ((isOrdinal_toZFSet κ).mem x').mem_trans ie i'
    · exact i' ▸ ie
    exact (bad ⟨k,k',a,s _ k' _ f',f',i'⟩).elim
  have coC : Omega.Unbounded z C := by
    intro x t
    obtain ⟨n,i,k,v',r',e⟩ := co _ t
    exact ⟨_,v',e,(p _ i _ r').1⟩
  obtain ⟨i,_,i'⟩ := total _ (natZ_in_omega 0)
  have lim : Limit.NoLast z := ⟨⟨_,s _ (natZ_in_omega 0) _ i',rfl⟩,fun x t => by
    obtain ⟨k,r',l',_⟩ := coC _ t
    exact ⟨_,r',l'⟩⟩
  have count : Omega.Count M omegaZ z := by
    refine ⟨lim,F,h,⟨?_,fn.2⟩,co⟩
    intro t u
    obtain ⟨n,b,i,_,rfl⟩ := mem_prod.mp (fn.1 u)
    exact pair_mem_prod.mpr ⟨b,s _ b _ u⟩
  refine ⟨z,g,y.2.2 _ g lim coC,count,?_⟩
  ext x
  constructor
  · intro t
    obtain ⟨k,j',r'⟩ := (d.cont _ g count).2 _ t
    obtain ⟨n,e,b,b',h',l'⟩ := co _ j'
    have sub' := (isOrdinal_toZFSet κ).isTransitive _ g
    have v' := (d.lt _ (sub' j') _ (sub' b')).mpr l'
    exact (d.ord.mem a').mem_trans ((d.ord.mem (d.into _ (sub' b'))).mem_trans r' v') (p _ e _ h').2
  intro t
  obtain ⟨n,i,k,j',e,l'⟩ := q _ t
  exact (d.ord.mem (d.into _ g)).mem_trans l' ((d.lt _ j' _ g).mpr (s _ i _ e))
end Scale
end
end CanonicalContinuum.Stationary
