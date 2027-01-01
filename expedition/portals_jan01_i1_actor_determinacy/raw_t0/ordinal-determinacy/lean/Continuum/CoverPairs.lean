import Continuum.CommonPairing
namespace CanonicalContinuum.Recovery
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

structure Aligned (M N I : Z) : Prop where
  left : ModelsZFC M
  right : ModelsZFC N
  ord : ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → α.toZFSet ∈ N
  bound : Slaloms M N I

namespace Aligned
variable (c : Aligned M N I)
include c

theorem table (l : Λ ∈ M) (a : A₀ ∈ M) (h : F ∈ M) (u : UniqueValues F) :
    ∃ H ∈ M, H ∈ N ∧ (∀ x ∈ Λ, ∀ y ∈ A₀, pair x y ∈ F → pair x y ∈ H) ∧
      ∀ x ∈ Λ, Lists M I (slot A₀ H x) := by
  have k := max_mem l a
  have t := c.left.1.intersection h (c.left.1.product k k)
  obtain ⟨H,m,n,_,r,q⟩ := c.bound _ k _ t (fun _ v => (mem_inter.mp v).2)
    (fun {_ _ _} i j => u (mem_inter.mp i).1 (mem_inter.mp j).1)
  have i := sub (le_max_left κ α)
  have j := sub (le_max_right κ α)
  exact ⟨H,m,n,fun _ x _ y z => r (mem_inter.mpr ⟨z,pair_mem_prod.mpr ⟨i x,j y⟩⟩),
    fun _ x => (q _ (i x)).adjust (fun _ b => b) (fun _ v =>
      mem_sep.mpr ⟨j (mem_sep.mp v).1,(mem_sep.mp v).2⟩)⟩

theorem double (l : Λ ∈ M) (p : Π₀ ∈ M) (a : A₀ ∈ M)
    (h : F ∈ M) (u : UniqueValues F) :
    ∃ H ∈ M, H ∈ N ∧ (∀ x ∈ prod Λ Π₀, ∀ y ∈ A₀, pair x y ∈ F → pair x y ∈ H) ∧
      ∀ x ∈ prod Λ Π₀, Lists M I (slot A₀ H x) := by
  have m := c.left.1
  have n := c.right.1
  have k := max_mem l p
  have q := prod_sub (sub (le_max_left κ ρ)) (sub (le_max_right κ ρ))
  obtain ⟨β,d,L,b,b',g⟩ := pack_common m n k (c.ord _ k) (isOrdinal_toZFSet _)
  have y := m.product l p
  have y' := n.product (c.ord _ l) (c.ord _ p)
  have e := m.compose_mem d y a b h
  have s : UniqueValues (Iteration.compose β.toZFSet (prod Λ Π₀) A₀ L F) := by
    intro i x y r t
    obtain ⟨_,_,j,_,v,w⟩ := pair_mem_compose.mp r
    obtain ⟨_,_,k,_,z,o⟩ := pair_mem_compose.mp t
    obtain rfl := isFunc_unique g.1.2.1 v z
    exact u w o
  obtain ⟨T,i,j,r,t⟩ := c.table d a e s
  refine ⟨_,Stationary.read_mem m y a d b i,Stationary.read_mem n y' (c.ord _ a) (c.ord _ d) b' j,?_,?_⟩
  · intro x x' y y' z
    obtain ⟨v,w,f⟩ := g.2 _ (q x')
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨x',y'⟩,v,w,f,
      r _ w _ y' (pair_mem_compose.mpr ⟨w,y',x,x',f,z⟩)⟩
  intro x x'
  obtain ⟨v,w,f⟩ := g.2 _ (q x')
  apply (t _ w).adjust (fun _ j => j)
  intro y hy
  obtain ⟨y',z⟩ := mem_sep.mp hy
  obtain ⟨_,u,_,g',r⟩ := pair_filterPairs.mp z
  obtain rfl := reverse_unique g f g'
  exact mem_sep.mpr ⟨y',r⟩
end Aligned

end
end CanonicalContinuum.Recovery
