import Continuum.BinarySize
namespace CanonicalContinuum.Arithmetic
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
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

open CanonicalContinuum.ChainCondition

open CanonicalContinuum.Diagram.Blocks

open CanonicalContinuum.Diagram

def RealizedBlock (V : Z) (γ ε : UniversalDet.Ord) (bit : Prop) :=
  ∃ (M : Z) (δ : UniversalDet.Ord) (G H D : Z),
    ModelsZF M ∧ (M : Set Z).Countable ∧ Rows.Level M γ ∧
    δ.toZFSet ∈ M ∧ Seed.Permit M γ.toZFSet δ.toZFSet ∧ GenericRow M γ δ G ∧
    ε.toZFSet ∈ extension M G ∧ Seed.Permit (extension M G) δ.toZFSet ε.toZFSet ∧
    GenericRow (extension M G) δ ε H ∧
    Last (extension (extension M G) H) γ ε bit D ∧ ShortLists D V ε

variable {ℓ : UniversalDet.Ord → UniversalDet.Ord}

structure Boundary (B V : Z) (ℓ : UniversalDet.Ord → UniversalDet.Ord) : Prop where
  blocks : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V →
    RealizedBlock V (ℓ i) (ℓ (i+1)) (Bit B i.toZFSet)
  limits : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V → Order.IsSuccLimit i →
    ∃ (M : Z) (σ : UniversalDet.Ord), σ.toZFSet ∈ M ∧
      IsLUB (ℓ '' Set.Iio i) σ ∧ Rows.AtLimit M σ (ℓ i) ∧ ShortLists M V (ℓ i)

theorem Boundary.pattern (w : Boundary B V ℓ) : Pattern B V ℓ := by
  intro i z
  obtain ⟨M,δ,G,H,D,m,c,l,a,r,g,b,s,h,u,t⟩ := w.blocks i z
  obtain ⟨_,o⟩ := single_block m c l a r g b s h u
  obtain ⟨_,v,n,e,f,_⟩ := o.lasts t
  refine ⟨δ,v,n,?_,f⟩
  intro k
  obtain ⟨F,x,y,_⟩ := e k
  exact ⟨F,x,isFunc_unique y.1,y.2⟩

theorem Boundary.scheme (m : ModelsZF V) (w : Boundary B V ℓ) : Scheme V ℓ := by
  constructor
  · intro i h
    obtain ⟨M,δ,G,H,D,n,c,l,a,r,g,b,s,f,u,t⟩ := w.blocks i h
    exact t.sub (single_block n c l a r g b s f u).2.start.cardinal.1
  · intro i h
    have z := m.trans _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ i))
    obtain ⟨δ,b,c,_⟩ := w.pattern i z
    exact ⟨δ,b,c⟩
  intro i h o
  obtain ⟨M,σ,a,u,r,v⟩ := w.limits i h o
  exact ⟨σ,v.sub a,u,v.limit a le_rfl r⟩

theorem coded (u : Prefixes B V) (w : Boundary B V ℓ) :
    HOD V = HOD B :=
  Blocks.same u (w.scheme u.model.1) w.pattern

theorem two_coded {ℓ' : UniversalDet.Ord → UniversalDet.Ord}
    (u : Prefixes B V) (w : Boundary B V ℓ) (v : Prefixes B N) (t : Boundary B N ℓ') :
    HOD V = HOD B ∧ HOD N = HOD B := ⟨coded u w,coded v t⟩

end
end CanonicalContinuum.Arithmetic
