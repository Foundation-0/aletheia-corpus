import Continuum.RegularPreserved
namespace CanonicalContinuum.Mixture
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
local notation "Y₀" => Matrix.space M (prod A P)

def Total (B A W : Z) := W ⊆ prod B A ∧ ∀ x ∈ B, ∃ a ∈ A, pair x a ∈ W
def Offers (P R A T x p : Z) := ∃ q ∈ P, relates R q p ∧ ∃ a ∈ A, pair (pair x a) q ∈ T
def ReadyAt (P R B A T p : Z) :=
  ∀ x ∈ B, ∀ q ∈ P, relates R q p → Offers P R A T x q

theorem offers_code (p r a t x q : ι) :
    Expressible (fun _ v => Offers (v p) (v r) (v a) (v t) (v x) (v q)) := by
  unfold Offers relates
  apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.bounded
  exact Limit.pair_link _ _ _ _

theorem localize (b : Base M P R) (g : Forcing.Generic M P R G)
    (v : B ∈ M) (a : A ∈ M) (z : T ∈ M) (d : Down (prod B A) R T)
    (e : Total B A (readBits (prod B A) G T)) : ∃ p ∈ G, ReadyAt P R B A T p := by
  let D := P.sep (fun q => ∃ x ∈ B, ¬ Offers P R A T x q)
  have h : Expressible (fun _ (f : Option (Fin 5) → Z) => ∃ x ∈ f (some 0),
      ¬ Offers (f (some 1)) (f (some 2)) (f (some 3)) (f (some 4)) x (f none)) := by
    apply Expressible.bounded
    exact (offers_code _ _ _ _ _ _).neg
  have l := b.order.conditions
  have u : D ∈ M := h.sep b.model l ![B,P,R,A,T] (by
    intro i; fin_cases i; exact v; exact l; exact b.order.order; exact a; exact z)
  rcases b.decide g u with ⟨q,j,k⟩|⟨p,i,r⟩
  · obtain ⟨_,x,t,n⟩ := mem_sep.mp k
    obtain ⟨y,o,w⟩ := e.2 x t
    obtain ⟨m,p,c,f⟩ := mem_sep.mp w
    obtain ⟨r,e,h,l⟩ := g.directed q j p c
    exact (n ⟨r,g.cond _ e,h,y,o,d m l f⟩).elim
  exact ⟨p,i,fun x t q y h => Classical.byContradiction fun n =>
    r ⟨q,mem_sep.mpr ⟨y,x,t,n⟩,h⟩⟩

def Reads (G Y a : Z) := ∃ p ∈ G, pair a p ∈ Y

def Good (P R A T p x Y : Z) :=
  (∀ a ∈ A, ∀ q ∈ P, pair a q ∈ Y → pair (pair x a) q ∈ T) ∧
  (∀ a ∈ A, ∀ q ∈ P, pair a q ∈ Y →
    ∀ b ∈ A, ∀ r ∈ P, pair b r ∈ Y → Common P R q r → a = b) ∧
  (∀ q ∈ P, relates R q p → ∃ a ∈ A, ∃ r ∈ P, pair a r ∈ Y ∧ Common P R q r)

theorem good_code (p r a t k x y : ι) :
    Expressible (fun _ v => Good (v p) (v r) (v a) (v t) (v k) (v x) (v y)) := by
  unfold Good Common relates
  apply Expressible.conj
  · iterate 2 apply Expressible.boundedAll
    exact Expressible.impl (by firstOrder) (Limit.pair_link _ _ _ _)
  firstOrder

end
end CanonicalContinuum.Mixture
