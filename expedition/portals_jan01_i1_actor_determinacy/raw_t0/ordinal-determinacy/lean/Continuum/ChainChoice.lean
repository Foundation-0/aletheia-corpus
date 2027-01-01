import Continuum.AnswerHistory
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

/-- Preservation of each full-history instance. The generic is a parameter.
Only the construction of short antichains uses DC at the chain bound. -/
theorem preserve (w : Control M P R δ) (c : SmallChoice M δ)
    (g : Forcing.Generic M P R G) (j : τ.toZFSet ∈ M) (dc : HistoryDC M τ) :
    HistoryDC V₁ τ := by
  have b := w.base
  have m := b.model
  have n := b.zf g
  have sub := b.ground g
  intro X u L l d
  by_cases h : τ = 0
  · subst τ
    rw [Ordinal.toZFSet_zero]
    exact ⟨∅,n.empty,⟨empty_subset _,fun i h => (notMem_empty i h).elim⟩,
      fun i h => (notMem_empty i h).elim⟩
  have z := Ordinal.toZFSet_mem_toZFSet_iff.mpr (show 0 < τ from pos_iff_ne_zero.mpr h)
  rw [Ordinal.toZFSet_zero] at z
  obtain ⟨x,x',_⟩ := d ∅ z ∅ n.empty
    ⟨empty_subset _,fun i h => (notMem_empty i h).elim⟩
  obtain ⟨A,a,_,e,o⟩ := history_names b g u
  let S := Matrix.space M (prod A P)
  have s : S ∈ M := m.power _ (m.product a b.order.conditions)
  obtain ⟨K,k,v,r⟩ := reader n (b.generic_mem g) (sub a) e (sub s) u ⟨x,x'⟩
  have t := total_requests n sub (sub j) (isOrdinal_toZFSet τ) (sub s) u k v o d
  have y := starts_mem m j s
  have p := request_mem n (sub y) (sub a) (sub j) (sub s) u k e l
  obtain ⟨U,w',q,f⟩ := ground_relation w c g y a p t
  exact run m n sub j s u k v r dc w' q f

end
end CanonicalContinuum.Mixture
