import Continuum.ConstructTable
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

theorem ground_relation (w : Control M P R δ) (c : SmallChoice M δ)
    (g : Forcing.Generic M P R G) (v : B ∈ M) (a : A ∈ M) (u : W ∈ V₁)
    (t : Total B A W) :
    ∃ U ∈ M, Total B Y₀ U ∧ ∀ x ∈ B, ∀ Y ∈ Y₀, pair x Y ∈ U →
      ∃ a ∈ A, ReadsOne G A Y a ∧ pair x a ∈ W := by
  have m := w.base.model
  have o := w.base.order
  have n : Y₀ ∈ M := m.power _ (m.product a o.conditions)
  obtain ⟨T,h,d,rfl⟩ := (nice_iff w.base g (m.product v a) t.1).mp u
  have z := (mem_inter.mp h).2
  obtain ⟨p,i,r⟩ := localize w.base g v a z d t
  have j := g.cond _ i
  let U := filterPairs (prod B Y₀) (Good P R A T p)
  have k : U ∈ M := by
    let y := fun a : Fin 5 => some (some (some a))
    have e : InModel M ![P,R,A,T,p] := by
      intro l; fin_cases l; exact o.conditions; exact o.order; exact a; exact z
      exact m.trans _ o.conditions j
    exact Long.filter_in m (m.product v n)
      (good_code (y 0) (y 1) (y 2) (y 3) (y 4) (some none) none) e (fun _ _ _ => Iff.rfl)
  refine ⟨U,k,⟨by unfold U filterPairs; exact sep_subset,?_⟩,?_⟩
  · intro x l
    obtain ⟨Y,h,b⟩ := good w c v a z j r l
    exact ⟨Y,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,h⟩,b⟩⟩
  intro x l Y y e
  obtain ⟨a,h,b,q⟩ := evaluate w.base g a y i (pair_filterPairs.mp e).2
  exact ⟨a,h,b,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨l,h⟩,q⟩⟩

end
end CanonicalContinuum.Mixture
