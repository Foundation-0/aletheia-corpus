import Continuum.PredenseRun
namespace CanonicalContinuum.ChainCondition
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

structure Control (M P R : Z) (δ : UniversalDet.Ord) : Prop where
  base : Base M P R
  count : (M : Set Z).Countable
  length : δ.toZFSet ∈ M
  positive : 0 < δ
  choice : HistoryDC M δ
  chain : Binary.Chain M P R δ

namespace Control
variable (w : Control M P R δ)
include w

theorem maximal (d : D ∈ M) (s : D ⊆ P) :
    ∃ α < δ, ∃ F ∈ M, IsFunc α.toZFSet D F ∧ Separated α.toZFSet P R F ∧
      Maximal α.toZFSet P R D F := by
  have m := w.base.model
  by_cases o : D.Nonempty
  · obtain ⟨F,h,f,e⟩ := attempt w.base w.length w.choice d o
    let A := {i : Z | i ∈ Θ ∧ ¬ ∀ p, pair i p ∈ F → New i P R F p}
    have u : A.Nonempty := by
      by_contra k
      exact no_full w.chain h s f (fun _ l => Classical.byContradiction fun z => k ⟨_,l,z⟩)
    obtain ⟨i,⟨a,r⟩,v⟩ := ZFSet.mem_wf.has_min A u
    obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp a
    have j := isOrdinal_toZFSet δ
    refine ⟨α,l,_,take_mem m (m.trans _ w.length a) h,
      take_function f (j.isTransitive _ a),?_,?_⟩
    · intro i b p y
      have z : ∀ p, pair i p ∈ F → New i P R F p :=
        Classical.byContradiction fun k => v i ⟨j.mem_trans b a,k⟩ b
      intro x t q q' k
      exact z p (take_pair.mp y).1 x t q q' (take_pair.mp k).1
    intro p k
    by_contra g
    refine r (fun _ t => e _ a _ t ⟨p,k,?_⟩)
    intro y b q q' u x
    exact g ⟨y,b,q,q',take_pair.mpr ⟨u,b⟩,x⟩
  refine ⟨0,w.positive,∅,m.empty,?_,?_,fun _ h => (o ⟨_,h⟩).elim⟩
  · rw [Ordinal.toZFSet_zero]
    exact ⟨empty_subset _,fun a i => (notMem_empty a i).elim⟩
  rw [Ordinal.toZFSet_zero]
  exact fun a i => (notMem_empty a i).elim

end Control

end
end CanonicalContinuum.ChainCondition
