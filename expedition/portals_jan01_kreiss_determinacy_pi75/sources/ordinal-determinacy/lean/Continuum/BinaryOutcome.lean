import Continuum.ChainChoice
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
variable {C Q Z₁ Z₂ H₁ H₂ c f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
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

def Added (V : Z) (γ ε : UniversalDet.Ord) (K : Z) :=
  Forcing.Generic V (Binary.conditions V γ.toZFSet ε.toZFSet)
    (reverse (Binary.conditions V γ.toZFSet ε.toZFSet)) K

structure Outcome (M D : Z) (γ δ ε : UniversalDet.Ord) (bit : Prop) : Prop extends
    ShortLists M D γ where
  start : Rows.Level D γ
  middle : Rows.Level D δ
  finish : Rows.Level D ε
  low : Next D γ δ
  high : Next D δ ε
  zero : ¬ bit → Lists D δ.toZFSet (Matrix.space D γ.toZFSet)
  one : bit → LargePower D γ.toZFSet ε.toZFSet

namespace Double
variable (d : Double M N V γ δ ε) {bit : Prop}
include d

theorem skip (h : ¬ bit) : Outcome M V γ δ ε bit := by
  obtain ⟨a,b,c,e,f,g,_,_,_,k,_⟩ := d.arithmetic
  exact ⟨g,a,b,c,e,f,fun _ => k,fun t => (h t).elim⟩

theorem controlled (c : (V : Set Z).Countable) :
    Control V (Binary.conditions V Γ E₀) (reverse (Binary.conditions V Γ E₀)) δ := by
  have w := d.second.ready
  exact ⟨Binary.base d.ready,c,d.second.sub w.row,Ordinal.omega0_pos.trans w.infinite,
    d.second.level.dc _ w.below,Binary.after_two d⟩

theorem add (c : (V : Set Z).Countable) (g : Added V γ ε K) (h : bit) :
    Outcome M (extension V K) γ δ ε bit := by
  obtain ⟨a,b,e,f,j,r,_⟩ := d.arithmetic
  have l := d.first.ready.below
  have o := d.second.ready.below
  have w := d.controlled c
  have p := w.base
  have k : ShortLists V (extension V K) γ :=
    ⟨p.model,p.zf g,fun _ i => p.ground g i,fun _ i _ => Binary.old d.ready g i⟩
  have v := short_choice p.model w.length b.dc
  have z : ∀ τ < ε, HistoryDC (extension V K) τ := fun τ u =>
    Mixture.preserve w v g (p.model.trans _ e.cardinal.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr u))
      (e.dc τ u)
  exact ⟨r.compose k le_rfl,
    ⟨a.infinite,k.cardinal le_rfl a.cardinal,(k.regular le_rfl a.cardinal.1).mp a.regular,
      fun _ t => z _ ((t.trans l).trans o)⟩,
    ⟨b.infinite,w.cardinal le_rfl b g,w.regular le_rfl b g,fun _ t => z _ (t.trans o)⟩,
    ⟨e.infinite,w.cardinal o.le e g,w.regular o.le e g,z⟩,
    w.next le_rfl b g a.cardinal.1 f,w.next o.le e g b.cardinal.1 j,
    fun t => (t h).elim,fun _ => Binary.large d.ready g⟩

end Double

end
end CanonicalContinuum.Arithmetic
