import Continuum.PermittedRow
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
open CanonicalContinuum.Diagram.Blocks

structure Double (M N V : Z) (γ δ ε : UniversalDet.Ord) : Prop where
  first : Row M N γ δ
  second : Row N V δ ε

namespace Double
variable (d₀ : Double M N V γ δ ε)
include d₀

theorem ready : Ready V γ ε :=
  let j := d₀.first.ready
  let k := d₀.second.ready
  let a := d₀.second.toShortLists
  have level : Rows.Level V γ :=
    ⟨j.infinite,a.cardinal j.below.le d₀.first.keeps.cardinal,
     (a.regular j.below.le (d₀.first.sub j.row)).mp d₀.first.keeps.regular,
     fun _ l => d₀.second.level.dc _ ((l.trans j.below).trans k.below)⟩
  level.ready a.tgt d₀.second.level.cardinal.1 (j.below.trans k.below)

theorem arithmetic :
    Rows.Level V γ ∧ Rows.Level V δ ∧ Rows.Level V ε ∧ Next V γ δ ∧ Next V δ ε ∧
    ShortLists M V γ ∧ Lists V Γ (SmallGraphs V Γ) ∧
    Binary.conditions V Γ E₀ = Binary.conditions N Γ E₀ ∧
    Matrix.space V Γ = Matrix.space N Γ ∧ Lists V Θ (Matrix.space V Γ) ∧
    SmallPower V Γ := by
  have a := d₀.first
  have b := d₀.second
  have v := b.toShortLists
  have u := a.sub a.ready.row
  have l := a.ready.below
  have m := d₀.ready
  have z := v.next u a.advance le_rfl
  have h := b.power l
  have j := v.graphs l.le u
  have g := Gap.enlarge a.graphs v.sub
  rw [← j] at g
  exact ⟨⟨m.infinite,m.cardinal,m.regular,m.dc⟩,b.keeps,b.level,z,b.advance,
    a.toShortLists.compose v l.le,g,(show ShortLists N V γ from ⟨v.src,v.tgt,v.sub,fun _ p => v.old _ (p.trans l)⟩).binary u b.ready.height,v.power b.ready.row l,h,(small_iff v.tgt m.row z).mpr h⟩

end Double

theorem two_rows (m : ModelsZF M) (c : (M : Set Z).Countable)
    (l : Rows.Level M γ) (a : Θ ∈ M) (r : Seed.Permit M Γ Θ) (g : GenericRow M γ δ G)
    (b : E₀ ∈ V₁) (s : Seed.Permit V₁ Θ E₀) (h : GenericRow V₁ δ ε H) :
    Double M V₁ (extension V₁ H) γ δ ε := by
  have u := row m c l a r g
  exact ⟨u,row u.tgt (extension_countable c G) u.level b s h⟩

end
end CanonicalContinuum.Arithmetic
