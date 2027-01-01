import Continuum.LowNames
namespace CanonicalContinuum.Low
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
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Successor UniversalDet.Search.Code.Small
local notation "BoxP" => prod P Q
local notation "BoxR" => pairOrder P R Q (prod P Q)
open UniversalDet.Foundations
open CanonicalContinuum.Positions
variable {ρ : UniversalDet.Ord}
local notation "I₀" => ρ.toZFSet
local notation "Y₀" => η.toZFSet
variable {high : Bool} {φ ψ : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "WW" => Long.targetWidth high α β
local notation "RR" => Long.targetWidth high β δ
local notation "XX" => extension K H
local notation "PC" => Low.conditions (extension K H) (Ordinal.toZFSet RR) E₀
variable (pair₀ : Long.Pair91 high V U α β δ φ ψ K G P R H Q T)
include pair₀
theorem first_inside : Next K Ω₀ α :=
  (pair₀.before.successor pair₀.before.ground.omega_mem pair₀.before.infinite).mpr pair₀.first

theorem criterion (s : Seeds.Stable V α) (y : Y₀ ∈ V) : Criterion V A₀ Y₀ := by
  have p := pair₀
  have u := unbounded_supercompacts p.outer.1 p.large
  exact Seeds.criterion p.outer p.count u p.first (Seeds.reduce p.outer p.count u p.first s.1) y

theorem letters (y : Y₀ ∈ V) : Berkeley.sets V Y₀ ∈ K := by
  have a := Long.auxiliary pair₀.outer.1 (pair₀.before.sub pair₀.before.width)
  rw [pair₀.exactGround]
  exact a.inside (Positions.alphabet pair₀.outer.1 y)

theorem old_result (s : Seeds.Stable V α) (e : E₀ ∈ K) (l : RR < ε) (y : Y₀ ∈ K)
    (f : Forcing.Generic XX PC (reverse PC) F) :
    result (extension XX F) A₀ Y₀ = Berkeley.sets V Y₀ := by
  have p := pair₀
  have a := p.before.sub y
  have w := ready_at p p.longLists e l
  have j := (row p).above p.longLists.outer.1 (p.longLists.sub p.longLists.width)
  exact via_checks p.before p.comparison.right.count (criterion p s a) (width p)
    (first_inside p).mem y (letters p a) p.longLists.sub (base w) (top w) f
    (fun _ h => compose_lists p.longLists (lists w p.longLists.outer h p.longLists.infinite j))
    (check_names p s e l a)

theorem stable (mm : Reflection.MMPlusPlus V α) : Seeds.Stable V α := by
  have m : Reflection.World V α := ⟨pair₀.outer,pair₀.count,pair₀.large,pair₀.first⟩
  exact Reflection.stable m (Reflection.mm_names m mm)

theorem no_new (mm : Reflection.MMPlusPlus V α) (e : E₀ ∈ K) (l : RR < ε)
    (f : Forcing.Generic XX PC (reverse PC) F) (y : Y₀ ∈ K) :
    result (extension XX F) A₀ Y₀ = Berkeley.sets V Y₀ ∧
    ∀ X ∈ extension XX F, X ⊆ Y₀ →
      (Positions.Test V A₀ Y₀ X ↔ X ∈ Berkeley.sets V Y₀) := by
  have p := pair₀
  have a := old_result p (stable p mm) e l y f
  have w := ready_at p p.longLists e l
  have j := (row p).above p.longLists.outer.1 (p.longLists.sub p.longLists.width)
  have d := compose_lists p.longLists (lists w p.longLists.outer f p.longLists.infinite j)
  refine ⟨a,?_⟩
  intro X x k
  rw [← a,result_iff,and_iff_right (And.intro k x)]
  exact compare_tests (criterion p (stable p mm) (p.before.sub y)) p.before d
    (first_inside p).mem (Limit.Packing.sub (width p)) y

end
end CanonicalContinuum.Low
