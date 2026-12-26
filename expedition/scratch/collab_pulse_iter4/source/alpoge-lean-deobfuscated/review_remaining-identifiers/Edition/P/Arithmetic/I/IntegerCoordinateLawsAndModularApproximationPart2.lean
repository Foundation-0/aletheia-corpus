/- Reading edition
Defines joint laws of integer coordinates, approximation by uniform product measures,
disagreement probabilities, coordinate transformations and approximation by nondegenerate
modular families.
-/

import P.Auxiliary.M.ModularEquidistributionTools
import P.Auxiliary.B.BoxLawTotalVariationLemmas
import P.Auxiliary.T.TotalVariationAndBoxLawLemmas

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels

abbrev IntegerObservable := SampleDomain → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def extendedGroupLaw (Z : σ → IntegerObservable) : Measure (σ → ℤ) := pairConsistencyIndicator.map fun ω α => Z α ω
def JointLawApproximation (Z : σ → IntegerObservable) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ totalVariationDistance (extendedGroupLaw Z) (Measure.pi fun α => uniformExpIntervalMeasure (z α)) ≤ π
def Sized2 (X : IntegerObservable) (x π : ℝ) : Prop := Loc X ∧ totalVariationDistance (pairConsistencyIndicator.map X) (uniformExpIntervalMeasure x) ≤ π
def IsAdapted (Z Z' : σ → IntegerObservable) (π : ℝ) : Prop := prob (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def ControlData (Z : σ → IntegerObservable) (Q : σ → ℕ) (π : ℝ) : Prop :=
  totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => uniformMod (Q α : ℤ)) ≤ π
def renameFamily2 (g : finiteRenamingGroup) (Z : σ → IntegerObservable) : σ → IntegerObservable := fun α => rename2 g (Z α)
def transvectionElem [DecidableEq σ] (Z : σ → IntegerObservable) (α γ : σ) (β χ : ℤ) : σ → IntegerObservable :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def HasEntropyCost (V : τ → IntegerObservable) (w : τ → ℝ) (I' : Finset CoordSlot) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set CoordSlot)) ∧ extendedGroupLaw V = Measure.pi fun β => uniformExpIntervalMeasure (w β)
def twoScaleError (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def ModApprox [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IntegerObservable) (E : σ → SampleDomain → ZMod q) (p : ℝ) : Prop :=
  Uniform2 (fun ω α => E α ω) ∧ prob (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end ArithmeticCore.E
