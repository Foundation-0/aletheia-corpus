import AbcConjecture.Foundations.Heights.ShearDivision.Residues
import AbcConjecture.Foundations.Heights.ShearDivision.JointLaw
import AbcConjecture.Foundations.Heights.Variables.Basic

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights

abbrev IVar := NameSampleSpace → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def law (Z : σ → IVar) : Measure (σ → ℤ) := UniformNameMeasure.map fun ω α => Z α ω
def IsConfiguration₂ (Z : σ → IVar) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ tv (law Z) (Measure.pi fun α => boxLaw (z α)) ≤ π
def Sized (X : IVar) (x π : ℝ) : Prop := Loc X ∧ tv (UniformNameMeasure.map X) (boxLaw x) ≤ π
def Off (Z Z' : σ → IVar) (π : ℝ) : Prop := pr (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def Res (Z : σ → IVar) (Q : σ → ℕ) (π : ℝ) : Prop :=
  tv (UniformNameMeasure.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => resLaw (Q α : ℤ)) ≤ π
def mvF (g : GG) (Z : σ → IVar) : σ → IVar := fun α => variableMap₂ g (Z α)
def variableShear [DecidableEq σ] (Z : σ → IVar) (α γ : σ) (β χ : ℤ) : σ → IVar :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def Fresh (V : τ → IVar) (w : τ → ℝ) (I' : Finset Name) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set Name)) ∧ law V = Measure.pi fun β => boxLaw (w β)
def pairErr (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def HatAt [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IVar) (E : σ → NameSampleSpace → ZMod q) (p : ℝ) : Prop :=
  Unif (fun ω α => E α ω) ∧ pr (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end AbcNumberFields.E
