import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.TransferStatement
import GaussianModel.FormsAsCovers.Correspondence.Main

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link

section
variable (K : Type) [Field K] [NumberField K]
def Splits (v : Pl ℚ) : Prop := ∀ w : Pl K, w.under (𝓞 ℚ) = v → w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 1
end
def IsPotentiallyAutomorphic (γ : Sys ℚ) : Prop := ∃ (d : ℕ) (S₀ : Finset (Pl ℚ)), ∀ P : Finset (Pl ℚ), Disjoint P S₀ →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K ≤ d ∧ (∀ v ∈ P, Splits K v) ∧ IsWeaklyAutomorphic (res K γ)
def RationalInductionAndBaseChange : Prop := ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K ∧ BaseChangeExists ℚ K
def Potential : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsPotentiallyAutomorphic γ
def Geo : Prop := ∀ n ≥ 3, ∀ f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField, FormsAsCovers.Close.Geometry f
def ParametersOfPotentialAutomorphy : Prop := RationalInductionAndBaseChange → Geo → Potential → Nonempty Frame3 ∧
  (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
    ∃ X : Frame3, ∀ (K : Type) [Field K] [NumberField K] α, X.RepK K α ↔ LanglandsGroupTheory.Represents Θ α) ∧
  ∀ (K : Type) [Field K] [NumberField K], ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f
def ConclusionsOfTransfersAndPotential : Prop := AdelicTransferComparison.Transfers → Potential →
  Main.Laplace ∧ ZeroCharacter ∧ LeastEigenvalue ∧ ∀ (K : Type) [Field K] [NumberField K],
    ((∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
      (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
      EndsOver K ∧ LiftsAndGrandRiemann K ∧ ∀ (M : Type) [Field M] [NumberField M] [Algebra K M], C1 K M ∧ BaseChangeExists K M) ∧
    ((FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) ∧ LiftsAtInfinity K ∧ ArtinIrreducible K ∧ ArtinEverywhere K) ∧
    ExactLifts K ∧ CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ CompletedRiemannHypothesisPairs K ∧ CompletedRiemannHypothesisLifts K
def PotentialOfImaginaryQuadratic : Prop := (∀ (k : Type) [Field k] [NumberField k] [AutomorphicGLn.Statement.IsImaginaryQuadratic k], ∃ F : AutomorphicGLn.Statement.Forms k, F.SatisfiesClassicalTheorems) → Potential

end GeneralLinearForms.Descent
