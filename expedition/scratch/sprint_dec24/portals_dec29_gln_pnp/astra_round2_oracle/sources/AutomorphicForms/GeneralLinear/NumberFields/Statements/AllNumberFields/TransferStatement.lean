import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersStatement
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.Statement
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Statement

namespace GeneralLinearForms.Link
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def BestEnd : Prop := AdelicTransferComparison.Transfers → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F → FormsAsCovers.Statement.Complete Q →
  Main.Laplace ∧ ZeroCharacter ∧ LeastEigenvalue ∧ ∀ (K : Type) [Field K] [NumberField K],
    ((∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
      (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : Sys K, LanglandsGroupTheory.Represents Θ α ↔ IsWeaklyAutomorphic α) ∧
      EndsOver K ∧ LiftsAndGrandRiemann K ∧ ∀ (M : Type) [Field M] [NumberField M] [Algebra K M], C1 K M ∧ BaseChangeExists K M) ∧
    ((FiniteCoverTheory.Statement.Always fun _ N ι => ∀ Λ : LanglandsGroupTheory.Labels N K, InfinitePlacesLabelled Λ ι ∧ WeightsMatch Λ ι) ∧ LiftsAtInfinity K ∧ ArtinIrreducible K ∧ ArtinEverywhere K) ∧
    ExactLifts K ∧ CompletedRiemannHypothesisSystems K ∧ CompletedRiemannHypothesisForms K ∧ CompletedRiemannHypothesisPairs K ∧ CompletedRiemannHypothesisLifts K

end GeneralLinearForms.Link
