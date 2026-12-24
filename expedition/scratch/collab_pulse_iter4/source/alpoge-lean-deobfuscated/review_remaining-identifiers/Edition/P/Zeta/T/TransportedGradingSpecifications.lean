/- Reading edition
Defines gradings transported through generator actions and renamings, and states
cancellation, torus approximation, shared complement, and column grading hypotheses for
realized orbit frame combinations.
-/

module

public import P.Zeta.O.OrbitLineAndTaggedTransportStatements
public import P.Zeta.F.FiltrationAndTorusRenamingStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.M.MeasurableFunctionalCalculus

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

def transportedCoordGrading {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup) (g : LinearGroup p m) (a : ℕ) :
    GradingRep W.M :=
  GradingRep.map (R.hφ.comp (W.hActDim h)) (GradingRep.map (R.X.act.hom_preserves_rank g) (R.X.coordGrading a))

def TransportedGradingStepCancellation : Prop := ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (h : finiteRenamingGroup) (g : LinearGroup p m) (l : A),
    Uniform2 (fun ω α => Z α ω) → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ k, rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndexEmbedding A k)))) = Z k) →
    ∀ a, (transportedCoordGrading R h g (positiveIndexEmbedding A l)).CancelsOnSteps (S.primePowerCombination (indicatorWeight U) (m + 1) Z a)

def TransportedGradingTorusLimit : Prop := CoordinateRenamingSpec → RealizedLineRenamingCompatibility → ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (h : finiteRenamingGroup) (g : LinearGroup p m) (l : A),
    Uniform2 (fun ω α => Z α ω) → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ k, rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndexEmbedding A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittRing2 p)) a (t : (PrimeFieldClosure p)ˣ), HasIndependentResidueRows w →
      IsControlledLimit p (fun D => unitAction2 ((transportedCoordGrading R h g (positiveIndexEmbedding A l)).tor p D (inverseFrobeniusUnit2 D t)) • realizedCombination R Z w a)
        (realizedCombination R Z (scaleTeichmullerColumn l t w) a)

def CommonGradingForExtendedFamilies : Prop := CoordinateRenamingSpec → RealizedLineRenamingCompatibility → TransportedGradingStepCancellation → TransportedGradingTorusLimit → CoordinateHyperplaneValueAndSupport → CompatibleGradingRenaming →
  ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → SampleDomain → ZMod (p ^ (m + 1))),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → ∃ V : B → SampleDomain → ZMod (p ^ (m + 1)),
      Uniform2 (fun ω α => Sum.elim Z V α ω) ∧ Uniform2 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, IsCompatibleCoordinateGrading (S.primePowerCombination (indicatorWeight U) (m + 1)) (realizedCombination R) (Sum.elim Z V) (.inr b) N ∧
        IsCompatibleCoordinateGrading (S.primePowerCombination (indicatorWeight U) (m + 1)) (realizedCombination R) (Sum.elim Z' V) (.inr b) N

def CompatibleGradingForLinearCombination : Prop := CoordinateRenamingSpec → RealizedLineRenamingCompatibility → TransportedGradingStepCancellation → TransportedGradingTorusLimit → CoordinateHyperplaneValueAndSupport → CompatibleGradingRenaming →
  ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, IsCompatibleCoordinateGrading (S.primePowerCombination (indicatorWeight U) (m + 1)) (realizedCombination R)
        (Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l (coordForm ι (∑ k, c k • basisVector (i k) : LevelVector p m))) l N ∧
      N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (∑ k, c k • basisVector (i k) : LevelVector p m)) ∧
      N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) (i l))

end ZetaTheory.WittFrameConstruction.WittCoordinates2
