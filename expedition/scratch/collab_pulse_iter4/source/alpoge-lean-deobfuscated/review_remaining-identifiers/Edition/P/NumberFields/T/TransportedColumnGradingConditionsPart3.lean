/- Reading edition
Defines transported coordinate gradings and conditions for cancellation, column
approximation, common auxiliary coordinates and compatible gradings for updated coordinate
families.
-/

import P.NumberFields.T.TaggedBasisAndOrbitLineTransportPart3
import P.NumberFields.C.CoordinateAndColumnTorusRenamingPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

def transportedCoordGrading {S : Scheme2 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : OrbitLineRealization S U lam m) (h : finiteRenamingGroup) (g : LinearGroup p m) (a : ℕ) :
    GradingRep W.M :=
  GradingRep.map (R.hφ.comp (W.hActDim h)) (GradingRep.map (R.X.act.hom_preserves_rank g) (R.X.coordGrading a))

def TransportedGradingCancellation : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (h : finiteRenamingGroup) (g : LinearGroup p m) (l : A),
    Uniform2 (fun ω α => Z α ω) → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ k, rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndex A k)))) = Z k) →
    ∀ a, (transportedCoordGrading R h g (positiveIndex A l)).CancelsOnSteps (S.primePowerCombination (indicatorWeight U) (m + 1) Z a)

def TransportedColumnApproximation : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (h : finiteRenamingGroup) (g : LinearGroup p m) (l : A),
    Uniform2 (fun ω α => Z α ω) → g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ k, rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector (positiveIndex A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (ResidueClosureWittVectors p)) a (t : (PrimeFieldClosure p)ˣ), IsFrame2 w →
      HasGeometricApproximation p (fun D => unitAction2 ((transportedCoordGrading R h g (positiveIndex A l)).tor p D (inverseFrobeniusUnit D t)) • orbitFrameCombination R Z w a)
        (orbitFrameCombination R Z (scaleWittColumn l t w) a)

def CommonCompatibleColumnExtension : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → TransportedGradingCancellation → TransportedColumnApproximation → CoordinateFiltrationRenaming → ColumnTorusRenaming →
  ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (Z Z' : A → SampleDomain → ZMod (p ^ (m + 1))),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → ∃ V : B → SampleDomain → ZMod (p ^ (m + 1)),
      Uniform2 (fun ω α => Sum.elim Z V α ω) ∧ Uniform2 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (m + 1)) (orbitFrameCombination R) (Sum.elim Z V) (.inr b) N ∧
        ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (m + 1)) (orbitFrameCombination R) (Sum.elim Z' V) (.inr b) N

def UpdatedCoordinateGradingExistence : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → TransportedGradingCancellation → TransportedColumnApproximation → CoordinateFiltrationRenaming → ColumnTorusRenaming →
  ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A) (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (m + 1)) (orbitFrameCombination R)
        (Function.update (fun k => coordForm ι (basisVector (i k) : LevelVector p m)) l (coordForm ι (∑ k, c k • basisVector (i k) : LevelVector p m))) l N ∧
      N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (∑ k, c k • basisVector (i k) : LevelVector p m)) ∧
      N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) (i l))

end ArithmeticCore.NumberFields.AuxiliaryEstimates
