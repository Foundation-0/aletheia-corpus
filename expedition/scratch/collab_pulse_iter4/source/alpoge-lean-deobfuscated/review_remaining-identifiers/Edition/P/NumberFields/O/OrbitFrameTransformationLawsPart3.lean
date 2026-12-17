/- Reading edition
Defines conditions governing orbit frame combinations under identity matrices, congruence
modulo prime powers, coordinate renaming and integral changes of coordinates.
-/

import P.NumberFields.T.TaggedBasisAndOrbitLineTransportPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def OrbitFrameBaseLaw : Prop := TaggedCoordinateRenaming → ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ (m + 1))) a, Uniform2 (fun ω α => E α ω) →
    orbitFrameCombination R E 1 a = S.primePowerCombination (indicatorWeight U) (m + 1) E a

def FrameCombinationCongruence : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (ResidueClosureWittVectors p)) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
    (∀ α l, (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ w α l - w' α l) → orbitFrameCombination R Z w a = orbitFrameCombination R Z w' a

def FrameCombinationRenaming : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (w : Matrix σ A (ResidueClosureWittVectors p)) a
    (g : finiteRenamingGroup), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → g • orbitFrameCombination R Z w a = orbitFrameCombination R (fun α => rename2 g (Z α)) w a

def OrbitFramePullbackLaw : Prop := TaggedCoordinateRenaming → RealizedLineRenamingCompatibility → TaggedBasisTransport → ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m =>
  ∀ R : OrbitLineRealization S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → SampleDomain → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (ResidueClosureWittVectors p)) a, Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → IsFrame2 w →
    orbitFrameCombination R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      orbitFrameCombination R Z (w * L.map (Int.cast : ℤ → ResidueClosureWittVectors p)) a

end ArithmeticCore.NumberFields.AuxiliaryEstimates
