/- Reading edition
Defines statements that frame combinations reduce to the quartic form at the identity,
depend only on matrices modulo p^(m+1), commute with renamings, and pull back along
integer coordinate changes.
-/

module

public import P.Zeta.O.OrbitLineAndTaggedTransportStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def RealizedCombinationIdentity : Prop := CoordinateRenamingSpec → ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ (m + 1))) a, Uniform2 (fun ω α => E α ω) →
    realizedCombination R E 1 a = S.primePowerCombination (indicatorWeight U) (m + 1) E a

def RealizedCombinationCongruence : Prop := ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (WittRing2 p)) a, Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w →
    (∀ α l, (p : WittRing2 p) ^ (m + 1) ∣ w α l - w' α l) → realizedCombination R Z w a = realizedCombination R Z w' a

def RealizedCombinationRenaming : Prop := CoordinateRenamingSpec → RealizedLineRenamingCompatibility → ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m => ∀ R : OrbitLineRealization S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ (m + 1))) (w : Matrix σ A (WittRing2 p)) a
    (g : finiteRenamingGroup), Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → g • realizedCombination R Z w a = realizedCombination R (fun α => rename2 g (Z α)) w a

def RealizedCombinationIntegralPullback : Prop := CoordinateRenamingSpec → RealizedLineRenamingCompatibility → IntegralMatrixBasisRealization → ForAdmissibleSchemes fun {p} _ _ {_} _ S U lam m =>
  ∀ R : OrbitLineRealization S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → SampleDomain → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (WittRing2 p)) a, Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → HasIndependentResidueRows w →
    realizedCombination R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      realizedCombination R Z (w * L.map (Int.cast : ℤ → WittRing2 p)) a

end ZetaTheory.WittFrameConstruction.WittCoordinates2
