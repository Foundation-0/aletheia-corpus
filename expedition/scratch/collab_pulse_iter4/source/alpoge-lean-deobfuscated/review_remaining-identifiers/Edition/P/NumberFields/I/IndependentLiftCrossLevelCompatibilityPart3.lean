/- Reading edition
Defines cross-level grading and row compatibility conditions for coordinate lifts
depending on finitely many coordinates that exclude the second distinguished coordinate.
-/

import P.NumberFields.C.CrossLevelResidueFrameReductionsPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def CrossLevelColumnGradings : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ)
    (family10 : SampleDomain → ZMod (p ^ (m + 1))), IsAdmissibleFrameCombination S U lam m ξ → IsAdmissibleFrameCombination S U lam o compositeMap →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    (∃ I : Finset CoordSlot, pairIndex p m ι 1 ∉ I ∧ DependsOn family10 (I : Set CoordSlot)) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    (∃ N : GradingRep W.M, ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0) true N ∧
      N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) ∧ N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1)) ∧
    ∃ N' : GradingRep W.M, ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (o + 1)) compositeMap
        (fun b ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω)) false N' ∧
      N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) ∧ N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0)

def CrossLevelGradingReduction : Prop := ColumnTorusRenaming → CoordinateFiltrationRenaming → CrossLevelColumnGradings

def StandardPairLevelCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ)
    (family10 : SampleDomain → ZMod (p ^ (m + 1))) (c : ℕ) (t : PrimeFieldClosure p), IsAdmissibleFrameCombination S U lam m ξ → IsAdmissibleFrameCombination S U lam o compositeMap →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    (∃ I : Finset CoordSlot, pairIndex p m ι 1 ∉ I ∧ DependsOn family10 (I : Set CoordSlot)) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    compositeMap (fun b ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω))
             (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0) (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def StandardPairCompatibilityReduction : Prop := FiltrationApproximationLaws → IntegralRowLevelCompatibility → CrossLevelColumnGradings → CrossLevelTorusApproximation → StandardPairLevelCompatibility

def TwoCoordinateRowReduction : Prop := StandardPairLevelCompatibility → ForAllAdmissibleSchemes fun S U lam m => RowLevelCompatibility S U lam m IsTwoCoordinateTeichmullerRow

end ArithmeticCore.NumberFields.AuxiliaryEstimates
