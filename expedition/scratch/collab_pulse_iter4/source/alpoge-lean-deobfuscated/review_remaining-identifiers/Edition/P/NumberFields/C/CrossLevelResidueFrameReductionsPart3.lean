/- Reading edition
Defines cross-level compatibility for integral rows and lifted coordinate pairs, together
with reductions through column gradings and torus approximation to two-coordinate
Teichmüller rows.
-/

import P.NumberFields.A.AffineWittTorusApproximationPart3
import P.NumberFields.C.CoordinateAndColumnTorusRenamingPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def IntegralRowLevelCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)), IsAdmissibleFrameCombination S U lam m ξ →
    IsAdmissibleFrameCombination S U lam o compositeMap → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (ResidueClosureWittVectors p)), Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
      (∀ k, ∃ r : ℤ, (p : ResidueClosureWittVectors p) ^ (o + 1) ∣ w () k - r) →
      compositeMap (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def LiftedPairColumnGradings : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ)
    (family10 : SampleDomain → ZMod (p ^ (m + 1))), IsAdmissibleFrameCombination S U lam m ξ → IsAdmissibleFrameCombination S U lam o compositeMap →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    (∃ N : GradingRep W.M, ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (m + 1)) ξ (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0) true N ∧
      N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) ∧ N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1)) ∧
    ∃ N' : GradingRep W.M, ColumnTorusCompatibility (S.primePowerCombination (indicatorWeight U) (o + 1)) compositeMap
        (fun b ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω)) false N' ∧
      N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) ∧ N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0)

def LiftedPairGradingsOfRenaming : Prop := ColumnTorusRenaming → CoordinateFiltrationRenaming → LiftedPairColumnGradings

def CrossLevelTorusApproximation : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (PrimeFieldClosure p)ˣ) (family10 : SampleDomain → ZMod (p ^ (m + 1))) (N N' : GradingRep W.M), c ≤ o →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    N.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 1 : LevelVector p m)) → N.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p m) 1) →
    N'.up = S.extendedRep (indicatorWeight U) lam ι (toFamily2 (basisVector 0 : LevelVector p o)) → N'.down2 = S.extendedRep (indicatorWeight U) lam ι (hyp (1 : LinearGroup p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      ControlledApprox (unitAction2 (N'.tor p D (inverseFrobeniusUnit D t⁻¹)) •
          S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            coordForm ι (basisVector 1 : LevelVector p m) ω)))
        (unitAction2 (N.tor p D (inverseFrobeniusUnit D t)) •
          S.G (indicatorWeight U) (o + 1) (o + 1) (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            coordForm ι (basisVector 1 : LevelVector p m) ω)))
        (C / (p : ℝ) ^ D)

def LiftedPairLevelCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : WittFrameCombination W (m + 1)) (compositeMap : WittFrameCombination W (o + 1)) (ι : ℕ ↪ ℕ)
    (family10 : SampleDomain → ZMod (p ^ (m + 1))) (c : ℕ) (t : PrimeFieldClosure p), IsAdmissibleFrameCombination S U lam m ξ → IsAdmissibleFrameCombination S U lam o compositeMap →
    (fun ω => PrimeCoordinates.reduce2 p (o + 1) (family10 ω)) = coordForm ι (basisVector 0 : LevelVector p o) →
    Uniform2 (fun ω b => shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω) →
    compositeMap (fun b ω => PrimeCoordinates.reduce2 p (o + 1) (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0 b ω))
             (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (shearedPair family10 (coordForm ι (basisVector 1 : LevelVector p m)) 0) (pairRow ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def AuxiliaryEstimateImplication : Prop := FiltrationApproximationLaws → IntegralRowLevelCompatibility → LiftedPairColumnGradings → CrossLevelTorusApproximation → LiftedPairLevelCompatibility

def TwoCoordinateRowsOfLiftedPairs : Prop := LiftedPairLevelCompatibility → ForAllAdmissibleSchemes fun S U lam m => RowLevelCompatibility S U lam m IsTwoCoordinateTeichmullerRow

end ArithmeticCore.NumberFields.AuxiliaryEstimates
