/- Reading edition
Specifies orbit line realization, tagged coordinate renaming, compatibility of realized
lines, integral basis transport and invariance under admissible coordinate shears.
-/

import P.NumberFields.O.OrbitLineFrameRealizationPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

def OrbitLineRealizationExistence : Prop := (ForAllOddPrimeTorusOrbits fun X => Nonempty (WittOrbitLines X)) →
  ForAllAdmissibleSchemes fun S U lam m => Nonempty (OrbitLineRealization S U lam m)

def TaggedCoordinateRenaming : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A] [DecidableEq A]
  (Z : A → SampleDomain → ZMod (p ^ (m + 1))), Uniform2 (fun ω α => Z α ω) →
    ∀ k, rename2 (chooseBasisRenaming m Z) (coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndex A k) : LevelVector p m)) = Z k

def RealizedLineRenamingCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : OrbitLineRealization S U lam m) (h h' : finiteRenamingGroup) (g : LinearGroup p m) (v : WittCoordinates3 p) (j : ℕ), v 0 = 0 → v.IsPrimitive3 → j ≤ m + 1 →
    g.1 (basisVector 0) = basisVector 0 → modularAction g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → rename2 h' (coordForm (Function.Embedding.refl ℕ) (basisVector l : LevelVector p m)) =
      rename2 h (coordForm (Function.Embedding.refl ℕ) (g.1 (basisVector l)))) →
    h' • mapFilt R.hφ (R.Λ.line v j) = h • mapFilt R.hφ (R.Λ.line (liftedGeneratorAction g v) j)

def RealizedLineRenamingReduction : Prop := OrbitLineRenamingCompatibility → RealizedLineRenamingCompatibility

def TaggedBasisTransport : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] (Z : A' → SampleDomain → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : LinearGroup p m, g.1 (basisVector 0) = basisVector 0 ∧ modularAction g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (basisVector (positiveIndex A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (basisVector (positiveIndex A' β) : LevelVector p m)

def DigitShearCompatibility : Prop := ForAllAdmissibleSchemes fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → Uniform2 (fun ω α => E α ω) →
    (∀ k, level2 (fun j => a (α, j)) (k + i) ≤ level2 (fun j => a (γ, j)) k) →
    S.primePowerCombination (indicatorWeight U) (m + 1) (Function.update E α fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.primePowerCombination (indicatorWeight U) (m + 1) E a

end ArithmeticCore.NumberFields.AuxiliaryEstimates
