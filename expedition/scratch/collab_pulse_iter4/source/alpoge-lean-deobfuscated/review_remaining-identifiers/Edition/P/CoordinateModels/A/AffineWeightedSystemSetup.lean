/- Reading edition
Sets up affine weighted systems bundling a prime, auxiliary estimate and Witt lift with
basis, and defines degree blocks, leading coefficient spaces, label symmetry, kernel
subspaces and the related filtered subspaces.
-/

module

public import P.CoordinateModels.G.GaussianWittRepresentationModelsPart2
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditionsPart2
import P.CoordinateModels.W.WeightedCountsAndTruncatedDualRanks

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev coordLevel : WittPolynomials.CoordIndex dep → ℕ := fun β => β.1.2
variable {dep}
def coordinatesOverSlots (dep : ι → ℕ) (T : Finset ι) : Finset (WittPolynomials.CoordIndex dep) :=
  Finset.univ.filter fun β => β.1.1 ∈ T
def LayeredIndex (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type :=
  {a : WittPolynomials.WittMultiIndex dep // WittPolynomials.dualIndexWeight p 1 a < N}
theorem finite_layeredIndex (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (LayeredIndex p dep N) :=
  Set.Finite.to_subtype (s := {a | WittPolynomials.dualIndexWeight p 1 a < N})
    ((WittPolynomials.finite_weight_le_of_pos
      (w := fun β : WittPolynomials.CoordIndex dep => 1 / (p : ℝ) ^ β.1.2)
      (fun _ => one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.Prime.pos Fact.out)) _)) N).subset
      (Set.setOf_subset_setOf.2 fun _ => le_of_lt))
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (LayeredIndex p dep N) :=
  @Fintype.ofFinite _ (finite_layeredIndex p N)

structure WittLiftWithBasis (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A]
    (T : WittPolynomials.WittMultiIndex (WittPolynomials.slotLengths dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, WittPolynomials.CoordPolynomial (PrimeFieldClosure2 p) dep →ₗ[PrimeFieldClosure2 p] WittPolynomials.TruncatedDual p dep (PrimeFieldClosure2 p) N
  e : (ι → ℤ) → WittPolynomials.CoordPolynomial (PrimeFieldClosure2 p) dep
  ϱ : WittPolynomials.CoordPolynomial (PrimeFieldClosure2 p) dep →ₐ[PrimeFieldClosure2 p] A
  μ : WittPolynomials.CoordPolynomial (PrimeFieldClosure2 p) dep →ₐ[PrimeFieldClosure2 p] A
  dist : WittPolynomials.WittDualityData p dep (PrimeFieldClosure2 p) π e
  lift : WittPolynomials.Lift p (PrimeFieldClosure2 p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (LayeredIndex p dep N) (PrimeFieldClosure2 p) (WittPolynomials.TruncatedDual p dep (PrimeFieldClosure2 p) N)
  bas_eq_proj_monomial : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure AffineWeightedSystem (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)
  κ : ℝ
  X : GeometricPoint2 p Ω (coordLevel dep) κ
  P : AuxiliaryEstimateParameters
  ok : P.withinBounds (coordLevel dep) κ
  linearSubstitution : ℕ
  m : AsympMonotone X P linearSubstitution
  cut : P.R + P.Δ + 3 ≤ p
  h : WittLiftWithBasis p (dep := dep) m.a.T linearSubstitution P.N
attribute [instance] AffineWeightedSystem.hp

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem dep)
def degreeScale : ℝ := ∏ β : WittPolynomials.CoordIndex dep, (S.p : ℝ) ^ β.1.2
def sizeCeiling : ℕ := ⌈S.P.N⌉₊
def degreeBlock (t : WittPolynomials.CoordIndex dep → ℕ) : Set (WittPolynomials.CoordIndex dep → ℕ) :=
  {d | ∀ β, d β / S.p ^ S.linearSubstitution = t β}
def leadingCoefficientSpace (t : WittPolynomials.CoordIndex dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.sub2 (S.degreeBlock t)
def HasLabelSymmetry (s : WittPolynomials.CoordIndex dep → ℕ) (f : S.m.N.toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.linearSubstitution • s) * f
def levelPowerOperator (β : WittPolynomials.CoordIndex dep) : S.m.N.toSubmoduleModel.endomorphismAlgebra := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def monomialKernel : S.m.N.Sub Unit := Sub.comapEnd (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.sizeCeiling))) ⊥
structure GeneralPosition2 (t : WittPolynomials.CoordIndex dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.degreeScale * size2 (S.leadingCoefficientSpace t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.degreeScale * size2 (S.leadingCoefficientSpace t ⊓ S.monomialKernel) ≤ C * S.P.ε * S.P.r
def monomialActionMatrix : Matrix Unit (LayeredIndex S.p dep S.P.N) S.m.N.toSubmoduleModel.endomorphismAlgebra :=
  fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def blockRelationSpace (t : WittPolynomials.CoordIndex dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (LayeredIndex S.p dep S.P.N) :=
  (S.leadingCoefficientSpace t).pow _ ⊓ Sub.comapEndMatrix S.monomialActionMatrix (S.m.lift Z)
def partner (t : WittPolynomials.CoordIndex dep → ℕ)
    (b : Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N)) :
    S.m.N.Sub (LayeredIndex S.p dep S.P.N) :=
  tensorSpan2 (b.map S.h.bas.equivFun.toLinearMap) (S.leadingCoefficientSpace t)
def translatedThresholdSub (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (ratIndicator (coordinatesOverSlots dep T)) 0 ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔
    S.X.CoordPolynomial S.P
def translatedWeightAnnihilator (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N) :=
  WittPolynomials.truncatedAnnihilator S.p dep (PrimeFieldClosure2 S.p) S.P.N
    (WittPolynomials.translatedWeightAbove dep (PrimeFieldClosure2 S.p) (WittPolynomials.integerWittPoint S.p (PrimeFieldClosure2 S.p) z)
      (WittPolynomials.indicatorWeight2 T) θ)
def weightedThresholdSub (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.CoordPolynomial S.P
def lowerWeightAnnihilator (ω : ι → ℝ≥0) (γ : ℝ) :
    Submodule (PrimeFieldClosure2 S.p) (WittPolynomials.TruncatedDual S.p dep (PrimeFieldClosure2 S.p) S.P.N) :=
  WittPolynomials.truncatedAnnihilator S.p dep (PrimeFieldClosure2 S.p) S.P.N
    (WittPolynomials.weightBelow S.p dep (PrimeFieldClosure2 S.p) (fun l => ω l) γ)
end AffineWeightedSystem

def UniformForSmallEpsilon (dep : ι → ℕ) (Q : AffineWeightedSystem dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : AffineWeightedSystem dep, S.P.ε ≤ ε₀ → Q S C

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
