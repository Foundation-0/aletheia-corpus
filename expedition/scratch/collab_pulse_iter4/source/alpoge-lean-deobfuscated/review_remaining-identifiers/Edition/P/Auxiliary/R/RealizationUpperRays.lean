/- Reading edition
Defines realizations of partition paths, imported upper bounds for functionals, and
truncated scaled subobjects whose suprema give upper rays and stacked spans.
-/

module

public import P.Analytic.S.SingleModuleReexportG
public import P.Auxiliary.S.ShiftDataRealizationExists
public import P.Auxiliary.R.ReductionsOfClosedTheoriesAndLiftedActions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N]

structure Realization (Q : PartitionPath N → Prop) (f : Functional N) where
  T : Closed2
  U : PartitionPath N → T.Sub Unit
  U_zero : U PartitionPath.zeroPath = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toMeasuredLattice.GeneralPosition2 fun p : {x // Q x} × ℝ => T.scale2 p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ), s.IsStandard Q →
    T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan s.v fun i => T.scale2 (-s.β i) (U (s.x i))) = f s

structure NestedPowerBound (Q : PartitionPath N → Prop) (J f : Functional N) : Prop where
  additionLawsExistIff : IsAdmissibleFunctional Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ), s.IsStandard Q → f s ≤ J s

variable {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}
theorem IsPartitionModel.nestedBound_self (h : IsPartitionModel Q J Δ) : NestedPowerBound Q J J :=
  ⟨h.functional_axioms, fun _ _ => le_rfl⟩
theorem IsPartitionModel.nestedBound_at_prime (h : IsPartitionModel Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : NestedPowerBound Q J (Δ ℓ) :=
  ⟨h.primeDefects.prime_functional_axioms ℓ hℓ, h.primeDefects.le ℓ hℓ⟩
def SatisfiesHingeLaw (Q : PartitionPath N → Prop) (f : Functional N) : Prop :=
  ∀ (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ), Q x → Q x' → PartitionPath.ComparableOn I x x' →
    f (PathScheme.pairOfPaths x x' ϑ) = ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ

namespace Realization
variable (R : Realization Q f)
def truncatedScaledSub (x : PartitionPath N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.scale2 (Real.exp t * β) (R.U (x.rescaleTime (Real.exp t)))
def upperRay (x : PartitionPath N) (β : ℝ) : R.T.Sub Unit := R.T.closedInf (Set.range (R.truncatedScaledSub x β))
def towerSpan {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : PathScheme N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  SubmoduleModel.Sub.columnImageSpan s.v fun i => R.upperRay (s.x i) (b - s.β i)

end Realization

end AuxiliaryTheory
