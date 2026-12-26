/- Reading edition
Evaluates an n-fold chain of constant weight-one families as n times a partition element,
then shows that adding a ρ0-weighted family is exactly controlled by the partition family
scaled by r+ρ0.
-/

module

public import P.Zeta.C.ChainedFilterApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.ChainedConstantFamilies

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.BlockIndex3.ChainApproximation ZetaTheory.GradedFlag

variable {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ]

theorem chain_const_eval_eq_nsmul {Θ : Type} (f : Γ → Θ) (n : ℕ) (X : SampleDomain → Γ) :
    (chainPartialSum (fun _ => fibreReweight (w := w) 1 f) n).Y X = (n : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => f (X o)) := by
  induction n with
  | zero =>
    show (0 : w.A.M.F) = ((0 : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => f (X o))
    rw [Nat.cast_zero, MetricCone.zero_smul']
  | succ n ih =>
    show (chainPartialSum (fun _ => fibreReweight (w := w) 1 f) n).Y X ⊞₂ (fibreReweight (w := w) 1 f).Y X = _
    rw [ih, fibreReweight_Y, AuxiliaryTheory.MetricCone.smul_box_smul_same]
    push_cast
    rfl

theorem chain_add_controlled_by_scaled {Θ : Type} (T : Γ → Θ) (r : ℕ) (ρ₀ : ℝ≥0) :
    ControlledApprox (add (chainPartialSum (fun _ => fibreReweight (w := w) 1 T) r) (fibreReweight ρ₀ T)) (scaledPartitionFamily2 ((r : ℝ≥0) + ρ₀) T) 0 := by
  intro X _
  show dist ((chainPartialSum (fun _ => fibreReweight (w := w) 1 T) r).Y X ⊞₂ (fibreReweight (w := w) ρ₀ T).Y X)
    (((r : ℝ≥0) + ρ₀) • partitionValue w.A.toEquivariantModel fun o => T (X o)) ≤ 0
  rw [chain_const_eval_eq_nsmul, fibreReweight_Y, AuxiliaryTheory.MetricCone.smul_box_smul_same, dist_self]

end ZetaTheory.GradedFlag.ChainedConstantFamilies
