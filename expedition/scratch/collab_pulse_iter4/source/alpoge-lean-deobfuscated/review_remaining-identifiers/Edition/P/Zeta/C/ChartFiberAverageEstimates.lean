/- Reading edition
Bounds how chart fiber averages behave under sums of independent inputs, and shows the
averaged family stays close to the original, across radius changes and under stacking.
-/

module

public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.G.GenericFiberBinaryBoxAdditivity
public import P.Zeta.C.ConstantFamilyChartLiftApproximation
public import P.Zeta.C.ChartLiftRadiusChangeStability
public import P.Zeta.C.ChartLiftStackCommutation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

section Points

variable {k : ℕ}

def chartData {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F) (R : ℕ)
    (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) : LocalModels.Data2 w.A.M k :=
  gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y R hy

theorem dist_fiber_add_le {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) {A : SampleDomain → Γ} {X : SampleDomain → Δ} (hAIdentity : Uniform2 (pair2 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hy' : ∀ v, LocalModels.IsIntegerStep (y' v) R')
    (hs : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, Invariant2 A (y v)) (hX : ∀ v, Invariant2 X (y' v)) :
    dist ((chartData hν (fun v => y v ⊞₂ y' v) (R + R') hs).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((chartData hν y R hy).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (chartData hν y' R' hy').supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
  ChartLift2.dist_genericFiber_box_le hν hCoeffBound15 hAIdentity hy hy' hs hA hX

end Points

section WeightDecomposition

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem averaged_const_close {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : StructuralData w Γ) {o : ℝ} (hR : HasUniformBoundedApproximation y (R / t) o) :
    ControlledApprox (averagedStructuralData hν pt t R fun _ => y) y (2 * o + 22 / t) :=
  ChartLift2.controlledApprox_lift_const hν hCoeffBound15 hk ht y hR

theorem averaged_close_of_radius_le {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hRadiusLe7 : R ≤ R') (z : Fin k → StructuralData w Γ) {o : ℝ}
    (hz : ∀ v, HasUniformBoundedApproximation (z v) (R / t) o) : ControlledApprox (averagedStructuralData hν pt t R z) (averagedStructuralData hν pt t R' z) (4 * o + 4 / t) :=
  ChartLift2.controlledApprox_lift_radius_change hν hCoeffBound15 hk ht hRadiusLe7 z hz

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]

theorem averaged_stack_close {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hRadiusLe7 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, StructuralData w (Γ' α)) {o : ℝ} (hz : ∀ v α, HasUniformBoundedApproximation (z v α) (R' / t) o) :
    ControlledApprox (averagedStructuralData hν pt t R fun v => StructuralData.stack (z v)) (StructuralData.stack fun α => averagedStructuralData hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) :=
  ChartLift2.controlledApprox_lift_stack hν hCoeffBound15 hk ht hRadiusLe7 z hz

end WeightDecomposition

end TransferCertificate

end ZetaTheory
