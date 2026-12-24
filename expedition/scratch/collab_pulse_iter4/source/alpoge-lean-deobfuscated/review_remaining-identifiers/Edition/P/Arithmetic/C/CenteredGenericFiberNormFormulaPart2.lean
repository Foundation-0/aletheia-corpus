/- Reading edition
Expresses the squared centered fiber norm through section dimensions and first moments,
showing that it is independent of the admissible evaluation point.
-/

import P.Arithmetic.T.TransvectionFiberLawDependenciesPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.GenericFiberNorm
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem centered_norm_sq_generic_fiber {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') (t : ℤ × ℤ) (ht : F.E.IsAdapted (intPairToRat t)) :
    norm2 (F.eval2 t).center2 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.degree2), FiniteRankModel.size2 (F.E.sectionSubmodule (e + 1)) -
        (2 * F.E.degree2 + 1) * ∑ v, (F.E.z v).mean2 - F.E.degree2 * (F.E.degree2 + 1) * A.M.mass2 -
        (∑ v, (F.E.z v).mean2) ^ 2 := by
  have a := LocalModels.Data2.sum_dim_product_eq_norm_sq F.E.toData2 ht.1
  have b := LocalModels.Data2.supportFiltration_degree_eq_sum F.E.toData2 ht.1
  rw [LocalModels.Data2.supportFiltration_eval_of_adapted F.E.toData2 ht] at a b
  have hm : mass2 (A.M.Sub Unit) = 1 := A.mass
  rw [Filtration2.normOf_truncation_sq hm, Datum3.eval2]
  rw [b]
  linarith

theorem generic_fiber_norm_eq_of_adaptedness (incidentLineFiber : AdaptedOfWithinBounds) : CenteredFiberNormInvariant := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ norm2 (F.eval2 s).center2 := dist_nonneg
  have hDistNonneg : 0 ≤ norm2 (F.eval2 s').center2 := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq hDistNonneg, centered_norm_sq_generic_fiber F s (incidentLineFiber F s hs), centered_norm_sq_generic_fiber F s' (incidentLineFiber F s' hs')]

theorem fiber_norm_equality_of_laws : NormInvarianceOfAdaptedness := fun _ _ _ incidentLineFiber => generic_fiber_norm_eq_of_adaptedness incidentLineFiber

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.GenericFiberNorm
