/- Reading edition
Formulates degree identities and bounds for sections, evaluation at zero, and shifts,
together with individual and accumulated local defect estimates.
-/

import P.NumberFields.T.TotalZeroEvaluationDefectPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def DegreeIndexWeightSum : Prop :=
  ∀ (A : LocalExpansionData) (y : A.M.F) (R : ℕ), A.isFiniteBasic y → LocalModels.IsIntegerStep y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.indexWeight (y.step i)

def SectionDegreeLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (e : ℕ), e ≤ 2 * E.degree2 + 1 → 1 ≤ E.degree2 →
    ∑ v, -A.D (E.z v) - 300 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ A.dg.deg (E.sectionSubmodule e)

def ZeroEvalDegreeInequality : Prop :=
  ∀ (A : LocalExpansionData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toEquivariantModel.Generated S →
    A.dg.deg S + A.B.tau2 (EvaluationDefects.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap2 (intMatrixCast A.F (EvaluationDefects.ev 0 e))) +
        A.dg.deg (S.map (intMatrixCast A.F (EvaluationDefects.ev 0 e))) + 2 * sizeLogCost (e + 1)

def ZeroShiftDegreeUpperBound : Prop :=
  ∀ (A : LocalExpansionData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toEquivariantModel.Generated S →
    A.dg.deg (S.map (intMatrixCast A.F (EvaluationDefects.zeroShift e))) ≤ A.dg.deg S + 2 * sizeLogCost (2 * e + 1)

def ZeroEvalStepDefectBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k), E.IsAdapted (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (e + 1)) (E.sectionSubmodule (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.sectionSubmodule e) - A.dg.deg (E.sectionSubmodule (e + 1)) + A.indexWeight ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - e)) +
        4 * sizeLogCost (2 * e + 2)

def TotalZeroEvalDefectBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k), E.IsAdapted (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, totalZeroEvalDefect A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.eval2 (0, 1)) + 400 * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2)

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
