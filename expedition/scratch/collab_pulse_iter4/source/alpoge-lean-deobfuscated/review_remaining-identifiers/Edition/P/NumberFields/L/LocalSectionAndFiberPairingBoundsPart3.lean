/- Reading edition
Formulates lower bounds for section evaluation heights and generic fiber pairings using
truncated pairings, valuations, and corrections from evaluation defects at zero.
-/

import P.NumberFields.Z.ZeroEvaluationDegreeAndDefectBoundsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def SectionEvalLocalHeightLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.IsAdapted (0, 1) → u ≠ 0 →
    E.IsAdapted ((u : A.F), 1) → A.isFiniteBasic z → LocalModels.IsIntegerStep z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.generatedFamily e).truncatedLocalPairing 1 z R - z.mean2 * E.rho2 e) -
        2 * R * (A.B.localMapDefect ℓ (EvaluationDefects.ev 0 e) (E.sectionSubmodule e)).toReal ≤
      A.B.localHeight ℓ ((E.sectionSubmodule e).map (intMatrixCast A.F (EvaluationDefects.ev u e))) ((A.bracket2 ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z))

def FiberLocalPairingLowerBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ}, E.IsAdapted (0, 1) → u ≠ 0 →
    E.IsAdapted ((u : A.F), 1) → A.isFiniteBasic z → LocalModels.IsIntegerStep z R →
    padicValInt ℓ u * ((E.h A.mass2).truncatedLocalPairing 1 z R - z.mean2 * ∑ v, (E.z v).mean2) - 2 * R * totalZeroEvalDefect A E ℓ ≤
      (A.bracket2 ℓ).b (E.eval2 ((u : A.F), 1)) ((A.bracket2 ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z))

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
