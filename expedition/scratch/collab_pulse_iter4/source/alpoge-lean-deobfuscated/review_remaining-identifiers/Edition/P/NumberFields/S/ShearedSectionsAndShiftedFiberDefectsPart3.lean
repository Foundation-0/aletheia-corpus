/- Reading edition
Formulates containment of sections in sheared generic fiber steps and bounds relative
defects between shifted fibers by evaluation defects at zero.
-/

import P.NumberFields.Z.ZeroEvaluationDegreeAndDefectBoundsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def SectionsLeShearedFiberSteps : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (s : A.F) (j : ℕ), 2 ≤ k → E.IsAdapted (s, 1) →
    E.sectionSubmodule (j + 1) ≤ (LocalModels.productSub fun i : Fin (j + 1) =>
      (E.eval2 (s, 1)).step ((E.degree2 : ℝ) - j - (i : ℕ) * k)).map (LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1))

def ShiftedFiberRelDefectBound : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (ℓ : Nat.Primes) (s u : A.CoordPolynomial) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
    E.IsAdapted (0, 1) → E.IsAdapted ((s : A.F), 1) →
    (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((E.eval2 (0, 1)).step ((E.degree2 : ℝ) - j)))
      (A.B.placeImage ℓ ((E.eval2 ((s : A.F), 1)).step ((E.degree2 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.bracket2 ℓ).T.o) ≤
      A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSubmodule (j + 1))

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
