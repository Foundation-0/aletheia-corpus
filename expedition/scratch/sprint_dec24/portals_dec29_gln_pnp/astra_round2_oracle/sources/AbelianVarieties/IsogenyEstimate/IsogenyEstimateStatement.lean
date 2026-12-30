import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate

noncomputable section

def isogenyEstimateConstant : ℝ := 10 ^ 1800

def kIE : ℝ := 180

def ExplicitIsogenyEstimate : Prop := CyclicIsogenyEstimateWithConstants isogenyEstimateConstant kIE

def CyclicIsogenyBoundOfAbcPoly : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbcPoly A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ WeierstrassHasComplexMultiplication W → StableCyclic W N →
        (N : ℝ) ≤ 6 * isogenyEstimateConstant ^ 2 * (2 * kIE * (IsogenyBoundConstant A B (Module.finrank ℚ K) : ℝ) ^ (k1 + 2)) ^ (2 * kIE)

theorem cyclicIsogenyBoundOfAbcPoly_of_isogenyEstimate (hA : NonCMBoundOfAbcAndIsogenyEstimate) (hIE : ExplicitIsogenyEstimate) : CyclicIsogenyBoundOfAbcPoly := by
  intro A B hA1 hU K _ _ W _ N hcm hs
  exact hA A B isogenyEstimateConstant kIE hA1 hU (by unfold isogenyEstimateConstant; exact one_le_pow₀ (by norm_num)) (by unfold kIE; norm_num) hIE K W N hcm hs

end

end IsogenyEstimate
