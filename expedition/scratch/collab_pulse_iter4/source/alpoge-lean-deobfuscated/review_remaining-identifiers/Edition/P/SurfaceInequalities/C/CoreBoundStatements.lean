/- Reading edition
Defines norm compatibility of matrices, a volume of determinants, combined approximation
bounds, and statements on small data, determinant evaluation, layout allocation and
obstructions, assembled into the core inequality statement.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4
open scoped Classical

section

variable {F E K : Type} [Field F] [Algebra F Qbar] [Field E] [NumberField E] [Algebra E Qbar] [Field K]
  [Algebra Qbar K] {n N : ℕ} (C : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K) (m : ℕ) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E)

structure AdmissibleLocalBasisMatrices : Prop where
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : Qbar →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    HasUnitTraceIntegralBound C X σ m (∑ j, up (γ v i j) • f j)
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue Qbar ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    LiesOverAbsoluteValue V v' → IsScaledLogDerivativePower X V m (∑ j, up (γ' v i j) • f j)
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

def determinantNorm : ℝ :=
  ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det)

variable (g n₀ n₁ N₀ : ℕ) {s r : ℕ} (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F)

def HasLocalGrowthBound (v : AbsoluteValue Qbar ℝ) (y : ℝ) : Prop := (2 * g - 2) * logSupDividedDifferenceDet v b u r ≤ y ∨
  v (N₀.factorial : Qbar) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ), 0 ≤ θ ∧ ApproximationCondition v X b n₀ n₁ (changeBasisFamily e (c ν)) (up q) ν u 0 θ ∧
    (2 * g - 2) * (θ + logSupDividedDifferenceDet v b u r - logSupDividedDifferenceDet v b u 1) + 3 * ν * localContribution2 v (up q) ≤ y

def IsShortOffDiagonal (h : ℝ) : Prop := q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ h ∧
  ∀ k, ∀ w ∈ auxiliaryWeights n₀ n₁, (c k w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c k w i j)) ≤ h

end

def SmallDataPrerequisites : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (g n₀ n₁ N₀ s : ℕ) (X : Frame Qbar K) (b : Fin s → Qbar)
  (e : ∀ w, Fin (dim g w) → K) (A₀ : ℝ), HasArithmeticBounds C g n₀ n₁ N₀ X b e A₀ → SectionPairData C X b N₀ ∧
    HasBoundedFinitePlaceApproximation F X b (auxiliaryWeights n₀ n₁) e N₀ (finrank ℚ F * (finrank ℚ F * (A₀ * (C.H + 1))))
def SmallDataReduction : Prop := PlaceProperties → SmallDataPrerequisites

def DeterminantEvaluationBound : Prop := ForallBranchFrame fun K _ _ X _ b => ∀ (v : AbsoluteValue Qbar ℝ) (m r : ℕ) (f : Fin r → K)
  (γ : Matrix (Fin r) (Fin r) Qbar) (A : ℝ), 0 < m → 0 ≤ A → (∀ j, f j ∈ X.R m 0) →
  (∀ i (Q : Place5 Qbar K), Q.OrderAtLeast3 0 X.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ v (Q.val X.x - b j)) →
    v (Q.val (∑ j, γ i j • f j)) * ρ ^ m ≤ A) → ∀ Q : Fin r → Place5 Qbar K, (∀ j, (Q j).OrderAtLeast3 0 X.x) →
    v γ.det * weightedEvaluationDet v X b m f Q ≤ r.factorial * A ^ r ∧ (IsNonarchimedean v → v γ.det * weightedEvaluationDet v X b m f Q ≤ A ^ r)
def DeterminantBoundReduction : Prop := FunctionFieldInputs → PointNewtonRelation → DeterminantEvaluationBound

def WeightedEvaluationDetVolumeBound : Prop := ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, ForallCurveData fun _ K _ _ _ _ _ _ C => ForallNumberField fun E _ _ _ =>
  ForallNumberField fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  IsInBaseField E ≤ IsInBaseField E' → SectionPairData C Y b N₀ → (∀ j, f j ∈ X.R m 0) → AdmissibleLocalBasisMatrices C X m f γ γ' → ∃ l : AbsoluteValue Qbar ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → Place5 Qbar K, (∀ j, (Q j).OrderAtLeast3 0 Y.x) →
      Real.exp (l v) * weightedEvaluationDet v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (determinantNorm γ γ' / finrank ℚ E - A) ≤ T.total_layout_size_le l
def EvaluationDetVolumeBoundReduction : Prop := PlaceProperties → FrameFacts → DeterminantEvaluationBound → WeightedEvaluationDetVolumeBound

def PlaceCombinedBound : Prop := ∀ d N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ForallCurveData fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : PrimeUniformizerData F)
  (X : Frame Qbar K) (s r g n₀ n₁ : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℕ), SectionPairData C X b N₀ → AdmissibleCoords F b u η → genus2 Qbar K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)) →
  HasBoundedFinitePlaceApproximation F X b (auxiliaryWeights n₀ n₁) e N₀ B → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, ExistsAdaptedRationalGenerators C X g l ν ∧ 3 * ν ≤ R l) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    IsShortOffDiagonal g n₀ n₁ c q (A * (B + ht b + logAbsDiscriminant2 F + 1)) ∧ ∀ (v : AbsoluteValue Qbar ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) → HasLocalGrowthBound X g n₀ n₁ N₀ b u e c q v
        (t * (R l * logAbsNorm l + (2 * g - 2) * (P.ramificationIndex l - Real.log (l N₀.factorial))))
def PlaceCombinedReduction : Prop := PlaceProperties → PointPrerequisites → DeltaThresholdCharacterization → PlaceCombinedBound

def LayoutSizeAllocation : Prop := ForallNumberField fun F _ _ _ => ForallNumberField fun E _ _ _ => ∀ (P : PrimeUniformizerData F) (T : Ext E) (D : ValuationComparison F T)
  (R : FinitePlace F →₀ ℕ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue Qbar ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * logAbsNorm (D.fin v) + χ * (P.ramificationIndex (D.fin v) - Real.log (D.fin v n)))) ∧
    T.total_layout_size_le y ≤ finrank ℚ E * ((R.sum (fun l k => k * logAbsNorm l) + χ * logAbsDiscriminant2 F) / finrank ℚ F + χ * Real.log n + a)
def LayoutSizeReduction : Prop := PlaceProperties → LayoutSizeAllocation

def Core : Prop := ∀ g d N₀ : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, ForallCurveData fun F K _ _ _ _ _ _ C =>
  ForallNumberField fun E _ _ _ => ∀ (X Y : Frame Qbar K) (n₀ n₁ s r : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℕ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), IsInBaseField F ≤ IsInBaseField E → finrank ℚ F ≤ d →
  genus2 Qbar K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → C.IsDefinedOver F X.x → HasArithmeticBounds C g n₀ n₁ N₀ Y b e A₀ →
  AdmissibleCoords F b u η → Auxiliary5 g n₀ n₁ N₀ m Y b e u ε B →
  (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, ExistsAdaptedRationalGenerators C X g l ν ∧ 3 * ν ≤ R l) → Submodule.span Qbar (.range f) = X.R m 0 →
  AdmissibleLocalBasisMatrices C X m f γ γ' → determinantNorm γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * logAbsNorm l) + (2 * g - 2) * logAbsDiscriminant2 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + logAbsDiscriminant2 F + 1))
def CoreReduction : Prop := PlaceProperties → PointPrerequisites → FrameFacts → SmallDataPrerequisites → WeightedEvaluationDetVolumeBound → PlaceCombinedBound → LayoutSizeAllocation → Core

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
