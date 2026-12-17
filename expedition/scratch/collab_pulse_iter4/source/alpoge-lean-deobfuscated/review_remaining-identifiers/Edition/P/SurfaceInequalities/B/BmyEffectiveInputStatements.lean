/- Reading edition
Defines the effective statements used toward a Bogomolov–Miyaoka–Yau type height
inequality, covering tangent frames, small integral bases, local approximation, evaluation
determinants, volume bounds, and the implications linking them.
-/

import P.Vojta.B.BoundedRealsWithInverseSize
import P.SurfaceInequalities.E.EffectiveCurveDegreeAndLocalBounds
import P.SurfaceInequalities.B.BoundedPolynomialDerivationCriteria
import P.SurfaceInequalities.G.GeometricInputsForDegreeEstimates
import P.SurfaceInequalities.W.WronskianHeightEstimateInterfaces
import P.SurfaceInequalities.P.ParameterSetWeightsAndVolume
import P.SurfaceInequalities.C.CoreVolumeBoundAssembly
import P.SurfaceInequalities.L.LocalMultiplicityDiscretization

noncomputable section

set_option linter.unusedVariables false

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Vojta

section
open Module NumberField MvPolynomial

def TangentVectorsWithPadicIntegrality : Prop := ∃ c : ℕ × ℕ × ℕ × RealWithInverse → ℕ, ShiftChainCondition c ∧
  ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, polynomialSize3 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, polynomialSize3 p ≤ c (Fintype.card ι, d, a, ofReal2 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end

section
open Module NumberField SmoothCurveData

def PlaneModelHeightBound : Prop := ∃ (c : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → ℝ), ShiftChainCondition c ∧ ShiftChainCondition c' ∧ ∀ g d : ℕ, 2 ≤ g → ∃ (n : ℕ) (A : ℝ),
  n = c (g, d) ∧ A = c' (g, d) ∧ ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F) S, finrank ℚ F ≤ d →
    C.genus2 = g → C.IsGoodOutside2 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
      IsBoundedPlanePresentation n z G ∧ coefficientHeightSum3 G ≤ bound S A A A

end

namespace TangentFrame
section
open Module NumberField Coordinates4 MvPolynomial
open scoped Classical

def SmallIntegralBasis : Prop := ∃ c : ℕ → ℝ, ShiftChainCondition c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (logAbsDiscriminant2 F + 1))

def IntegralLocalApproximation : Prop := ∃ c : ℕ → ℝ, ShiftChainCondition c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (logAbsDiscriminant2 F + 1))

def SmallHeightLocalApproximation : Prop := ∃ c : ℕ → ℝ, ShiftChainCondition c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ 0 ≤ C ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + logAbsNorm l) + logAbsDiscriminant2 F + 1)

def GaloisStableDescentField : Prop := ∃ c : ℕ × ℕ → ℕ, ShiftChainCondition c ∧
  ∀ d s : ℕ, ∃ D : ℕ, D = c (d, s) ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar, PointBounds2 F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E Qbar), finrank ℚ E ≤ D ∧ IsInBaseField F ≤ IsInBaseField E ∧
    (∀ i, IsInBaseField E (b i)) ∧ ∀ γ : Qbar ≃ₐ[F] Qbar, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)

def NonsingularWitnessPolynomials : Prop := ∃ c : ℕ → ℕ, ShiftChainCondition c ∧
  ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  (∀ q' ∈ Y, polynomialSize3 q' ≤ c (polynomialSize3 q)) ∧
  ∀ b : Fin n → Qbar, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalPartialDeriv2 b q' ≠ 0

def BadPlacesBoundedByHeight : Prop := ∃ c : ℕ × ℕ → ℝ, ShiftChainCondition c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar,
  PointBounds2 F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, logAbsNorm l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, IsCompatible6 v l → UnitSeparated v b

def TangentVectorHeightBound : Prop := ∃ c : ℕ × ℕ → ℝ, ShiftChainCondition c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → Qbar) (r : ℕ) (u : Fin r → Fin s → Qbar) (η : ℝ), 0 ≤ η → PointBounds2 F b → AdmissibleCoords F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + logAbsDiscriminant2 F + 1)

def FieldTangentFrameExistence : Prop := ∃ c : ℕ × ℕ × ℕ × RealWithInverse → ℕ, ShiftChainCondition c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, polynomialSize3 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, polynomialSize3 p ≤ c (d, s, a, ofReal2 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), IsAdmissible9 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, HasBoundedRatiosAndSlopes v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → AuxiliaryParameters2 w b u p

def GaloisTangentFrameExistence : Prop := ∃ c : ℕ × ℕ × ℕ × RealWithInverse → ℕ, ShiftChainCondition c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, polynomialSize3 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, polynomialSize3 p ≤ c (d, s, a, ofReal2 ε)) ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → Qbar, PointBounds2 F b → ∃ (r : ℕ) (u : Fin r → Fin s → Qbar), IsAdmissible9 b u A Z ∧
      AdmissibleCoords F b u (ε * (ht b + 1))

def FiniteSystemTangentFrames : Prop := ∃ c : ℕ × ℕ × RealWithInverse → ℕ, ShiftChainCondition c ∧
  ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  (∀ p ∈ P, ∀ j, polynomialSize3 (p.2 j) ≤ c (d, s, ofReal2 ε)) ∧
  ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar, PointBounds2 F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → Qbar), IsRegularLocalData p.2 b u ∧ AdmissibleCoords F b u (ε * (ht b + 1))

end

section
open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

def PolynomialAreaMeanValue : Prop := ∃ c' : ℕ × ℝ → RealWithInverse, ShiftChainCondition c' ∧
  ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), A = (c' (N, α)).val ∧ ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)

def ArchimedeanUnitTraceBound : Prop := ∃ c : ℕ × ℕ → ℝ, ShiftChainCondition c ∧
  ∀ N m : ℕ, 0 < m → ∃ A : ℝ, A = c (N, m) ∧ 0 ≤ A ∧ ForallCurveData fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame Qbar K)
  (s : ℕ) (b : Fin s → Qbar) (σ : Qbar →+* ℂ), SectionPairData C Y b N → ∀ φ ∈ X.R m 0, HasUnitTraceIntegralBound C X σ m φ →
    ∀ Q : Place5 Qbar K, Q.OrderAtLeast3 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A

def EvaluationDetVolumeBound : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, ShiftChainCondition c ∧
  ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, A = c (N₀, m, N) ∧ ForallCurveData fun _ K _ _ _ _ _ _ C => ForallNumberField fun E _ _ _ =>
  ForallNumberField fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  IsInBaseField E ≤ IsInBaseField E' → SectionPairData C Y b N₀ → (∀ j, f j ∈ X.R m 0) → AdmissibleLocalBasisMatrices C X m f γ γ' → ∃ l : AbsoluteValue Qbar ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → Place5 Qbar K, (∀ j, (Q j).OrderAtLeast3 0 Y.x) →
      Real.exp (l v) * weightedEvaluationDet v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (determinantNorm γ γ' / finrank ℚ E - A) ≤ T.total_layout_size_le l

def LocalGrowthParameterChoice : Prop := ∃ c' : ℕ × ℕ → ℝ, ShiftChainCondition c' ∧
  ∀ d J : ℕ, ∃ A : ℝ, A = c' (d, J) ∧ 0 ≤ A ∧ ForallCurveData fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : PrimeUniformizerData F) (X : Frame Qbar K) (s r N g n₀ n₁ : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → SpreadIndex g J), SectionPairData C X b N →
  AdmissibleCoords F b u η → genus2 Qbar K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)) →
  HasBoundedFinitePlaceApproximation F X b (auxiliaryWeights n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ HasAdmissibleGenerators C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    IsShortOffDiagonal g n₀ n₁ c q (A * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, IsCompatible6 v l → ∀ k,
      ApproximationCondition v X b n₀ n₁ (changeBasisFamily e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        ValuationSeparation2 v X n₀ n₁ (changeBasisFamily e (c k)) (up q) (κ l).ν (κ l).m 0

def BranchWeightAlternative : Prop := ∃ c' : ℕ × ℕ × ℕ → ℝ, ShiftChainCondition c' ∧
  ∀ d N₀ J : ℕ, ∃ A : ℝ, A = c' (d, N₀, J) ∧ 0 ≤ A ∧ ForallCurveData fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : PrimeUniformizerData F) (X : Frame Qbar K) (s r g n₀ n₁ : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), SectionPairData C X b N₀ → AdmissibleCoords F b u η → genus2 Qbar K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)) →
  HasBoundedFinitePlaceApproximation F X b (auxiliaryWeights n₀ n₁) e N₀ B → (∀ l, SpreadPenaltyBound C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    IsShortOffDiagonal g n₀ n₁ c q (A * (B + ht b + logAbsDiscriminant2 F + 1)) ∧ ∀ (v : AbsoluteValue Qbar ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * logSupDividedDifferenceDet v b u r ≤ t * (R l * logAbsNorm l + (2 * g - 2) * (P.ramificationIndex l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : Qbar) = 1 ∧ ∃ k, HasRescaledSpreadBound v X b n₀ n₁ (changeBasisFamily e (c k)) (up q) J u
          (t * (R l * logAbsNorm l + (2 * g - 2) * (P.ramificationIndex l - Real.log (l N₀.factorial))))

def LatticeVolumeUpperBound : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ), ShiftChainCondition c ∧ ShiftChainCondition c' ∧
  ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, A = c (g, d, N₀, J) ∧ 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, A' = c' (g, d, N₀, J, m) ∧
   ForallCurveData fun F K _ _ _ _ _ _ C =>
  ForallNumberField fun E _ _ _ => ∀ (Y : Frame Qbar K) (n₀ n₁ s r : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), IsInBaseField F ≤ IsInBaseField E → finrank ℚ F ≤ d →
  genus2 Qbar K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → HasArithmeticBounds C g n₀ n₁ N₀ Y b e A₀ →
  AdmissibleCoords F b u η → UniformSectionHeightBound g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, SpreadPenaltyBound C Y g l J (R l)) →
  Submodule.span Qbar (.range f) = Y.R m 0 → AdmissibleLocalBasisMatrices C Y m f γ γ' → determinantNorm γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * logAbsNorm l) + (2 * g - 2) * logAbsDiscriminant2 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + logAbsDiscriminant2 F + 1))

end
end TangentFrame

section
open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame IsDedekindDomain
open scoped Classical

def UniformWideScaleBound : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × RealWithInverse → ℝ), ShiftChainCondition c ∧ ShiftChainCondition c₀ ∧ ShiftChainCondition c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n), genus2 Qbar K = g →
    ∃ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      HasArithmeticBounds C g n₀ n₁ N₀ X b e A₀ ∧ HodgeIndexProperty X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' a : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (u : Fin r → Fin s → Qbar), (∀ j, polynomialSize3 (p j) ≤ a) →
        IsRegularLocalData p b u → ∀ ε > 0,
        UniformSectionHeightBound g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + c' (g, n, J, m, a, ofReal2 ε))

def PluricanonicalVolumeBound : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × RealWithInverse → ℝ), ShiftChainCondition c ∧ ShiftChainCondition c₀ ∧ ShiftChainCondition c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε →
  ∃ A : ℝ, A = c' (g, n, J, d, m, ofReal2 ε) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]
    (C : GaloisEquivariantPlaneModel F K n), finrank ℚ F ≤ d → genus2 Qbar K = g → ∃ (Y : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V : ℝ),
      SectionPairData C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ HodgeIndexProperty Y b g ((N₀ + 1) ^ 2) V ∧ ForallNumberField fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          IsInBaseField F ≤ IsInBaseField E → (∀ l, SpreadPenaltyBound C Y g l J (R l)) →
          LinearIndependent Qbar f → Submodule.span Qbar (.range f) = Y.R m 0 → AdmissibleLocalBasisMatrices C Y m f γ γ' →
            determinantNorm γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * logAbsNorm l) + (2 * g - 2 + ε) * logAbsDiscriminant2 F) / finrank ℚ F + ε * C.H) + A)

def DegreeDifferenceBound : Prop := ∃ c : ℕ × ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧
  ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, A = c (g, d, m, ofReal2 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurveData F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, HasModelWithSingularMass C (l.valuation F).valuationSubring s ∧ rescalingBound g s ≤ r l) →
    degree3 C m - degree3 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

def UniformConductorStatement (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurveData F → ℝ → ℝ → Prop) : Prop :=
  ∃ c : ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧ ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, A = c (g, d, ofReal2 ε) ∧
    ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurveData F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus2 = g → C.IsGoodOutside2 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def BmyHeightInequality : Prop := UniformConductorStatement fun g _ _ _ C _ e =>
  SingularMassSumBound C ((2 * g + 1) / (g - 1) * (degree3 C 2 - degree3 C 1) + e) ∧
    4 * (g - 1) * degree3 C 1 ≤ g * (degree3 C 2 - degree3 C 1) + e

def ExplicitWideScaleConstants : Prop := ∃ c : ℕ → ℕ, ShiftChainCondition c ∧ ∀ g, CyclicGraphData.IsAdmissible9.LocalSpreadGain g 7 17 (c g)

end

namespace HodgeIndexProperty
open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

def LocalCoordinateBounds2 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, ShiftChainCondition c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ ForAllEvaluationData N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue Qbar ℝ), ∀ φ ∈ X.R w 0,
  CoordinateFamily v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → PairwisePolynomialBound v b (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → PairwisePolynomialBound v b (translateWitt X ((φ * exists_conjugating X b ^ w) ^ i)) (w * i) 1 A)

def ArchimedeanDecayEstimate : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, ShiftChainCondition c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ ForAllEvaluationData N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  CoordinateFamily (fun a => ‖χ (algebraMap Qbar K a)‖) X b N w φ → DisjointSupport (fun a => ‖χ (algebraMap Qbar K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap Qbar K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def ComplexAnnulusIntegralBound : Prop := ∃ c' : RealWithInverse → ℝ, ShiftChainCondition c' ∧
  ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c' (ofReal2 δ) ∧ ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def ScaledEmbeddingMassBound : Prop := ∃ c : ℕ × ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧
  ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c (N₀, N, w, ofReal2 δ) ∧ ForAllEvaluationData N₀ N w fun K _ _ X _ b => ∀ (σ : Qbar →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, CoordinateFamily (fun a => ‖σ a‖) X b N w φ → DisjointSupport (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → embeddingMass σ w ((q : Qbar) • φ) X.x ≤ 1

def ArchimedeanSeparationRadii : Prop := ∃ c : ℕ → ℝ, ShiftChainCondition c ∧
  ∀ N₀ : ℕ, ∃ A : ℝ, A = c N₀ ∧ ForallNumberField fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ DisjointSupport v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def EvaluationDetSupBound : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧
  ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ, A = c (N₀, N, w, r, ofReal2 ε) ∧
  ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (f : Fin r → K),
  SectionPairData C X b N₀ → LinearIndependent Qbar f → Submodule.span Qbar (.range f) = X.R w 0 → ∃ Z : Finset Qbar,
    ForallNumberField fun E _ _ _ => IsInBaseField F ≤ IsInBaseField E → (∀ a ∈ Z, IsInBaseField E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), NormalizedBasisData {y | C.IsDefinedOver E y} X w f γ γ' ∧
        T.total_layout_size_le (fun v => -Real.log (evaluationDetSup v X b N w f)) ≤ determinantNorm γ γ' + finrank ℚ E * (ε * ht b + A)

def FirstPluriformHeightBound : Prop := ∃ c : ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧
  ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c (N₀, g, ofReal2 ε) ∧ ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n)
  (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V : ℝ), (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → SectionPairData P X b N₀ →
    BogomolovMiyaokaYauTheory.HodgeIndexProperty X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ uniformCurveBounds C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end HodgeIndexProperty

namespace ActiveKeysBounded
open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame

def SegmentOutputBound2 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × RealWithInverse → ℝ), ShiftChainCondition c ∧ ShiftChainCondition c₀ ∧ ShiftChainCondition c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c' (g, n, ofReal2 ε) ∧
   ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (C : GaloisEquivariantPlaneModel F K n), genus2 Qbar K = g →
  ∃ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar) (V₁ V₂ : ℝ) (Z : Finset Qbar), SectionPairData C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ ExtendedGridPoint X b (33 * N₀ ^ 2) 1 V₁ ∧ ExtendedGridPoint X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ ForallNumberField fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, IsInBaseField E a) → (∀ v ∈ S, HasUniformBoxBound g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def NonarchimedeanSpreadShift : Prop := ∃ c : ℕ × ℕ → ℕ, ShiftChainCondition c ∧
  ∀ g N₀ : ℕ, ∃ M : ℕ, M = c (g, N₀) ∧ M ≠ 0 ∧ ForallCurveData fun _ K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s : ℕ)
  (b : Fin s → Qbar) (v : AbsoluteValue Qbar ℝ) (y : ℝ), SectionPairData C X b N₀ → IsNonarchimedean v → HasIntegralWronskianBasis g v X y →
    HasUniformBoxBound g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def GridPointHeightComparison : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × RealWithInverse → ℝ, ShiftChainCondition c ∧
  ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ, A = c (N₀, N, w, g, ofReal2 ε) ∧
  HodgeIndexProperty.ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar)
    (V : ℝ), genus2 Qbar K = g → (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → SectionPairData P X b N₀ → ExtendedGridPoint X b N w V →
      finrank ℚ F * (V + A) ∈ uniformCurveBounds C w ∧ ∀ h ∈ uniformCurveBounds C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end ActiveKeysBounded

namespace CyclicGraphData
open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

def CurveInterpolation : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ × ℕ × ℕ → ℝ), ShiftChainCondition c ∧ ShiftChainCondition c₀ ∧
  ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), N = c (g, n, n₀, n₁) ∧ A = c₀ (g, n, n₀, n₁) ∧ 0 ≤ A ∧
  ForallCurveData n fun F K _ _ _ _ _ C => genus2 Qbar K = g → ∃ (L : ℕ) (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar)
    (e : ∀ w, Fin (dim g w) → K), IsNormalizedFrameData g n₀ n₁ N L C.z X b e ∧ HasArithmeticBounds C g n₀ n₁ N X b e A

namespace IsAdmissible9

def WideScaleLowerBound : Prop := ∃ c : ℕ × ℝ × RealWithInverse → ℝ, ShiftChainCondition c ∧
  ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  LocalSpreadGain g n₀ n₁ A → 2 ≤ m → 0 < ε → ∀ a : ℕ, (∀ j, polynomialSize3 (p j) ≤ a) →
  ∃ A₂ : ℝ, A₂ = c (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, ofReal2 ε) ∧ ForallCurveData n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame Qbar K)
    (b : Fin s → Qbar) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → Qbar) (f₁ : Fin g → K) Z V,
      IsNormalizedFrameData g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → IsBaseVolumeWitness X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → IsRegularLocalData p b u →
        UniformSectionHeightBound g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end IsAdmissible9
end CyclicGraphData

end ArithmeticCore.BogomolovMiyaokaYauTheory

namespace ArithmeticCore.Vojta
open BogomolovMiyaokaYauTheory TangentFrame ValuedFunctionFields

def BoundedApproximation : Prop := PlaceProperties → SmallHeightLocalApproximation
def GaloisDescentReduction : Prop := PlaceProperties → GaloisStableDescentField
def SmoothWitnessReduction : Prop := NonsingularWitnessPolynomials
def BadPlacesReduction : Prop := PlaceProperties → GaloisStableDescentField → BadPlacesBoundedByHeight
def TangentHeightReduction : Prop := PlaceProperties → PointPrerequisites → BadPlacesBoundedByHeight → TangentVectorHeightBound
def ComputableTangentReduction : Prop := ∀ G : ℕ → ℕ, Computable G → Inputs.GrowthRelationBound G → TangentVectorsWithPadicIntegrality
def FieldFrameReduction : Prop := TangentVectorsWithPadicIntegrality → FieldTangentFrameExistence
def GaloisFrameReduction : Prop := PlaceProperties → GaloisStableDescentField → FieldTangentFrameExistence → GaloisTangentFrameExistence
def ControlledApproximation2 : Prop := GaloisTangentFrameExistence → NonsingularWitnessPolynomials → TangentFrame.CoordinateConditions → FiniteSystemTangentFrames
def PolynomialBallIntegral : Prop := Val.BoxEstimates → TangentFrame.MainInputs2 → PointNewtonRelation → ArchimedeanUnitTraceBound
def EvaluationVolumeReduction : Prop := PlaceProperties → FrameFacts → DeterminantEvaluationBound → ArchimedeanUnitTraceBound → EvaluationDetVolumeBound
def GrowthParameterReduction : Prop := PlaceProperties → Val.BoxEstimates → TangentFrame.MainInputs2 → GrowthParametersAtPlace → GoodGeneratorGrowthClaim → ApproximateBasisRefinementClaim → SmallHeightLocalApproximation → LocalGrowthParameterChoice
def BranchAlternativeReduction : Prop := PlaceProperties → PointPrerequisites → BadPlacesBoundedByHeight → LocalGrowthParameterChoice → BranchWeightAlternative
def LatticeVolumeReduction : Prop := PlaceProperties → PointPrerequisites → TangentFrame.MainInputs2 → SmallDataPrerequisites → WeightFunctionBudget → TangentVectorHeightBound → EvaluationDetVolumeBound →
  BranchWeightAlternative → LatticeVolumeUpperBound
def PluricanonicalVolumeReduction : Prop := PlaceProperties → TangentFrame.MainInputs2 → FiniteSystemTangentFrames → LatticeVolumeUpperBound → UniformWideScaleBound → PluricanonicalVolumeBound
def EmbeddingMassReduction : Prop := HodgeIndexProperty.ArithmeticPrerequisites → HodgeIndexProperty.ScaledEmbeddingMassBound
def EvaluationSupReduction : Prop := HodgeIndexProperty.ArithmeticPrerequisites → HodgeIndexProperty.ScaledEmbeddingMassBound → HodgeIndexProperty.EvaluationDetSupBound
def FirstHeightReduction : Prop := HodgeIndexProperty.ArithmeticPrerequisites → HodgeIndexProperty.EvaluationDetSupBound → HodgeIndexProperty.FirstPluriformHeightBound
def DegreeDifferenceReduction : Prop := HodgeIndexProperty.ArithmeticPrerequisites → HodgeIndexProperty.LocalMultiplicityData → DegreeBoundsNonemptyAndBoundedBelow → HodgeIndexProperty.FirstPluriformHeightBound → PlaneModelHeightBound →
  PluricanonicalVolumeBound → DegreeDifferenceBound
def SpreadShiftReduction : Prop := HodgeIndexProperty.ArithmeticPrerequisites → ActiveKeysBounded.NonarchimedeanSpreadShift
def GridHeightReduction : Prop := HodgeIndexProperty.ArithmeticPrerequisites → HasBoundedFibers.BoxEstimates → ArchimedeanUnitTraceBound → HodgeIndexProperty.EvaluationDetSupBound → ActiveKeysBounded.GridPointHeightComparison
def BmyInequalityReduction : Prop := HodgeIndexProperty.ArithmeticPrerequisites → DegreeBoundsNonemptyAndBoundedBelow → ActiveKeysBounded.LocalReductionWronskianBound → PlaneModelHeightBound → ActiveKeysBounded.SegmentOutputBound2 → ActiveKeysBounded.NonarchimedeanSpreadShift → ActiveKeysBounded.GridPointHeightComparison →
  BmyHeightInequality
def ExplicitConstantsReduction : Prop := Loc.AuxiliaryInputs → ExplicitWideScaleConstants
def WideScaleReduction : Prop := ExplicitWideScaleConstants → CyclicGraphData.FiniteIntermediateField → CyclicGraphData.CurveInterpolation → CyclicGraphData.IsAdmissible9.WideScaleLowerBound → UniformWideScaleBound
def CombinedBoundsReduction : Prop := ReductionIndexSupportAndVanishing → AmpleMassImpliesIndependentMass → DegreeDifferenceBound → BmyHeightInequality → CombinedExplicitBoundsForm ∧ EffectiveDegreeDifferenceBounds ∧ EffectiveLocalLogNormBound

end ArithmeticCore.Vojta
