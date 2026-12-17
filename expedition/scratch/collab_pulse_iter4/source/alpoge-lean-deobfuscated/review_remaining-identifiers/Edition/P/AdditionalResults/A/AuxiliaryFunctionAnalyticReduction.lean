/- Reading edition
Defines the auxiliary function and combines sampling, interpolation, derivative estimates
and vanishing criteria to obtain the analytic stage conclusion.
-/

import Mathlib
import P.AdditionalResults.H.HeightRadicalsAndCyclicIsogenyBounds
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.C.CyclicIsogenyPeriodFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.A

open CyclicIsogenyBounds.PeriodMethod
open scoped Polynomial

noncomputable section

structure Assumptions {l : ℂ} (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.toPoint2 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (coefficientVector4 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ projective_height_properties l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * projective_height_properties l1 Λ.N ≤ ℓ
  hEllLarge : 46000 ≤ ℓ

def rho2 (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def lambdaVar (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def taggedConsistencyRows (ℓ : ℕ) : ℝ := Real.exp (-rho2 ℓ)

def firstErrorBound (ℓ : ℕ) : ℝ := Real.exp (-(3 * rho2 ℓ * Compat ℓ))

def hSqLeCube (ℓ : ℕ) : ℝ := Real.exp (rho2 ℓ * Compat ℓ / 2)

def PeriodicStripSamplingBound : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def CircleInterpolationBound : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def ReducedLatticeBound : Prop :=
  ∀ L : PeriodPair, IsReduced3 L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def LatticeCubeSumBound : Prop :=
  ∀ L : PeriodPair, IsReduced3 L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def NearestLatticePointBounds : Prop :=
  ∀ L : PeriodPair, IsReduced3 L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def FirstPeriodComparisonBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def InverseFirstPeriodBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def PeriodRatioBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def PeriodMatrixEntryBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : PeriodData l)

def periodRatios : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def stripRegion (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(lambdaVar ℓ + 2) / |(periodRatios Λ i).im|⌋₊

def sineProduct (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(stripRegion Λ ℓ i : ℤ)) (stripRegion Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * periodRatios Λ i))

open Classical in
def xLeft (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.periodVector i * ζ ∈ (Λ.matrixBlock i).lattice then deriv (sineProduct Λ ℓ i) ζ ^ 2 / Λ.periodVector i ^ 2
  else sineProduct Λ ℓ i ζ ^ 2 * Λ.shiftedWeierstrassX3 i (Λ.periodVector i * ζ)

def etaOfScale (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (etaOfScale Λ ℓ : ℂ) * Λ.periodVector3 k

def seq2 (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.periodVector i

def auxiliaryFunction (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, sineProduct Λ ℓ i (seq2 Λ ℓ i t s) ^ (2 * (leftKer ℓ - m i)) * xLeft Λ ℓ i (seq2 Λ ℓ i t s) ^ (m i)

def indicatorWeight (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.halfPeriodWeierstrassValues ((⇑(Λ.coordWeight (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3)))^[k]
    (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def PeriodRatioAndSineFactorBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(periodRatios Λ i).im| ∧ (2 * stripRegion Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * lambdaVar ℓ

def SineAndRegularizedXPeriodicity : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    sineProduct Λ ℓ i (ζ + 1) ^ 2 = sineProduct Λ ℓ i ζ ^ 2 ∧ xLeft Λ ℓ i (ζ + 1) = xLeft Λ ℓ i ζ

def RegularizedXAndSineStripBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (xLeft Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ lambdaVar ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ lambdaVar ℓ + 1 →
        ‖sineProduct Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * lambdaVar ℓ ^ 2) ∧
          ‖xLeft Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * lambdaVar ℓ ^ 2)

def SineProductLowerBoundNearHalf : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * lambdaVar ℓ)) ≤ ‖sineProduct Λ ℓ i ζ‖

def AuxiliaryFunctionFactorization : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < leftKer ℓ) →
    (∀ i, Λ.periodVector i * seq2 Λ ℓ i t s ∉ (Λ.matrixBlock i).lattice) →
      auxiliaryFunction Λ ℓ F t s = (∏ i, sineProduct Λ ℓ i (seq2 Λ ℓ i t s) ^ (2 * leftKer ℓ)) *
        MvPolynomial.aeval (Λ.energy fun i => Λ.periodVector i * seq2 Λ ℓ i t s)
          (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F))

def AuxiliaryFunctionAnalyticBounds : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < leftKer ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ Compat ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => auxiliaryFunction Λ ℓ F t s) {t : ℂ | |t.im| ≤ lambdaVar ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ lambdaVar ℓ →
          DifferentiableOn ℂ (fun s => auxiliaryFunction Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, auxiliaryFunction Λ ℓ F (t + 1) s = auxiliaryFunction Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ lambdaVar ℓ → ‖s‖ ≤ 1 → ‖auxiliaryFunction Λ ℓ F t s‖ ≤ hSqLeCube ℓ

def OddSampleCountExists : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * rho2 ℓ * Compat ℓ / lambdaVar ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * rho2 ℓ * Compat ℓ / lambdaVar ℓ

def SamplingBoxCountInequality : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * rho2 ℓ * Compat ℓ / lambdaVar ℓ →
    (4 * hSqLeCube ℓ / firstErrorBound ℓ) ^ (4 * Compat ℓ * n1) < (2 : ℝ) ^ (Compat ℓ * leftKer ℓ ^ 4)

def SineBoundStatement : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * rho2 ℓ * Compat ℓ / lambdaVar ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * rho2 ℓ * Compat ℓ / lambdaVar ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < leftKer ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ Compat ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * Compat ℓ →
            ‖auxiliaryFunction Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((taggedConsistencyRows ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * Compat ℓ : ℕ) : ℂ)))‖ ≤ firstErrorBound ℓ

def GridToBidiscBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * rho2 ℓ * Compat ℓ / lambdaVar ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * rho2 ℓ * Compat ℓ / lambdaVar ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < leftKer ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ Compat ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * Compat ℓ →
            ‖auxiliaryFunction Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((taggedConsistencyRows ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * Compat ℓ : ℕ) : ℂ)))‖ ≤ firstErrorBound ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ taggedConsistencyRows ℓ → ‖s‖ ≤ taggedConsistencyRows ℓ →
              ‖auxiliaryFunction Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ))

def BidiscToDirectionalDerivativeBound : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < leftKer ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ taggedConsistencyRows ℓ → ‖s‖ ≤ taggedConsistencyRows ℓ →
        ‖auxiliaryFunction Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * rho2 ℓ * Compat ℓ))) →
        ∀ a : ℕ, a ≤ Compat ℓ → ∀ k : ℕ, k < Compat ℓ → ‖indicatorWeight Λ F a k‖ ≤ Real.exp (-(rho2 ℓ * Compat ℓ / 4))

def SmallDirectionalDerivativeVanishes : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), Assumptions Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < leftKer ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ Compat ℓ) →
        ∀ a : ℕ, a ≤ Compat ℓ → ∀ k : ℕ, k < Compat ℓ →
          ‖indicatorWeight Λ F a k‖ ≤ Real.exp (-(rho2 ℓ * Compat ℓ / 4)) → indicatorWeight Λ F a k = 0

def DirectionalToMixedVanishing : Prop :=
  ∀ (l : ℂ) (Λ : PeriodData l) (T : ℕ) (P : ArithmeticCompatibleForms),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.halfPeriodWeierstrassValues ((⇑(Λ.coordWeight (Λ.hWidthBound + (a : ℂ) • Λ.periodVector3)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.halfPeriodWeierstrassValues (Λ.iteratedDerivation4 κ P) = 0

theorem analytic_bound_of_auxiliary_estimates (hOddSample : OddSampleCountExists) (h4 : SineBoundStatement) (hGridBidisc : GridToBidiscBound) (hBidiscDir : BidiscToDirectionalDerivativeBound) (hSmallVanish : SmallDirectionalDerivativeVanishes) (hMixedVanish : DirectionalToMixedVanishing) : analyticDimensionBound := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd hEllLarge
  have H : Assumptions Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, hEllLarge⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := hOddSample ℓ hEllLarge
  obtain ⟨F, hF0, hFFirst, hFSecond, hFThird⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, hFFirst, ?_⟩
  have hCombined := hGridBidisc l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F hFFirst hFSecond hFThird
  have hγ := hBidiscDir l Λ ℓ K1 ι l1 r H F hFFirst hCombined
  exact hMixedVanish l Λ (Compat ℓ) _ fun a ha k hk => hSmallVanish l Λ ℓ K1 ι l1 r H F hFFirst hFSecond a ha k hk (hγ a ha k hk)

end

end CyclicIsogenyBounds.PeriodMethod.A
