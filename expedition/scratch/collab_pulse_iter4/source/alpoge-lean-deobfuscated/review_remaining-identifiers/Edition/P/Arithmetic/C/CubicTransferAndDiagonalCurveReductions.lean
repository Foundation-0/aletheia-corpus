/- Reading edition
Combines conditional p-adic atlas constructions to transfer cubic models and arithmetic
hypotheses to obtain rational or cubic curves specializing to infinitely many diagonal
solutions.
-/

import P.Arithmetic.D.DerivationAtlasStructures

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField Module

section Auxiliary69
variable (k K : Type) [Field k] [Field K] [Algebra k K]
def IsCurveFunctionField : Prop :=
  (∃ t : K, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x
def regularDifferentials2 : Submodule k Ω[K⁄k] :=
  ⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O),
    Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • KaehlerDifferential.D k K u}
def genus2 : ℕ := finrank k (regularDifferentials2 k K)
def points2 : Set (ValuationSubring K) :=
  {O | (∀ c : k, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y - algebraMap k K c) < 1}
variable {k K}
def QuadraticPolynomialModel (f : k[X]) (t y : K) : Prop :=
  Transcendental k t ∧ k⟮t, y⟯ = ⊤ ∧ y ^ 2 = aeval t f ∧ finrank k⟮t⟯ K = 2
def UniformPointBoundByGenus : Prop := ∀ g, 2 ≤ g → ∀ (F : Type) [Field F] [NumberField F], ∃ B : ℕ,
  ∀ (K : Type) [Field K] [Algebra F K], IsCurveFunctionField F K → genus2 F K = g → (points2 F K).encard ≤ B
def QuadraticModelGenusFormula : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
  Squarefree f → 0 < f.natDegree → QuadraticPolynomialModel f t y → genus2 k K = (f.natDegree - 1) / 2
def EventualPoleSpaceDimension : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  ∀ t : K, Transcendental k t → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ V : Submodule k K,
    (∀ f, f ∈ V ↔ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → f ∈ O ∨ (t ∉ O ∧ f / t ^ n ∈ O)) →
      finrank k V + genus2 k K = n * finrank k⟮t⟯ K + 1
def HighDegreeHypersurfaceNonDensity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, MvPolynomial.aeval x (MvPolynomial.pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, MvPolynomial.eval x F = 0 → MvPolynomial.eval x G = 0
end Auxiliary69

def DiagonalCurveSpecialization (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (N : ℕ) (c : Fin 4 → k) (S : Set (Fin 4 → k)), 4 < N → (∀ i, c i ≠ 0) →
    S.Infinite → (∀ s ∈ S, s 0 = 1 ∧ ∑ i, c i * s i ^ N = 0) →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ Q k L ∧ a 0 = 1 ∧
      ∑ i, algebraMap k L (c i) * a i ^ N = 0 ∧
      {s ∈ S | ∃ O ∈ points2 k L, ∀ i, O.valuation (a i - algebraMap k L (s i)) < 1}.Infinite
def HasSimpleOrCubicModel (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := (∃ t : L, k⟮t⟯ = ⊤) ∨
  ∃ (f : k[X]) (t y : L), Squarefree f ∧ f.natDegree = 3 ∧ QuadraticPolynomialModel f t y
def LowGenusModelExistence : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  genus2 k L ≤ 1 → (points2 k L).Nonempty → HasSimpleOrCubicModel k L
def FinitePrincipalDivisorSupport : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  ∀ g : L, g ≠ 0 → {O ∈ points2 k L | O.valuation g ≠ 1}.Finite

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] (D), P p F D

def ScaleCondition : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, IsIntegralAnnulusPresentation z c η Φ → ∃ H : Hypotheses2 D z c, H.IsAdapted3 η
def BasicBoundFromAdmissibleFrame : Prop := Over fun _ _ _ _ _ D => ∀ z c η Φ, IsIntegralAnnulusPresentation z c η Φ → ∀ H : Hypotheses2 D z c, H.IsAdapted3 η → HasCoprimeRationalUnitFactorization z c η
def CenteredPathApproximationExistence : Prop := Over fun p _ F _ _ D => ∀ l z c η Φ, isApproxLog p l → IsIntegralAnnulusPresentation z c η Φ → ∀ H : Hypotheses2 D z c, H.IsAdapted3 η →
  ∀ a ρ, AdmissibleRadius c a ρ → ∃ δ : F → F, IsApproximateDerivation2 p (H.v a ρ) δ ∧ δ (z - algebraMap _ F a) = 0 ∧
    ∀ t, δ (algebraMap _ F t) = algebraMap _ F (t * l t)
def AdaptedTransformationExistence : Prop := Over fun p _ _ _ _ D => ∀ l z c η Φ, isApproxLog p l → IsIntegralAnnulusPresentation z c η Φ → D z ≠ 0 →
  ∃ H : AdmissibleTransformation l D z c, H.toHypotheses2.IsAdapted3 η ∧ HasCoprimeRationalUnitFactorization z c η
def GaussianGermValuationExistence : Prop := Over fun p _ F _ _ D => ∀ l z c (H : AdmissibleTransformation l D z c) (b : Bool), (b = false → c ≠ 0) →
  ∃ w, H.Germ b w ∧ IsApproximateDerivation2 p w (H.δ 0) ∧ (∀ g, ∃ t : PadicAlgCl p, size2 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1
def GaussApproximationComparison : Prop := Over fun p _ F _ _ D => ∀ z η Φ (w : Valuation F Γ) δ δ', IsIntegralAnnulusPresentation z (0 : PadicAlgCl p) η Φ →
  HasCoprimeRationalUnitFactorization z (0 : PadicAlgCl p) η → D z ≠ 0 → (∀ g, secondaryOrder (w g) = 0) → (∀ t : PadicAlgCl p, size2 (w (algebraMap _ F t)) = Real.log ‖t‖) →
  (∀ P : (PadicAlgCl p)[X], w (aeval z P) = P.support.sup fun n => w (algebraMap _ F (P.coeff n))) →
  (∀ g ∈ localIntegralFractions z (0 : PadicAlgCl p) η, w g ≤ 1) → IsApproximateDerivation2 p w δ → IsApproximateDerivation2 p w δ' →
  (∀ t : PadicAlgCl p, δ (algebraMap _ F t) = δ' (algebraMap _ F t)) →
  ∃ φ : F, ∀ g, w (δ' g - δ g - φ * D g) ≤ w p * w g
def DerivationFlowFromSmoothCubic : Prop := Over fun _ _ _ _ _ D => ∀ α x y, NormalizedWeierstrassModel D α x y → α ^ 3 ≠ 27 → RegularDerivationWithConstantKernel D
def Good : Prop := Over fun p _ _ _ _ D => ∀ l α x y, isApproxLog p l → NormalizedWeierstrassModel D α x y → ‖α‖ ≤ 1 → ‖α ^ 3 - 27‖ = 1 →
  Nonempty (SquareStepRayCover l D)
def LargeParameterAtlasExistence : Prop := Over fun p _ _ _ _ D => ∀ l α x y, isApproxLog p l → NormalizedWeierstrassModel D α x y → 1 < ‖α‖ → Nonempty (SquareStepRayCover l D)
def HasComplexWithCore (p : ℕ) {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) : Prop :=
  ∀ (base : Set F) (pairing_radical_bound : (F → F) → Set F), base.Finite → (∀ δ, (pairing_radical_bound δ).Finite) →
    ∃ C : Complex p K F D base pairing_radical_bound, Nonempty (Core C)
def CoreExistenceOfFlowAndAtlas : Prop := Over fun p _ _ _ _ D => ∀ l, RegularDerivationWithConstantKernel D → SquareStepRayCover l D → HasComplexWithCore p D
def AdmissibleParameterForJ : Prop := ∀ (p : ℕ) [Fact p.Prime] (j : PadicAlgCl p), p ≠ 3 →
  ∃ α, AdmissibleWeierstrassParameter α ∧ j * (α ^ 3 - 27) = α ^ 3 * (α ^ 3 - 24) ^ 3
def PadicModelTransfer (Q : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F],
    Derivation (PadicAlgCl p) F F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (e : k →+* PadicAlgCl p)
    (f : k[X]) (t y : L), p ≠ 3 → Squarefree f → f.natDegree = 3 → QuadraticPolynomialModel f t y →
    ∃ (F : Type) (_ : Field F) (_ : Algebra (PadicAlgCl p) F) (D : Derivation (PadicAlgCl p) F F) (j : L →+* F)
      (κ : PadicAlgCl p) (E : Derivation k L L), Q p F D ∧ (∀ c, j (algebraMap k L c) = algebraMap _ F (e c)) ∧
      κ ≠ 0 ∧ (∀ g, D (j g) = algebraMap _ F κ * j (E g)) ∧
      ∀ O ∈ points2 k L, ∃ u, IsGeometricValuation (PadicAlgCl p) u ∧ ∀ g, u (j g) ≤ 1 ↔ g ∈ O
def NormalizedWeierstrassModelTransfer : Prop := PadicModelTransfer fun _ _ _ _ _ D => ∃ α x y, AdmissibleWeierstrassParameter α ∧ NormalizedWeierstrassModel D α x y
def PadicFlowAndCoreTransfer : Prop := PadicModelTransfer fun p _ _ _ _ D => RegularDerivationWithConstantKernel D ∧ HasComplexWithCore p D
def DiagonalLowGenusModelReduction : Prop := DiagonalCurveSpecialization HasSimpleOrCubicModel

def ChartConstructionOfPathApproximation : Prop := ScaleCondition → BasicBoundFromAdmissibleFrame → CenteredPathApproximationExistence → AdaptedTransformationExistence
def UnitDiscriminantAtlasReduction : Prop := AdaptedTransformationExistence → GaussianGermValuationExistence → GaussApproximationComparison → DerivationFlowFromSmoothCubic → Good
def LargeParameterAtlasReduction : Prop := AdaptedTransformationExistence → GaussianGermValuationExistence → GaussApproximationComparison → DerivationFlowFromSmoothCubic → LargeParameterAtlasExistence
def WeierstrassModelTransferImplication : Prop := AdmissibleParameterForJ → NormalizedWeierstrassModelTransfer
def CubicTransferReduction : Prop := padicApproximateLogExists → NormalizedWeierstrassModelTransfer → DerivationFlowFromSmoothCubic → Good → LargeParameterAtlasExistence → CoreExistenceOfFlowAndAtlas → PadicFlowAndCoreTransfer
def LowGenusModelOfDimensionAndGenus : Prop := EventualPoleSpaceDimension → QuadraticModelGenusFormula → LowGenusModelExistence
def DiagonalCurveFromNondensity : Prop := HighDegreeHypersurfaceNonDensity → DiagonalCurveSpecialization fun _ _ _ _ _ => True
def LowGenusDiagonalCurveReduction : Prop := (DiagonalCurveSpecialization fun _ _ _ _ _ => True) → UniformPointBoundByGenus → LowGenusModelExistence → DiagonalLowGenusModelReduction

theorem cubic_transfer_of_atlas_reductions (h0 : padicApproximateLogExists) (h1 : ScaleCondition) (h2 : BasicBoundFromAdmissibleFrame) (h3 : CenteredPathApproximationExistence) (h4 : ChartConstructionOfPathApproximation) (h5 : GaussianGermValuationExistence) (hPowBound44 : GaussApproximationComparison)
    (h7 : DerivationFlowFromSmoothCubic) (hMulLe33 : UnitDiscriminantAtlasReduction) (hAtlasLarge : LargeParameterAtlasReduction) (hValEq61 : CoreExistenceOfFlowAndAtlas) (hAdmissible82 : AdmissibleParameterForJ) (h12 : WeierstrassModelTransferImplication) (h13 : CubicTransferReduction) : PadicFlowAndCoreTransfer :=
  h13 h0 (h12 hAdmissible82) h7 (hMulLe33 (h4 h1 h2 h3) h5 hPowBound44 h7) (hAtlasLarge (h4 h1 h2 h3) h5 hPowBound44 h7) hValEq61

theorem diagonal_curve_reduction_of_bounds (hNoDense : HighDegreeHypersurfaceNonDensity) (hIotaTwo2 : UniformPointBoundByGenus) (hDichotomy12 : EventualPoleSpaceDimension) (hNullstellensatz10 : QuadraticModelGenusFormula) (h1 : LowGenusModelOfDimensionAndGenus) (h2 : DiagonalCurveFromNondensity)
    (h3 : LowGenusDiagonalCurveReduction) : DiagonalLowGenusModelReduction := h3 (h2 hNoDense) hIotaTwo2 (h1 hDichotomy12 hNullstellensatz10)

end ArithmeticCore.PadicCubicGrowth
