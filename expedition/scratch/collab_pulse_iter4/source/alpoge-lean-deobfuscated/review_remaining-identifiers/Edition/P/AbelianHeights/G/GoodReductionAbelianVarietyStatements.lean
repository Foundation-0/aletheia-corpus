/- Reading edition
Defines good reduction via proper integral models and formulates statements on elliptic
curves, products, base change, and Weierstrass smoothness that together yield existence of
good reduction abelian varieties.
-/

import P.AbelianHeights.P.ProperModelsInAllDimensions
import P.Periods.I.IntegralModelFromAffineCharts
import P.AdditionalResults.A.AbelianVarietyFromGaloisPoints
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open AlgebraicGeometry NumberField Neron2 AbelianVarietyArithmetic Hypotheses Torsion5 MvPolynomial

def HasGoodReductionModel {K : Type} [Field K] (A : AbelianVariety2 K) : Prop := ∃ 𝒩 : ImportedSmoothModel A (𝓞 K), IsProper 𝒩.hom

def GoodReductionBaseChange : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : AbelianVariety2 K), HasGoodReductionModel A → ∃ (A' : AbelianVariety2 L) (ψ : A.functionField2 →+* A'.functionField2),
    IsCompositum2 a (algebraMap K _) (algebraMap L _) ψ ∧ HasGoodReductionModel A'

def AbelianVarietyProducts : Prop := ∀ (K : ComplexSubfield) [NumberField K], (∃ A : AbelianVariety2 K, A.dim = 0 ∧ HasGoodReductionModel A) ∧
  ∀ A B : AbelianVariety2 K, HasGoodReductionModel A → HasGoodReductionModel B →
    ∃ C : AbelianVariety2 K, C.dim = A.dim + B.dim ∧ HasGoodReductionModel C

def WeierstrassSubMorphism : Prop := ∀ (W : WeierstrassCurve.Projective AlgNumbers) [W.IsElliptic] (x : W.Point → Fin 3 → AlgNumbers),
  (∀ P, P.point = ⟦x P⟧) →
    HasMultihomogeneousRepresentation (RingHom.id AlgNumbers) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def WeierstrassAlgebraicProps : Prop := ∀ (W : WeierstrassCurve.Projective AlgNumbers) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) AlgNumbers, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def IsCutOutByEquation {K : ComplexSubfield} (A : AbelianVariety3 K) (c : ProjectiveCoordCover A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : CoordinateFamily A e, c.FieldInequalityAt P.schemeHom y) ↔ eval₂ e y f = 0)

def EllipticAbelianVariety : Prop := WeierstrassSubMorphism → WeierstrassAlgebraicProps → ∀ (K : ComplexSubfield) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : AbelianVariety3 K) (c : ProjectiveCoordCover A.X (Fin 3)), Hypotheses.dim A = 1 ∧ IsCutOutByEquation A c W.polynomial

def WeierstrassChartSmooth : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def WeierstrassModelCriterion : Prop := WeierstrassChartSmooth → ∀ (K : ComplexSubfield) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : AbelianVariety3 K)
  (c : ProjectiveCoordCover A.X (Fin 3)), IsUnit W.Δ → IsCutOutByEquation A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    HasGoodReductionModel (⟨A.X, A.grp, A.proper, A.integral⟩ : AbelianVariety2 K)

def ExistsGoodReductionAbelianVariety : Prop := GoodReductionBaseChange → AbelianVarietyProducts → WeierstrassSubMorphism → WeierstrassAlgebraicProps → EllipticAbelianVariety → WeierstrassChartSmooth →
  WeierstrassModelCriterion → ProperModelsAllDimensions

end ArithmeticCore.AbelianHeights2.Dual
