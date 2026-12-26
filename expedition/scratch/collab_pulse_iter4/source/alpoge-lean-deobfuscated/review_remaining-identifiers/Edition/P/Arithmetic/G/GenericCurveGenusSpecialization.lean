/- Reading edition
Formulates open chart exclusions for missing or unsuitable generic models and a genus
preservation condition that together imply a generic model dichotomy.
-/

module
public import P.Arithmetic.C.CoefficientChartsForHeightAndPointBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial ArithmeticResults.Curves2

def NonModelLocusWitness : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (CoefficientRing n), ∀ [℘.IsPrime],
  (¬ ∃ (K : Type) (_ : Field K) (_ : Algebra (residueFractionField ℘) K) (t y : K), importedIsModel (genericModelPolynomial ℘) t y) →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [Algebra F K] (G : F[X][X]) (t y : K),
      importedIsModel G t y → DegreeLe2 G n → ¬ InCoefficientChart ℘ f (coeffGrid n G)

def AlgebraicWitnessChart : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (CoefficientRing n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (residueFractionField ℘) K] (t y : K), importedIsModel (genericModelPolynomial ℘) t y → ¬ IsCurveFunctionField (residueFractionField ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      IsCurveFunctionField F K' → importedIsModel G t' y' → DegreeLe2 G n → ¬ InCoefficientChart ℘ f (coeffGrid n G)

def GenusPreservationChart : Prop := ∀ n : ℕ, ∀ ℘ : Ideal (CoefficientRing n), ∀ [℘.IsPrime] (K : Type) [Field K]
  [Algebra (residueFractionField ℘) K] (t y : K), importedIsModel (genericModelPolynomial ℘) t y → IsCurveFunctionField (residueFractionField ℘) K →
    ∃ f ∉ ℘, ∀ (F : Type) [Field F] [NumberField F] (K' : Type) [Field K'] [Algebra F K'] (G : F[X][X]) (t' y' : K'),
      IsCurveFunctionField F K' → importedIsModel G t' y' → DegreeLe2 G n → InCoefficientChart ℘ f (coeffGrid n G) →
        genus2 F K' = genus2 (residueFractionField ℘) K

def GenericModelDichotomyReduction : Prop := NonModelLocusWitness → AlgebraicWitnessChart → GenusPreservationChart → GenericModelDichotomy

end ArithmeticCore.HankelDeterminantsAndCurves
