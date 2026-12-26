/- Reading edition
States that proper flat group models of abelian varieties over valuation rings have
geometrically connected fibers. Records that integrality and semiabelian reduction of
proper models follow from listed ingredients.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semiabelian2
open CategoryTheory AlgebraicGeometry NumberField Neron2

def ProperModelConnectedFibers : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : AbelianVariety2 K)
  (O : ValuationSubring K) (G : GroupScheme2 O), IsProper G.X.hom → Flat G.X.hom →
    Nonempty (Grp.mk A.toOver ≅ baseChange2 O.subtype G) → GeometricallyConnected G.X.hom

def SmoothModelIntegrality : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety2 K)
  (𝒩 : ImportedSmoothModel A (𝓞 K)) (law : GrpObj (Over.mk 𝒩.hom)), IsProper 𝒩.hom → IsLaw2 𝒩 law →
    GeometricallyIntegral 𝒩.hom ∧ HasSemiabelianReduction2 𝒩

def ModelIntegralityReduction : Prop := ValuationRingExtension → BaseChangePointsEquiv → SplitToriAndAbelianVarietiesAreSemiabelian → ProperModelConnectedFibers → SmoothModelIntegrality

end ArithmeticCore.AbelianHeights2.Semiabelian2
