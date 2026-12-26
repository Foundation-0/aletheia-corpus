/- Reading edition
State conditions for finiteness of top-form heights. Combine that finiteness, norm comparisons
and bounds on theta and Faltings heights to control the archimedean norm of top forms.
-/

module
public import P.AbelianHeights.A.ArchimedeanTopFormHeightStatement
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Neron2

def TopFormHeightFiniteness : Prop := forallNumberFieldModels fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : ImportedTopFormModel L K g), m.Regular2 →
  isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) → m.relFaltingsHeight2 ≠ ⊥

def TopFormFinitenessReduction : Prop := TopFormCoordinates → TopFormBaseChange → ModelNormCompat → AlgebraicValuationBasics → BaseChangeCompositum → TopFormHeightFiniteness

def ArchimedeanTopFormBoundReduction : Prop := ModelNormCompat → CompositumDescent → EverywhereRegularClosure → UniformizationEighthPowerNormBounds → Small2 → TopFormHeightFiniteness → faltingsHeightLeFormBound →
  ∀ R C C', ThetaHeightBoundForAbelian R C → FaltingsHeightBound2 C' → ArchimedeanTopFormBound

end ArithmeticCore.AbelianHeights2.Dual
