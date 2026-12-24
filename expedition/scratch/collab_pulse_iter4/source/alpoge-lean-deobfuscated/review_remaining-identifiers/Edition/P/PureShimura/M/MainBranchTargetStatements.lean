/- Reading edition
Defines two top-level propositions asserting nonemptiness of the scheme type and the
four-part conjunction of the main good reduction, Hecke, and effective conductor-inertia
statements across all schemes.
-/

import P.PureShimura.G.GradedFamilyFrobeniusStatements
import P.PureShimura.E.EtaleChartUpwardAndMainAssemblies

set_option autoImplicit false
namespace PureShimura2.FinitenessBranch
def AdaptedProfileScheme : Prop := Nonempty Scheme2
def everyAtom : Prop := (∀ S, normProduct.GoodReductionAndHeckeBounds S) ∧ (∀ S, normProduct.existsUniformFamilyModel S) ∧ (∀ S, normProduct.FrobeniusLiftStatement2 S) ∧ (∀ S, GeometricPointStabilizers.EffectiveConductorInertiaBound S)
end PureShimura2.FinitenessBranch
