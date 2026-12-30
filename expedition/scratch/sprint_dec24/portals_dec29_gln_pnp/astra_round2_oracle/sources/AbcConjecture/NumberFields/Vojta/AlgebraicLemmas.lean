import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Assembly
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Assembly
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.TaylorCoefficients
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.LeibnizDivision
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Pullback
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearDenominator
import AbcConjecture.NumberFields.SharpDiscriminant.Lattice.DenseOfNoShortDualVector
import AbcConjecture.NumberFields.SharpDiscriminant.Lattice.ShortIndependentVectors
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Retraction
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.WittBall
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TaylorBound
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TopWittComponent
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.JetPolynomialCostFiltration
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.HenselBallJets
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.ExchangeBound
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.LogarithmicTwist
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.JetCharts
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.NormalizedMass
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.MassUpperTail
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.MassLowerTail
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TypicalMonomials
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.SequentialKernel
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.ExpansionIdentity
import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.FrameConditions
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearedInverse
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearedInverseDegree
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RelationDegree
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.WittProductComponents
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.CorrectionInRelations
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.ClearedTaylor

namespace AbcNumberFields.V

open AbcNumberFields.SharpDiscriminant.RationalSystems in
theorem rational_retraction_taylor_denominators : AbcNumberFields.SharpDiscriminant.Rat.RationalSystemLocalFacts :=
  rationalSystemTools_of_parts (retraction_of_leaves invClearEqn invClearDegree relationDegree wittProductIso correctionRelOf
    cleanTaylorOf retractionPull retractionOne retractionDegreeOf retractionThickOf) thickTaylor barLeibniz
    pullFacts clear

open AbcNumberFields.SharpDiscriminant.Lattice in
theorem shortVectors : AbcNumberFields.SharpDiscriminant.Core.IndependentOfNoShortDual := independentOfDense denseOfNoShortDual

open AbcNumberFields.SharpDiscriminant.Aux in
theorem auxiliaryPolynomial : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Auxiliary p K :=
  fun p _ K _ _ => auxiliary_of_leaves p K (wittBall p) taylorBound (topCoeffLinearOf p) (slopeDegreeCostFiltrationLaws_holds p K)
    (henselBallOf_alt p K) (exchangeBoundOf p K) (logTwistBound p K) (chartSubst p K) (massNormalized p)
    (massTailUpper p) (massTailLower p) (countTypicalOf p) (sequentialKernel K) (expansionIdentity p K)
    (auxiliaryOf_twin p K)

end AbcNumberFields.V
