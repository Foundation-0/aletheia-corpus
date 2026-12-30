import AbcConjecture.NumberFields.Elimination.PolynomialDependent
import AbcConjecture.NumberFields.Elimination.Normalisation
import AbcConjecture.NumberFields.Elimination.UniqueRemainder
import AbcConjecture.NumberFields.Elimination.RemainderWeight
import AbcConjecture.NumberFields.Elimination.MonicRelation
import AbcConjecture.NumberFields.Elimination.Determinant
import AbcConjecture.NumberFields.Elimination.Reduction
import AbcConjecture.NumberFields.Elimination.FrobeniusDescent
import AbcConjecture.NumberFields.Elimination.DivisorSupported
import AbcConjecture.NumberFields.Elimination.TwoPolynomials
import AbcConjecture.NumberFields.Elimination.DerivativeSupported
import AbcConjecture.NumberFields.Elimination.WittShift
import AbcConjecture.NumberFields.Elimination.PowerInBase
import AbcConjecture.NumberFields.Elimination.IndexOfPower
import AbcConjecture.NumberFields.Elimination.ExtremeWeights
import AbcConjecture.NumberFields.Elimination.IndexOfFactor
import AbcConjecture.NumberFields.Elimination.InvariantDerivations
import AbcConjecture.NumberFields.Elimination.DropCoordinate
import AbcConjecture.NumberFields.Elimination.ZeroEstimate
import AbcConjecture.NumberFields.Elimination.LowestForm
import AbcConjecture.NumberFields.Elimination.LowestZeros
import AbcConjecture.NumberFields.Elimination.TowerCoefficient
import AbcConjecture.NumberFields.Elimination.GridLemmaOneTower
import AbcConjecture.NumberFields.Elimination.GridLemma
import AbcConjecture.NumberFields.Elimination.Span
import AbcConjecture.NumberFields.Elimination.AlgebraicallyClosed
import AbcConjecture.NumberFields.Elimination.PositiveCharacteristic
import AbcConjecture.NumberFields.Elimination.CertificateOfClass
import AbcConjecture.NumberFields.Elimination.CertificateBound

noncomputable section
namespace AbcNumberFields.Elimination

theorem results : SpanWith gridBound ∧ Elim ∧ CertificateOfClassNonzero ∧ CertificateWith E.Cert.s0 E.Cert.mOf certificateDegree ∧
    ∀ d, GridAt d :=
  results_of
    polynomialDependent normalisation uniqueRemainder remainderWeight divisorSupported twoPolynomials monicRelationOf determinantOf reductionOf frobeniusDescentOf
    derivSupported wittShift powerInBaseOf indexOfPower extremeWeights indexOfFactorOf notKilled dropCoordinateOf zeroEstimateOf lowestForm
    lowestZeros towerCoefficient gridOneOf gridAllOf spanOf elimClosedOf elimOf certOfClassOf certWithOf

theorem spanWith_gridBound : SpanWith gridBound := results.1

theorem elim : Elim := results.2.1

theorem certOfClass : CertificateOfClassNonzero := results.2.2.1

theorem certWith_certificateDegree : CertificateWith E.Cert.s0 E.Cert.mOf certificateDegree := results.2.2.2.1

theorem gridAt (d : ℕ) : GridAt d := results.2.2.2.2 d

end AbcNumberFields.Elimination
