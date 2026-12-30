import AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import AbcConjecture.NumberFields.Torelli.Jacobian.WeylLemma
import AbcConjecture.NumberFields.Torelli.Jacobian.Divergence
import AbcConjecture.NumberFields.Torelli.Jacobian.TopFormsExact
import AbcConjecture.NumberFields.Torelli.Jacobian.RieszWeakDirichlet
import AbcConjecture.NumberFields.Torelli.Jacobian.DirichletRegularity
import AbcConjecture.NumberFields.Torelli.Jacobian.LocalPrimitive
import AbcConjecture.NumberFields.Torelli.Jacobian.ChainIntegrals
import AbcConjecture.NumberFields.Torelli.Jacobian.ExactForms
import AbcConjecture.NumberFields.Torelli.Jacobian.WeakSolutions
import AbcConjecture.NumberFields.Torelli.Jacobian.SegmentWeakSolution
import AbcConjecture.NumberFields.Torelli.Jacobian.ChainWeakSolution
import AbcConjecture.NumberFields.Torelli.Jacobian.PoissonEquation
import AbcConjecture.NumberFields.Torelli.Jacobian.OrthonormalBasis
import AbcConjecture.NumberFields.Torelli.Jacobian.PeriodPairing
import AbcConjecture.NumberFields.Torelli.Jacobian.AbelMap
import AbcConjecture.NumberFields.Torelli.Jacobian.PeriodSurjective
import AbcConjecture.NumberFields.Torelli.Jacobian.AbelConverse
import AbcConjecture.NumberFields.Torelli.Jacobian.AbelPrincipalDivisorSum
import AbcConjecture.NumberFields.Torelli.Jacobian.Existence
import AbcConjecture.NumberFields.Torelli.Jacobian.HyperellipticCurve
import AbcConjecture.NumberFields.Torelli.Jacobian.EveryGenus

namespace AbcNumberFields.Torelli

theorem Abel.done [UptoEnergy] : Abel.Stages where
  weyl := Abel.weyl_proof
  divergence := Abel.divergence_proof
  topExact := Abel.topExact_proof
  riesz := Abel.riesz_proof
  dirichlet := Abel.dirichlet_proof
  localPrim := Abel.localPrim_proof
  joinLaws := Abel.joinLaws_proof
  exact := Abel.exact_proof
  weakLaws := Abel.weakLaws_proof
  thomStep := Abel.thomStep_proof
  thom := Abel.thom_proof
  solvable := Abel.solvable_proof
  basisExists := Abel.basisExists_proof
  pairing := Abel.pairing_proof
  abelMap := Abel.abelMap_proof
  onto := Abel.onto_proof
  abelDual := Abel.abelDual_proof
  abelSum := Abel.abelSum_proof
  top := Abel.top_proof
  oddCurve := Abel.oddCurve_proof
  occurs := Abel.occurs_proof

end AbcNumberFields.Torelli
