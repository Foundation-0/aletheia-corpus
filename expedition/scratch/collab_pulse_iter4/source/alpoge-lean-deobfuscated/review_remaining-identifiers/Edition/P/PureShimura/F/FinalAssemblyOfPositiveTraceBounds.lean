/- Reading edition
Instantiates the assembly theorem with the concrete ingredient proofs to obtain the core
statement, then derives the positive representation trace bound proposition from it.
-/

import P.PureShimura.F.FrameAssemblyAndMinusculeWeights
import P.PureShimura.B.BoundedConjugatorPairConstruction
import P.PureShimura.P.ProductLiftOfDeterminantOneMatrices
import P.PureShimura.W.WeylReflectionReachability
import P.PureShimura.S.SplitGadgetBlockCutouts
import P.PureShimura.R.ReflectionInvolutionsAndEquationHeights
import P.PureShimura.B.BoundedTermModelFromCanonicalHeights
import P.PureShimura.T.TermModelConjugationAndAdjoinMembership
import P.PureShimura.I.InvolutionFixedPointsAndPairedBounds
import P.PureShimura.B.BlockProjectionRankAndGeneration
import P.PureShimura.G.GaloisDescentOfConjugatingMatrices
import P.PureShimura.S.SlTwoDomainMovesAndWeightShifts

namespace PureShimura2.LieFrameReduction
theorem core_statement_of_assumptions (a : Siegel2.F.GaloisTransitivity) : KillingTraceProportionalFrame := assembly_of_ingredients PureShimura2.LT.A.move PureShimura2.LieFrameReduction.T.selectorValue affineLineGrading liftArgumentPerm energy (S.bounded_term_model_exists affineLineGrading) (LT.A.cut2 a) (LT.A.sub2 a)
  (S.derive_bound_from_cut (LT.A.lieCenter a) (LT.A.cut2 a)) S.derive_paired_subspace_bound S.gen S.wittVariables
theorem positiveTraceBounds_holds (a : Siegel2.F.GaloisTransitivity) : SubdataAndModularForms.positiveRepresentationTraceBounds := leftLeaf (core_statement_of_assumptions a)
end PureShimura2.LieFrameReduction
