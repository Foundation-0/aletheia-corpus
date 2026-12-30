import Results.AllFields.LawsOfLifts.AlmostAllPlaces
import Results.AllFields.LawsOfLifts.TransferSatake
import Results.AllFields.LawsOfLifts.RestrictionOfScalars
import Results.AllFields.LawsOfLifts.Branching
import Results.AllFields.LawsOfLifts.Degrees
import Results.AllFields.LawsOfLifts.Twists
import Results.AllFields.LawsOfLifts.TensorInductionAsai
import Results.AllFields.LawsOfLifts.GaloisSide
import Results.AllFields.WeilDeligneOperations.SubquotientsAboveEll
import Results.AllFields.LHomomorphisms.Main
import Results.AllFields.TensorInduction.Main
import Results.AllFields.WeilDeligneOperations.LocalMain

set_option autoImplicit false

open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Rest in
theorem SectionsAndComplements.Close.LawsOfLifts.result : Result ∧ Rest.WeilDeligneOperations₂.SubquotientsInductionsAboveEll :=
  have H := Rest.Hom.result
  have T := Rest.TensorInduction₂.result
  have tr := transfers st_class H
  have tl := tensorLifts almostAll (LawsOfLifts.induction H) BlockLifts.result T
  ⟨⟨⟨almostAll, tr, LawsOfLifts.operations almostAll H T.1, LawsOfLifts.induction H, stages almostAll tr (LawsOfLifts.induction H), LawsOfLifts.blocks H T.1, branching, powers, twists st_degrees,
    twistsL st_degrees almostAll, tl, directSum Rest.WeilDeligneOperations₂.resultLocal, tensorInduction BlockLifts.result T tl, compositeFactors, LawsOfLifts.factors BlockLifts.result, adicTransfers H, LawsOfLifts.conjugation H⟩,
    H, T, Rest.WeilDeligneOperations₂.resultLocal, Rest.WeilDeligneOperations₂.moreAway⟩, Rest.WeilDeligneOperations₂.moreAbove⟩
