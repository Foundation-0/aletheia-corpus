import AbcConjecture.Foundations.Places.ArithmeticDataOfModel
import AbcConjecture.NumberFields.LiouvilleRule.Model
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.KernelPrime
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.ResidueMapLift
import AbcConjecture.NumberFields.AllDegrees.WittEmbeddings.PairCount
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.FrobeniusLaw
import AbcConjecture.NumberFields.AllDegrees.Laws.Main
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Main
import AbcConjecture.NumberFields.AllDegrees.ScaleSystems.Level.Main
import AbcConjecture.NumberFields.AllDegrees.GeometryOfNumbers.ReducedIntegralBasis
import AbcConjecture.NumberFields.RootDiscriminantBound.SharpDegreeExistence
import AbcConjecture.NumberFields.RootDiscriminantBound.RemovalExistence
import AbcConjecture.NumberFields.RootDiscriminantBound.Main
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Main
import AbcConjecture.NumberFields.RelativeDiscriminant.ProductFormula

namespace AbcNumberFields.Relative
open AbcFoundations AbcNumberFields.DegreeFree

theorem calculusBelow : CalculusBelow := fun _ _ hn hb => Two.calcOneBelow_calculusFactor (fun F _ _ T s m J hyp one hJ =>
  Layer.Bounded.slopeLaws_of (existsFrobeniusArith (G.modelExists.elim arith_of_model)) Layer.Bounded.existsSharpDegree_holds
    Laws.numberFieldModelLaws_holds
    (pairCountOf pairPrime pairLift) existsGoodBasis existsRemovalData (continuedLevelOf Continued.existsContinued)
    Layer.Bounded.pairIntervalFacts_holds Layer.Bounded.stages F T s m J hyp one (by rwa [Layer.Bounded.sumLevel, add_comm])) hn hb

end AbcNumberFields.Relative
