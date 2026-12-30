import AbcConjecture.NumberFields.Effective.Representatives.Assembly
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main
import AbcConjecture.NumberFields.Effective.ScaleStructure.Main
import AbcConjecture.NumberFields.Effective.Representatives.Families
import AbcConjecture.NumberFields.Effective.Representatives.Transfer
import AbcConjecture.NumberFields.Effective.Representatives.ZetaApproximation
import AbcConjecture.NumberFields.Effective.Representatives.Gram
import AbcConjecture.NumberFields.Effective.Representatives.EquivariantZeta
import AbcConjecture.NumberFields.Effective.Representatives.CanonicalRepresentativeOne
import AbcConjecture.NumberFields.Effective.Representatives.CanonicalRepresentativeExists
import AbcConjecture.NumberFields.Effective.Representatives.TrackingMonotone
import AbcConjecture.NumberFields.Effective.Representatives.TrackingMove
import AbcConjecture.NumberFields.Effective.Representatives.TrackingPullback
import AbcConjecture.NumberFields.Effective.Representatives.TrackingBox
import AbcConjecture.NumberFields.Effective.Representatives.RepresentativeMoves
import AbcConjecture.NumberFields.Effective.Representatives.RepresentativeShear
import AbcConjecture.NumberFields.Effective.Representatives.NormAndDistance
import AbcConjecture.NumberFields.Effective.Representatives.CentredInnerProduct
import AbcConjecture.NumberFields.Effective.Representatives.TrackingMap
import AbcConjecture.NumberFields.Effective.Representatives.LowPoints
import AbcConjecture.NumberFields.Effective.Representatives.StandardNumbers

namespace AbcNumberFields.E.Rep

theorem representativeLaws_holds : RepresentativeLaws :=
  representativeLaws_of_parts varTop setupLemmas_holds
    RepresentativeProofs.RepresentativeFamilies.famOfConf_of
    RepresentativeProofs.RepresentativeFamilies.famShr_of
    RepresentativeProofs.RepresentativeFamilies.famLin_of
    RepresentativeProofs.Transfer.transfer_of
    RepresentativeProofs.ZetaNear.zetaNear_of
    RepresentativeProofs.Gram.distZeta_of
    RepresentativeProofs.Gram.gramDistanceLeOf_holds
    RepresentativeProofs.ZetaEquivariant.equiZeta_of
    RepresentativeProofs.KOne.kOne_of
    RepresentativeProofs.ExistsK.existsK_of
    RepresentativeProofs.TrackingLemmas.trkMono_of
    RepresentativeProofs.TrackingLemmas.trkCtr_of
    RepresentativeProofs.TrackingMove.trkMvAll_of
    RepresentativeProofs.TrackingMove.trkMv_of
    RepresentativeProofs.TrackingLemmas.trkOff_of
    RepresentativeProofs.TrackingLemmas.trkNear_of
    RepresentativeProofs.TrackingLemmas.trkCongr_of
    RepresentativeProofs.TrackingPullback.trkPull_of
    RepresentativeProofs.TrackingBox.trkBox_of
    RepresentativeProofs.TrackingBox.trkExistsPrime_of
    RepresentativeProofs.RepMoves.repCtr_of
    RepresentativeProofs.RepMoves.repExt_of
    RepresentativeProofs.RepShear.repShr_of
    RepresentativeProofs.RepShear.repUnit_of
    RepresentativeProofs.RepMetric.repBox_of
    RepresentativeProofs.RepMoves.repSmul_of
    RepresentativeProofs.RepMetric.repDistIp_of
    RepresentativeProofs.RepMetric.repNrmMean_of
    RepresentativeProofs.RepMoves.repExact_of
    RepresentativeProofs.TrackingMap.trkMap_of
    RepresentativeProofs.RepresentativeInnerCentred.repIpCtr_of
    RepresentativeProofs.Low.lowMv_of
    RepresentativeProofs.Low.lowSmul_of

theorem repNum : RepNum :=
  repNum_of varTop setupLemmas_holds representativeLaws_holds RepresentativeProofs.StandardNumbers.numFam_of RepresentativeProofs.StandardNumbers.numExistsK_of

end AbcNumberFields.E.Rep
