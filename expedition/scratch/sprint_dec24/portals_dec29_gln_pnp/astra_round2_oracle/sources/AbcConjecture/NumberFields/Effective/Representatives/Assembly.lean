import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

namespace AbcNumberFields.E.Rep

theorem representativeLaws_of_parts (hV : VarTop) (hW : SetupLemmas)
    (hFamilyOfConfiguration : FamilyOfConfigurationOf)
    (hFamilyShear : FamilyShearOf)
    (hFamLin : FamLin_of)
    (hTransfer : Transfer_of)
    (hZetaNear : ZetaNear_of)
    (hDistZeta : DistZeta_of)
    (hGramDistanceLe : GramDistanceLeOf)
    (hZetaEquivariant : ZetaEquivariantOf)
    (hKOne : KOne_of)
    (hExistsK : ExistsK_of)
    (hTrackingMono : TrackingMonoOf)
    (hTrackingCentred : TrackingCentredOf)
    (hTrackingMoveAll : TrackingMoveAllOf)
    (hTrackingMove : TrackingMoveOf)
    (hTrackingOffProbability : TrackingOffProbabilityOf)
    (hTrackingNear : TrackingNearOf)
    (hTrackingCongr : TrackingCongrOf)
    (hTrackingPullback : TrackingPullbackOf)
    (hTrackingBox : TrackingBoxOf)
    (hTrackingExistsPrime : TrackingExistsPrimeOf)
    (hRepresentativeCentred : RepresentativeCentredOf)
    (hRepExt : RepExt_of)
    (hRepresentativeShear : RepresentativeShearOf)
    (hRepUnit : RepUnit_of)
    (hRepBox : RepBox_of)
    (hRepSmul : RepSmul_of)
    (hRepresentativeDistInner : RepresentativeDistInnerOf)
    (hRepNrmMean : RepNrmMean_of)
    (hRepExact : RepExact_of)
    (hTrackingMap : TrackingMapOf)
    (hRepresentativeInnerCentred : RepresentativeInnerCentredOf)
    (hLowMv : LowMv_of)
    (hLowSmul : LowSmul_of) :
    RepresentativeLaws := by
  have famOfConf : FamilyOfConfiguration := hFamilyOfConfiguration hV hW
  have famShr : FamilyShear := hFamilyShear hV hW
  have famLin : FamLin := hFamLin hV hW
  have transfer : Transfer := hTransfer hV hW
  have zetaNear : ZetaNear := hZetaNear hV hW
  have distZeta : DistZeta := hDistZeta hV hW
  have gramDist_le : GramDistanceLe := hGramDistanceLe hV hW
  have equiZeta : ZetaEquivariant := hZetaEquivariant hV hW
  have kOne : KOne := hKOne hV hW zetaNear equiZeta
  have existsK : ExistsK := hExistsK hV hW transfer zetaNear equiZeta kOne
  have trkMono : TrackingMono := hTrackingMono hV hW
  have trkCtr : TrackingCentred := hTrackingCentred hV hW
  have trkMvAll : TrackingMoveAll := hTrackingMoveAll hV hW
  have trkMv : TrackingMove := hTrackingMove hV hW trkMvAll
  have trkOff : TrackingOffProbability := hTrackingOffProbability hV hW
  have trkNear : TrackingNear := hTrackingNear hV hW
  have trkCongr : TrackingCongr := hTrackingCongr hV hW
  have trkPull : TrackingPullback := hTrackingPullback hV hW
  have trkBox : TrackingBox := hTrackingBox hV hW transfer
  have trkExistsPrime : TrackingExistsPrime := hTrackingExistsPrime hV hW transfer
  have repCtr : RepresentativeCentred := hRepresentativeCentred hV hW trkCtr
  have repExt : RepExt := hRepExt hV hW
  have repShr : RepresentativeShear := hRepresentativeShear hV hW
  have repUnit : RepUnit := hRepUnit hV hW
  have repBox : RepBox := hRepBox hV hW trkBox
  have repSmul : RepSmul := hRepSmul hV hW
  have repDistIp : RepresentativeDistInner := hRepresentativeDistInner hV hW transfer distZeta trkExistsPrime
  have repNrmMean : RepNrmMean := hRepNrmMean hV hW distZeta
  have repExact : RepExact := hRepExact hV hW
  have trkMap : TrackingMap := hTrackingMap hV hW
  have repIpCtr : RepresentativeInnerCentred := hRepresentativeInnerCentred hV hW repDistIp repNrmMean
  have lowMv : LowMv := hLowMv hV hW
  have lowSmul : LowSmul := hLowSmul hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem repNum_of (hV : VarTop) (hW : SetupLemmas) (hR : RepresentativeLaws) (hNumFam : NumFam_of) (hNumExistsK : NumExistsK_of) :
    RepNum :=
  ⟨hNumFam hV hW hR, hNumExistsK hV hW hR⟩

end AbcNumberFields.E.Rep
