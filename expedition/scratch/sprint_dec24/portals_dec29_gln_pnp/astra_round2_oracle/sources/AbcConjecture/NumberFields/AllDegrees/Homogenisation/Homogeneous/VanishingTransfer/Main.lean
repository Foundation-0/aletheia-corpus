import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcNumberFields.E.Homog (HomLaws PhiLaws InverseSeriesLaws WittMulBihomogeneous)

theorem hKill_of (hH : HomLaws) (hΦ : PhiLaws) (hB : InverseSeriesLaws) (hW : WittMulBihomogeneous) (hRP : RelPhiW) (hRH : RelHomogW)
    (hRT : RelTransferOfW) (hPT : PlaceTransferW) (hBet : BezoutRelationTermWitt) (hN : ClaimNumW) (hC : ClaimOfW) (hSc : EndScale)
    (hOne : EvalHomOne) (hPhi : EndPhi) (hE : EndOf) (hKO : KillOf) : HomogenisedVanishingTransfer :=
  hKO (hC hH hΦ (hRT hH hΦ hB hW hRP hRH) hPT hBet hN) (hE hH hΦ hSc hOne hPhi)

end AbcNumberFields.DegreeFree.Homog
