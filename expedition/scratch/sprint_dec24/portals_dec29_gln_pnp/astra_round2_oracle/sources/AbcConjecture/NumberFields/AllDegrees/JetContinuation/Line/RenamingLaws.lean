import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (ResData)

theorem renamingLaws : RenamingLaws := by
  intro p _ _ W h
  refine ⟨fun x y => LeveledPartitionPartyModel.mv_box _ h x y, fun n x hu hd hx => ?_⟩
  have kept := FiniteLengthSystem.mapFiltration_keeps _ (W.act_length h Unit) n.opp hx
  change Fil.Keeps (h • n.up) (h • n.dn) (h • x) at kept
  rwa [hu, hd] at kept

end AbcNumberFields.DegreeFree.Continued.Line
