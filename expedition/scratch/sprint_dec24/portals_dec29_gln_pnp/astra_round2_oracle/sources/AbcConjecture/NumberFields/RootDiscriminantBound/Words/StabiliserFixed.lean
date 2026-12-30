import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)

theorem fixFactsOf : FixFactsOf := by
  intro hpt hrow A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := hpt K.S P (frW K dep z) E hP (((hrow K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.res P).act.hom h).app Unit ((K.S.pt (frW K dep z) (G.wt dep s t) P E).step b) =
      (K.S.pt (frW K dep z) (G.wt dep s t) P E).step b
    rw [← LeveledPartitionPartyModel.mv_step, ← LeveledPartitionPartyModel.smul_def, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [PP.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [PP.Hom.app_inf, ihx, ihy]

end AbcNumberFields.DegreeFree.Layer.Bounded
