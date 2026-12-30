import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportAndLaws
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.UnitStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcNumberFields.DegreeFree

theorem oneUnitBaseOf_of (addSmul : AddSmulOf) (gram : GramOf) (sub : SubOf) (rowMove : RowMoveOf)
    (teich : TeichUnitBaseOf) (teichShear : TeichShearBaseOf) (one : OneUnitBaseFrom) : OneUnitBaseOf :=
  fun lim => one lim addSmul sub gram rowMove teich teichShear

theorem frameLawsOf_of' (addSmul : AddSmulOf) (gram : GramOf) (sub : SubOf) (normal : NormalOf) (rowMove : RowMoveOf)
    (teich : TeichUnitBaseOf) (teichShear : TeichShearBaseOf) (one : OneUnitBaseFrom) (unit : UnitOf)
    (shearBase : ShearBaseOf) (shear : ShearOf) : FrameLawsOf :=
  frameLawsOf_of addSmul gram sub normal rowMove teich
    (oneUnitBaseOf_of addSmul gram sub rowMove teich teichShear one) unit shearBase shear

end AbcNumberFields.DegreeFree.Continued.Frames
