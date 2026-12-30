import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportAndLaws
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.MatrixProducts
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.CongruentMatrices
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Transvections
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TeichmullerScaling
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Transport

namespace AbcNumberFields.DegreeFree

theorem transportOf : TransportOf :=
  Continued.Frames.transportOf_of Continued.Frames.movesMulOf Continued.Frames.movesCongrOf
    Continued.Frames.movesTransvectionOf Continued.Frames.movesScalingOf Continued.Frames.transportOfMoves

end AbcNumberFields.DegreeFree
