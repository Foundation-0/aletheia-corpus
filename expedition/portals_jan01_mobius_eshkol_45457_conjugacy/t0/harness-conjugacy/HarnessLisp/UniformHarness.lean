import HarnessLisp.UniversalHarness
import HarnessLisp.DataFlow

namespace HarnessLisp.UniversalHarness
open RichTree RichTree.X DataInternal

/-- The public requirements have a shorter equivalent statement for
    the same serialized system. There is one total data transformation
    producing program codes, with no assumptions on their representation. -/
def Uniform (R : DataFlow.Run) :=
  Computed R ∧ ∃ make, DataFlow.Total make ∧
    ∀ b : Flow.C, ∃ k : X, ∀ a s x y t,
      R s (make (cell k a)) x y t ↔ Flow.Executes b a s x y t

/-- This presentation asks for no designated program inside the machine.
    The code supplier is an ordinary total computation on serialized data. -/
def Programmable (M : Unmarked.System) :=
  ∃ a : DataModel.Format M, Uniform a.run

end HarnessLisp.UniversalHarness
