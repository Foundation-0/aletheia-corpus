import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements
import AbcConjecture.NumberFields.AllDegrees.TwoParameters.Defs

namespace AbcNumberFields.DegreeFree.Two
open AbcFoundations NumberField

def SlopeLaws : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : Template) (s : WittJets.Scale) (m : ℕ) (J : ℝ),
  E.MachineQ.Hyp T s m → OnePlace T → level (slopeExp T.n) (slopeFactor T.n m) F ≤ J →
    SlopeLawsAt F T s m (slopeFactor T.n m) J

end AbcNumberFields.DegreeFree.Two
