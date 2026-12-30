import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Statement
import AbcConjecture.NumberFields.Statement.Explicit

namespace AbcNumberFields.Points
open AbcVojtaHyperbolicity (tower)
open DegreeFree.Vojta.VojtaExplicitBounds

def AllPointsTower : Prop := (VojtaWith fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) ∧
  (HypersurfaceWith fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)) ∧ TermsWith fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)

end AbcNumberFields.Points
