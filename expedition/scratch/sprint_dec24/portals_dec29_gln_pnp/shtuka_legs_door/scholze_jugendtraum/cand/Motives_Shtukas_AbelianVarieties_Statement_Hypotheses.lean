import Motives.Shtukas.AbelianVarieties.Statement.Curves
import Motives.Shtukas.AbelianVarieties.Statement.HodgeStructures
import Motives.Shtukas.AbelianVarieties.Statement.WeilPairingRiemannForm
import Motives.Shtukas.AbelianVarieties.Statement.NumberFieldTheorems
import Motives.Shtukas.AbelianVarieties.Statement.Main

namespace ShtukaTheory.Abelian

structure AbelianVarietyHypotheses : Prop where
  numberFieldTheorems : NumberFieldAbelianVarietyTheorems
  hodge : Nonempty (Hodge 2)
  moduli : ∃ M : Moduli 2, M.Pairing ∧ M.HasCurves

end ShtukaTheory.Abelian
