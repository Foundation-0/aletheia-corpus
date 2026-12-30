import PCurvature.EquivalentForms.Converse
import PCurvature.EquivalentForms.Variants
import PCurvature.Frobenius.Main
import PCurvature.Hull.Main
import PCurvature.Monodromy.Main
import PCurvature.ReductionToIrreducible.Main

namespace PCurvatureTheory

theorem algebraicMonodromy {ι : Type} [Fintype ι] [DecidableEq ι] {S : Sys ℂ ι} (flat : S.Flat) (irred : S.Irred) : S.AlgebraicMonodromy :=
  Monodromy.algebraic Hull.theoremK flat irred (flat.tame (IsAlgClosed.splits _))

theorem Units.grothendieck (U : Units) : Grothendieck :=
  IrreducibleCase.grothendieck fun _ _ hr flat irred tame =>
    have := Fin.pos_iff_nonempty.1 hr
    (algebraicMonodromy flat irred).algebraic Hull.theoremK U flat irred tame

end PCurvatureTheory
