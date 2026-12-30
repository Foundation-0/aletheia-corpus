import AbelianVarieties.EffectiveTheta.Descent.ThetaConstants
import AbelianVarieties.EffectiveTheta.Equations.Main
import AbelianVarieties.EffectiveTheta.Tangent.Main
import AbelianVarieties.EffectiveTheta.Theta.Assembly
import AbelianVarieties.EffectiveTheta.Torsion.Dense
import AbelianVarieties.EffectiveTheta.Torsion.TangentKernel
import AbelianVarieties.EffectiveTheta.Torsion.Rational

namespace ThetaBound

theorem statement : Statement :=
  statement_of computable_equationBound tangentBoundEff tangentKernel torsionRational torsionDense
    (equations_of tangentKernel torsionRational torsionDense) descent

end ThetaBound
