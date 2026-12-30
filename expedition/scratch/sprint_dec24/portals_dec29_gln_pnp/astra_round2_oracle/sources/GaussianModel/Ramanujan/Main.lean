import GaussianModel.Ramanujan.GramIntersectionMatrix.Main
import GaussianModel.Ramanujan.Automorphic.EveryRank
import GaussianModel.Ramanujan.BaseChange.Main
import GaussianModel.RankTwo.Main

namespace RamanujanBound.Main
open RamanujanBound.Statement

theorem beyondDegreeOne {n : ℕ} (h : n ≠ 2) : RamanujanBeyondDegreeOne n := Cusp.beyond_of_ne_two h

theorem ramanujan (n : ℕ) : Ramanujan n := Change.ramanujan (Cusp.beyond RankTwoForms.Main.riemann_hypothesis_gl2_cusp_forms) n

theorem formsExist (n : ℕ) : FormsExist n := Cusp.formsExist n

theorem moderateGrowthSuffices (n : ℕ) : ModerateGrowthSuffices n := Cusp.moderateGrowthSuffices n

theorem squareIntegrableSuffices (n : ℕ) : SquareIntegrableSuffices n := Cusp.squareIntegrableSuffices n

end RamanujanBound.Main
