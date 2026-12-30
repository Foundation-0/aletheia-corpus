import GaussianModel.AllRanks.HodgeSign.Main
import GaussianModel.AllRanks.GeneratingSeries.Main
import GaussianModel.AllRanks.ModeratePlaces.Main

namespace FormsOfAllRanks.Main

theorem riemannHypothesis : Statement.RiemannHypothesis := Grand.riemannHypothesis_of_shtukas fun _ _ => Grand.nonempty_shtukas

theorem criticalLine : Statement.CriticalLine := Grand.criticalLine_of_shtukas fun _ _ => Grand.nonempty_shtukas

theorem rankOne : Statement.RankOne := Grand.Cusp.rankOne

theorem eigenformsExist : Statement.EigenformsExist := Grand.Cusp.eigenformsExist

end FormsOfAllRanks.Main
