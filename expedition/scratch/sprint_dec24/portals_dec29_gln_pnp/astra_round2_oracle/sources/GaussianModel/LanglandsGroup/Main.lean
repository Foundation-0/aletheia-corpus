import GaussianModel.LanglandsGroup.TransferCountabilityGerms
import GaussianModel.LanglandsGroup.Models.Main
import GaussianModel.LanglandsGroup.Models.Statement

namespace LanglandsGroupTheory.Main

theorem theorem2 : Statement.EquippedFieldCarriesAll := fun _ _ _ Θ h => h.carriesAll Θ

theorem equipped_exists : Statement.EquippedExists := exists_equipped

theorem corollary : Statement.TensorProductRiemannHypothesis := corollary_of_claims

end LanglandsGroupTheory.Main
