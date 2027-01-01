import Standard.Proposition
import Expanded.Result

namespace UniversalDet.Standard
noncomputable section
open Integration Foundations Unified Boundary Expanded
variable {Ω : Cardinal.{0}}

theorem paper (v : StructureVopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
      MartinPart D ∧ Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
      MitchellChoice.Results D W ∧
      (∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
      EveryGap W D ∧ Intrinsic.Results D ∧ Cutoffs.Results D ∧ Binary D ∧
      OrdinalUA D ∧ ¬ OrdinalUA W ∧ TA.UA D ∧ ¬ TA.UA W ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a :=
  Expanded.paper (to_predicate v)

end
end UniversalDet.Standard
