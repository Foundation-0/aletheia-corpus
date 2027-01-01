import Unified.Result
import MLMain
import Strengthening.Result

/- One witness for the two packets. The paper also proves further consequences. -/
namespace UniversalDet.Expanded
open Integration Foundations Unified Boundary
noncomputable section

theorem together {Ω : Cardinal.{0}} (v : Vopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
      MartinPart D ∧ Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
      MitchellChoice.Results D W ∧
      ∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η := by
  obtain ⟨D,K,W,r,b⟩ := Unified.jointWithBasis v
  obtain ⟨mart,ex,fail,large,tail⟩ := Stronger.on_pair r
  exact ⟨D,K,W,r,parameterGames r,sequenceGames r,mart,ex,fail,large,
    MitchellChoice.results r b,tail⟩

#print UniversalDet.Expanded.together
#print axioms UniversalDet.Expanded.together
end
end UniversalDet.Expanded
