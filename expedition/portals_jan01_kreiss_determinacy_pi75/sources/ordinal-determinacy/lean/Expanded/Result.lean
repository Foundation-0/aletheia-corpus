import Expanded.Binary
import Expanded.Outer
import Expanded.Rank
import Cutoffs.Result
import Strengthening.Result

/-! One invocation of jointWithBasis. All quantification over the two
algebras, external ranks, internal successors and games uses this tuple. -/
namespace UniversalDet.Expanded
noncomputable section
open Integration Foundations Unified Boundary
variable {D K W : Z} {Ω : Cardinal.{0}}

def EveryGap (W D : Z) :=
  ∀ δ, ExtendibleIn W δ → (∃ κ < δ, ExtendibleIn W κ) →
    TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
      Approx.Property W D δ ∧ (∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
      UnboundedExtendibles D

theorem on_pair (j : Joint Ω D K W) (b : Limit.Basis D) :
    Intrinsic.Results D ∧ Cutoffs.Results D ∧ Binary D ∧ EveryGap W D ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a :=
  ⟨Intrinsic.results j.zf j.dc j.ta,Cutoffs.results j.zf j.dc j.ta,binary j.zf j.dc j.ta,
    fun _ => Stronger.transfer_at j,restored j b⟩

theorem paper (v : Vopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
      MartinPart D ∧ Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
      MitchellChoice.Results D W ∧
      (∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
      EveryGap W D ∧ Intrinsic.Results D ∧ Cutoffs.Results D ∧ Binary D ∧
      OrdinalUA D ∧ ¬ OrdinalUA W ∧ TA.UA D ∧ ¬ TA.UA W ∧
      ∃ G, ∃ a : MitchellChoice.Actual D W G, Outside a := by
  obtain ⟨D,K,W,j,b⟩ := Unified.jointWithBasis v
  obtain ⟨mart,ex,fail,large,tail⟩ := Stronger.on_pair j
  obtain ⟨intrinsic,cutoffs,theta,every,G,a,p⟩ := on_pair j b
  obtain ⟨di,di',wo,wo'⟩ := p.change
  exact ⟨D,K,W,j,parameterGames j,sequenceGames j,mart,ex,fail,large,p.old,tail,
    every,intrinsic,cutoffs,theta,di,wo,di',wo',G,a,p⟩

end
end UniversalDet.Expanded
