import Strengthening.Analytic
import Strengthening.Large

namespace UniversalDet.Stronger
noncomputable section
open Foundations Integration Unified Boundary
variable {D K W : Z} {Ω : Cardinal.{0}}

/-- Specialize all additional conclusions to a *given* joint witness. -/
theorem on_pair (r : Joint Ω D K W) :
    MartinPart D ∧ ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
    ∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
      Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η :=
  ⟨Stronger.martin_part r.zf r.ad, example_on_reals r.zf r.dc r.ta,
    (Stronger.fine_failure r.zf r.dc r.ta).2, transfer r⟩

/-- Extend the exact witness of Unified.paper, retaining its original clauses. -/
theorem paper (v : Vopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W ∧
      MartinPart D ∧ ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D ∧
      ∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧ TA.Application.Cover W D δ ∧
        Approx.Property W D δ ∧ ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η := by
  obtain ⟨D,K,W,r,a,b⟩ := Unified.paper v
  exact ⟨D,K,W,r,a,b,on_pair r⟩

end
end UniversalDet.Stronger
