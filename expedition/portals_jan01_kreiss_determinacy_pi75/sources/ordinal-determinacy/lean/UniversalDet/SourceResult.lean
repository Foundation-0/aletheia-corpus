import UniversalDet.Restored
import UniversalDet.LimitEstimates
import UniversalDet.SearchLedger

/-! Combining the ground cut estimates and the two search trees on one
countable hull. The iteration supply and the identity of its successor
are still separate mathematical obligations. -/
namespace UniversalDet.Limit.PresentedFrame
open ZFSet Forcing
noncomputable section
variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord} {Θ K : Ord} {P R : Z}
  (c : PresentedFrame s E g Θ K P R)

def Local (H : CutData) :=
  ∀ b < c.θ, ∀ A ∈ c.M, ∀ S ∈ c.M, ∀ t ∈ c.M,
    CutOrder s (c.D c.κ) c.carrier c.relation b A S t →
    H (up c.π b) (c.π A) (c.π S) (c.π t) →
    LocalSubsets (c.D c.κ) (c.G ∩ A) b ∧ Columns (c.D c.κ) (c.G ∩ A) b

theorem final_world (N : NeemanAtExtendibles) (dc : DC (E K))
    {H : CutData} (cuts : c.Cuts H) (reg : ∀ b A S t, H b A S t → RegularOrder b A S)
    (loc : c.Local H) (large : UnboundedExtendibles (extension (c.D c.κ) c.G))
    (src : Search.Code.Source (extension (c.D c.κ) c.G) (c.D (c.κ+1))) :
    FinalWorld (extension (c.D c.κ) c.G) := by
  have cofinal := c.cofinal_estimates cuts reg loc
  have count := c.collapse.stage_count c.frame.bound
  have m := c.presented.model cofinal
  exact restored N c.frame count c.presented (c.dependent dc) cofinal large
    (src.pairs m (extension_countable count _) large)

end
end UniversalDet.Limit.PresentedFrame
