import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.ModulusStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.AgreementStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations.Heights AbcNumberFields.DegreeFree

def OneRowModulusFrom : Prop := NearLimit → WittDigits → FreshMeanBound → LeafModulusOf →
  ForAllRules fun ζ ξ κ => IsFrameRule ζ ξ κ → ∀ κ₁ l, IsZeta ζ κ κ₁ l → OneRowModulus ξ l

end AbcNumberFields.DegreeFree.Continued.Frames
