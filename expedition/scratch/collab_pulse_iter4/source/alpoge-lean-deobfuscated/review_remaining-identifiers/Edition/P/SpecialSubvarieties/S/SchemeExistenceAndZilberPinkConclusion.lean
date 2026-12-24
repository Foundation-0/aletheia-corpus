/- Reading edition
Constructs a scheme from a family of existence witnesses and applies a conditional
reduction to a scheme satisfying both required bounds.
-/

import P.SpecialSubvarieties.U.UniformDescentAndZilberPinkInputs
import P.PureShimura.A.AnalyticAndGaloisHypotheses

set_option autoImplicit false
namespace ZilberPinkReduction
open PureShimura2

def ThetaFamiliesExistForAllData : Prop := Nonempty Scheme2
def UniformZilberPink : Prop := ∀ _ : Unit, ZilberPink2
theorem rankStructure (h : scaleFactor5.GenusTransferExists) : ThetaFamiliesExistForAllData := ⟨⟨fun D => (h D).some⟩⟩
theorem uniform_zilber_pink_of_reduction (g : ZilberPinkOfUniformBounds) (S : Scheme2) (e : uniformKernelLevelBound S) (h : uniformHeightOrSubspace S) : UniformZilberPink := fun _ => g ⟨S, e, h⟩

end ZilberPinkReduction
