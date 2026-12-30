import ZilberPink.Siegel.GaloisConjugation.ThetaDescent
import ZilberPink.Siegel.GaloisConjugation.ConjugateDomains
import ZilberPink.Siegel.Assembly

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

theorem thetaCharacteristicShift_of_action : L2 → ThetaCharacteristicShift := fun _ => th0
theorem oC0 : L2 → GaloisMarkingSymplecticCompat → GaloisMarkingInverse → C0 := c0
theorem oC1 : ThetaCharacteristicShift → GaloisMarkingTransfer → C0 → C1 := c1
theorem conjugationAuxiliary_holds : C3a := c3a
theorem oC3 : L3 → C3a → C3 := fun _ => c3
theorem oC4 : L2 → LieTransportOfStructure → TranslatesLocallyFinite → A2 → GaloisMarkingComposition → ThetaCharacteristicShift → WeaklySpecialAlgebraicity → C1 → F.ZeroSetTransport → C4 := c4
theorem oC5 : L2 → L3 → L4 → L5 → TightHullExists → C0 → C2 → C3a → C3 → C5 := fun _ _ _ => c5
theorem oC6 : L2 → L9 → TightHullExists → SingleTranslateOpenDense → A2 → GaloisMarkingComposition → MOD → WeaklySpecialAlgebraicity → C1 → C4 → C5 → F.ZeroSetTransport → C6 :=
  fun a b c d e f _ => c6 a b c d e f
theorem oC7 : L2 → L9 → TightHullExists → LieTransportOfStructure → TranslatesLocallyFinite → A2 → WeaklySpecialAlgebraicity → C0 → C1 → C3 → C4 → C6 → F.ZeroSetTransport → C7 :=
  fun a b c d e _ => c7 a b c d e
theorem oC8 : L2 → L9 → TightHullExists → LieTransportOfStructure → TranslatesLocallyFinite → C0 → C2 → C3 → C6 → C8 := c8
theorem oC9 : L3 → L4 → GaloisMarkingInverse → C0 → C3a → C9 := fun _ _ => c9
theorem weaklySpecialConjugate_of_parts : GoodLevelExists → FixedPartForBranch → L4 → L9 → TightHullExists → SpecialDomainsAdmissible → CMPointsDense → CMPointsCountable → C0 → C3 → C7 → C8 → C9 → WeaklySpecialConjugate := conj
theorem all (o : Leaves1) : Leaves1 :=
  { o with thetaCharacteristicShiftOf := thetaCharacteristicShift_of_action, oC0 := oC0, oC1 := oC1, auxiliaryHypothesis₅ := conjugationAuxiliary_holds, oC3 := oC3, oC4 := oC4, oC5 := oC5, oC6 := oC6,
           oC7 := oC7, oC8 := oC8, oC9 := oC9, weaklySpecialImplication := weaklySpecialConjugate_of_parts }

end P1
end SiegelZilberPink
