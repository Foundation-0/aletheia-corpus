import ExteriorHigh.LiftHigh

/-! Exterior claims of the revised paper. The homogeneity proof uses a
second projection game, then the measures given by the elementary maps
along a play. Rich includes injectivity for the weak-system application.
All quantifiers concern the original transitive background. -/
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}

theorem rich (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ M) (ne : X.Nonempty) (ha : IsPayoff M X A) (abs : Absolute M X A)
    {χ : Ord} (a : χ.toZFSet ∈ M) : Flow.Rich M X A χ :=
  rich_of_mem m u hx ne ha.1 abs a

theorem high (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ M) (ne : X.Nonempty) (ha : IsPayoff M X A) (abs : Absolute M X A) :
    ArbitrarilyHigh M X A :=
  fun _ k _ => (rich m u hx ne ha abs k.1).forget

theorem external (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) :
    Absolute M X A ∧ WinnerIn M X A ∧ ArbitrarilyHigh M X A := by
  obtain ⟨p,g⟩ := external_i_ii m u hx ne ha
  exact ⟨p,g,high m u (Berkeley.sub _ hx) ne ⟨Berkeley.sub _ ha.1,ha.2⟩ p⟩

theorem external_rich (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (hx : X ∈ (Berkeley.N M).carrier) (ne : X.Nonempty)
    (ha : IsPayoff (Berkeley.N M).carrier X A) (a : χ.toZFSet ∈ M) :
    Flow.Rich M X A χ :=
  rich m u (Berkeley.sub _ hx) ne ⟨Berkeley.sub _ ha.1,ha.2⟩ (pairs m u hx ne ha) a

end
end UniversalDet.ExteriorHigh
