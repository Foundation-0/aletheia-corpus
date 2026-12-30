module

public import AbcConjecture.Foundations.JetTheory.Bands.Order
import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve.SelfDuality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
namespace Member
variable [IsAlgClosed K] (hM : M.mass = 1) {X G L P R T T' W : Member a}
include hM
theorem star_of_parts (hL : L.Unstable) (h₁ : MemberLe G L) (h₂ : MemberLe L ((p : ℝ≥0) • G)) {C : ℝ≥0} (hT : MemberLe T (C • L))
    (hT' : MemberLe T' (C • L)) (hc : Compat T T') (h0 : ipL T T' = 0) (hW : IsSum (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : IsSum ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (rat p s) = T.leg s ⊞₂ T'.leg s :=
  Sharp.star_of_parts hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem le_of_sat (hR : R.Unstable) (hP : P.Unstable) (h : Compat P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : Member a, IsSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ IsUnstablePart Y Q ∧
      Compat P Q ∧ Compat R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : MemberLe (θ • P) R) : MemberLe P R :=
  Sharp.le_of_sat hM hR hP h sat hθ hle
end Member

end AbcFoundations.JetTheory
