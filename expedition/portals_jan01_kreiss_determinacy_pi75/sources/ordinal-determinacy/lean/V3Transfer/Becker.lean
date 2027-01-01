import V3Transfer.LargeMeasure
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

/-- The outstanding AD input, using only the lower-bound part of the
   statement attributed to Becker in Sargsyan, Theorem 0.2(3). -/
def BeckerLowerBound : Prop :=
  ∀ D : Z, ModelsZF D → Boundary.AD D → ∀ κ : UniversalDet.Ord,
  Boundary.OmegaOne D (κ.toZFSet) → ∀ α < κ, ¬ Cutoffs.Measurable (HOD D) α

/-- The two conclusions on the way to the lower bound which use no Becker input. -/
theorem first_measurable_candidate (d : V3Invariant.Situation M)
    (w : Weak.Universal (V3Invariant.J M)) (l : Boundary.OmegaOne M Λ) :
    Boundary.AD (V3Invariant.J M) ∧ Boundary.OmegaOne (V3Invariant.J M) Λ ∧
    Cutoffs.Measurable (HOD (V3Invariant.J M)) κ ∧
    ((¬ ∃ α, Cutoffs.Measurable (V3Invariant.I M ∅) α) ↔
     ∀ α < κ, ¬ Cutoffs.Measurable (HOD (V3Invariant.J M)) α) := by
  have j := d.inner.zf
  have e : Cutoffs.Measurable (HOD (V3Invariant.J M)) κ := by
    rw [← V3Invariant.fixed_empty j]
    exact d.measurable w j.empty l
  exact ⟨Revised.Extras.ad j (V3Invariant.dc d.m d.cnt d.u) w,d.first.mp l,e,
    (invariant_least d w l).trans (and_iff_right e)⟩

theorem invariant_from_becker (input : BeckerLowerBound) (d : V3Invariant.Situation M)
    (w : Weak.Universal (V3Invariant.J M)) :
    ¬ ∃ α, Cutoffs.Measurable (V3Invariant.I M ∅) α := by
  obtain ⟨κ,l⟩ := d.first_exists
  obtain ⟨ad,j,_,t⟩ := first_measurable_candidate d w l
  exact t.mpr (input _ d.inner.zf ad _ j)

end
end V3Transfer
