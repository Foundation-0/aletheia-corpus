import V3Transfer.Measurability
import V3Invariant.Chain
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

def LeastMeasurable (M : Z) (γ : UniversalDet.Ord) :=
  Cutoffs.Measurable M γ ∧ ∀ α < γ, ¬ Cutoffs.Measurable M α

theorem reflected_least (m : ModelsZFC M) (p : ModelsZFC (rankIn M γ)) (v : ModelsZFC V)
    (e : Elementary (fun _ => False) (rankIn M γ) V id) (j : Cutoffs.Measurable M γ) :
    (¬ ∃ κ, Cutoffs.Measurable V κ) ↔ LeastMeasurable M γ := by
  have b := (measurable_large m j).1.limit m.1
  rw [elem_measure p v e]
  refine ⟨fun h => ⟨j,fun α k z => h ⟨_,(measure_rank m.1 b k).mpr z⟩⟩,?_⟩
  rintro ⟨_,t⟩ ⟨κ,k⟩
  have d := (rankIn_iff.mp k.2.1.1).2
  rw [Ordinal.rank_toZFSet] at d
  exact t _ d ((measure_rank m.1 b d).mp k)

theorem invariant_least (d₀ : V3Invariant.Situation M) (w₀ : Weak.Universal (V3Invariant.J M))
    (l : Boundary.OmegaOne M Λ) :
    (¬ ∃ α, Cutoffs.Measurable (V3Invariant.I M ∅) α) ↔ LeastMeasurable (HOD (V3Invariant.J M)) κ := by
  have a : IsPayoff (V3Invariant.J M) V3Invariant.Two ∅ :=
    ⟨d₀.inner.zf.empty,fun _ i => (notMem_empty _ i).elim⟩
  rw [← V3Invariant.fixed_empty d₀.inner.zf]
  exact reflected_least (d₀.hod a.1) (d₀.cut_zfc w₀ a l) (V3Invariant.I.zfc d₀ w₀ a)
    (V3Invariant.I.elementary d₀ w₀ a l) (d₀.measurable w₀ a.1 l)

end
end V3Transfer
