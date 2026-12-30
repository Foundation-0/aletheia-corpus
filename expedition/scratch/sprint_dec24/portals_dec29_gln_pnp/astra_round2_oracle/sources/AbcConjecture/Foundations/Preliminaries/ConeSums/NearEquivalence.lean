module

public import AbcConjecture.Foundations.JetTheory.Rigidity

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {Ξ x y z : M.F}

theorem Near.refl (Ξ x : M.F) : Near Ξ x x := near_of_eq (t := 0) rfl
theorem Near.symm (h : Near Ξ x y) : Near Ξ y x := (dRay_comm Ξ y x).trans h
theorem Near.trans (h : Near Ξ x y) (h' : Near Ξ y z) : Near Ξ x z :=
  le_antisymm ((dRay_triangle Ξ x y z).trans (by rw [h, h', add_zero])) (dRay_nonneg Ξ x z)
theorem Near.smul (h : Near Ξ x y) (c : ℝ≥0) : Near Ξ (c • x) (c • y) := by rw [Near, dRay_smul, h, mul_zero]
theorem near_iff_tendsto :
    Near Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendsto_dRay Ξ x y, tendsto_nhds_unique (tendsto_dRay Ξ x y)⟩
theorem Near.dRay_eq (h : Near Ξ x y) (z : M.F) : dRay Ξ x z = dRay Ξ y z :=
  le_antisymm ((dRay_triangle Ξ x y z).trans (by rw [h, zero_add]))
    ((dRay_triangle Ξ y x z).trans (by rw [h.symm, zero_add]))

end AbcFoundations.JetTheory
