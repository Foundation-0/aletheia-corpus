module

public import AbcConjecture.Foundations.Places.Tensor
public import AbcConjecture.Foundations.Places.JoinDegree
import AbcConjecture.Foundations.Places.Degeneration.Level
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.ModelLaws
open HCone JoinSpan
universe u

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 𝒲' : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem joinDegree_box_of_indep (hm : M.mass = 1) (hv : HasUnits v) (h : M.Indep 𝒲 𝒲') (c : PP.Closed 𝒲)
    (c' : PP.Closed 𝒲') {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ 𝒲' Unit)
    (β : κ → ℝ) : jd v (fun i => y i ⊞₂ z) β = jd v y β + Fintype.card ρ * z.mean := by
  refine le_antisymm (by simpa only [box_comm z] using joinDegree_box_le hm hv z y β) ?_
  rw [joinDegree_eq_mean hm hv, joinDegree_eq_mean hm hv, ← Degeneration.mean_powFiltration, ← Fil.mean_box]
  refine Fil.mean_le_of_step_le (Fil.box_step_le fun a b => ?_)
  rw [joinFil_step, joinFil_step, FiniteLengthSystem.powFiltration_step, colSpan_eq_span, ← h.span_inf c c' _ (fun i => hy i _) (hz b),
    ← colSpan_eq_span]
  refine colSpan_mono v fun i => ?_
  rw [add_sub_right_comm]
  exact Fil.inf_le_box_step _ _ _ _

end AbcFoundations.ModelLaws
