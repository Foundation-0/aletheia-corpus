import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E
open AbcNumberFields.G (Blk BlockVariableName)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem frame_eq_app_simultaneousShear (z : ι → ℤ) (F : BlockVariableName dep → IVar) :
    G.fr dep z F = app (shA (fun β : Blk dep => (β, false)) (fun β => (β, true)) fun β => z (G.Blk.l β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.fr, app, shA]
  · simp [G.fr, app, shA]

theorem sep_false_true : Sep (fun β : Blk dep => ((β, false) : BlockVariableName dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem lev_smul_wt_le {n : ℕ} (s t : Blk dep → ℝ≥0) (ξ : ℝ≥0) (β : Blk dep) (hst : s β ≤ t β) (l : ℕ) :
    lev (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ lev (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold lev
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem rpFrameOf : StdRepFrameOf := by
  intro _ hShear A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [frame_eq_app_simultaneousShear]
  refine hShear K (fun β : Blk dep => ((β, false) : BlockVariableName dep)) (fun β => (β, true)) (fun β => z (G.Blk.l β)) F _ y e i m
    sep_false_true fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (lev_smul_wt_le s t ξ β h)
  · exact Or.inl h

end AbcNumberFields.E.Scale
