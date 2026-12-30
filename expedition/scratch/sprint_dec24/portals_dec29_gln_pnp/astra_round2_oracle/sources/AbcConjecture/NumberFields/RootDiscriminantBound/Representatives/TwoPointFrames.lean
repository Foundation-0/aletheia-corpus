import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E.Scale (Sep)
open AbcNumberFields.G (Blk BlockVariableName)

private theorem sep_false_true {ι : Type} {dep : ι → ℕ} :
    Sep (fun β : Blk dep => ((β, false) : BlockVariableName dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem lev_smul_wt_le {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : Blk dep → ℝ≥0)
    (ξ : ℝ≥0) (β : Blk dep) (hst : s β ≤ t β) (l : ℕ) :
    lev (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      lev (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold lev
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem rpFrameOf : StdRepFrameOf := by
  intro hRp _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : frW K dep z' = shearO (fun β : Blk dep => ((β, false) : BlockVariableName dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.Blk.l β)) - K.val (z (G.Blk.l β)))
      (frW K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [frW, G.fr, shearO]
      simp
      ring
    · simp [frW, G.fr, shearO]
  rw [hfr]
  refine ((hRp K hK F (frW K dep z)).shear (fun β : Blk dep => ((β, false) : BlockVariableName dep))
    (fun β => (β, true)) _ _ y e i m sep_false_true fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (lev_smul_wt_le s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end AbcNumberFields.DegreeFree.Layer.Bounded
