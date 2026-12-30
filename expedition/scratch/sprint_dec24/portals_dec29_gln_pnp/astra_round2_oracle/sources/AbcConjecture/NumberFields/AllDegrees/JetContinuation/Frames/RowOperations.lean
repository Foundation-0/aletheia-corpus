import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace RowMoveOf

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_of_isUnit_det {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (Witt p))
    (hM : IsUnit M.det) : IsFrame M := by
  have unit : IsUnit (WittVector.constantCoeff.mapMatrix M) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
    exact hM.map _
  exact Matrix.linearIndependent_rows_of_isUnit unit

theorem eq_of_near (hNL : NearLimit) {M : FiniteLengthSystem.{0} (JetTheory.Kb p)} {x y : M.F}
    (h : ∀ ε > 0, Near x y ε) : x = y := by
  have hx : TendsNear p (fun _ => x) x := ⟨0, Eventually.of_forall fun _ => by
    simpa using WittJets.Near.refl x le_rfl⟩
  have hy : TendsNear p (fun _ => x) y := ⟨1, Eventually.of_forall fun D =>
    h _ (by have : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D; positivity)⟩
  exact (hNL p M (fun _ => x)).2.1 x y hx hy

end RowMoveOf

open RowMoveOf in
theorem rowMoveOf : RowMoveOf := by
  intro hNL p _ _ W n ζ ξ κ _ _ _ hrule hT σ _ _ M a hM hbase A _ _ Z w hZ hw
  obtain ⟨E, hE, hnear⟩ := hT (I := Bool) (τ := fun _ => σ) Z w (fun b => bif b then M else 1) (fun _ => a) hZ hw
    (fun b => by cases b
                 · exact isFrame_of_isUnit_det 1 (by simp)
                 · exact isFrame_of_isUnit_det M hM)
  have same : ξ E M a = ξ E 1 a := (hbase E hE).trans (hrule.base E a hE).symm
  refine eq_of_near hNL fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hi⟩ := hnear (ε / 2) (half_pos hε)
  have top := hi true
  have bot := hi false
  simp only [Bool.cond_true, Bool.cond_false, Matrix.one_mul] at top bot
  rw [same] at top
  simpa using (top.symm.trans bot)

end AbcNumberFields.DegreeFree.Continued.Frames
