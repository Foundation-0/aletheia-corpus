import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.G (Blk BlockVariableName)

namespace FrameFacts

variable {ι : Type} {dep : ι → ℕ}

def rowUnit {R : Type} [One R] (u : ι → R) : BlockVariableName dep → R
  | (_, false) => 1
  | (β, true) => u (G.Blk.l β)

theorem rowUnit_isUnit {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : BlockVariableName dep) :
    IsUnit (rowUnit u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _

theorem isFrame_unit_mul {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (Witt p))
    (c : σ → Witt p) (hc : ∀ α, IsUnit (c α)) (hw : IsFrame w) :
    IsFrame (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (JetTheory.Kb p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IsFrame
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]

end FrameFacts

open FrameFacts in
theorem frameFactsOf : FrameFactsOf := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => rowUnit u α * P.2 (K.rows (BlockVariableName dep) α l),
    isFrame_unit_mul _ _ (rowUnit_isUnit hu) (((hR K).1 (BlockVariableName dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.fr dep y fun α l => rowUnit u α * P.2 (K.rows (BlockVariableName dep) α l)) =
      Matrix.of fun α l => rowUnit u α * P.2 (frW K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.fr, frW, rowUnit, ← hy]
      ring
    · rfl
  simp only [atomValue, stp, Window.pt, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).jets.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (rowUnit_isUnit hu))

end AbcNumberFields.DegreeFree.Layer.Bounded
