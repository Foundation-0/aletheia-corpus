import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace ShearOf

def shearMatrix {R σ : Type} [CommRing R] [DecidableEq σ] (α γ : σ) (c : R) : Matrix σ σ R :=
  (1 : Matrix σ σ R).updateRow α (Pi.single α (1 : R) + c • (Pi.single γ (1 : R) : σ → R))

theorem det_shearMatrix {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (c : R) :
    (shearMatrix α γ c).det = 1 := by
  have hrow : ∀ k : σ, (Pi.single k (1 : R) : σ → R) = (1 : Matrix σ σ R) k := by
    intro k
    ext l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  unfold shearMatrix
  rw [hrow α, hrow γ, Matrix.det_updateRow_add_smul_self _ h, Matrix.det_one]

theorem updateRow_eq_shearMatrix_mul {R σ A : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : Matrix σ A R)
    (α γ : σ) (c : R) : w.updateRow α (w α + c • w γ) = shearMatrix α γ c * w := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [shearMatrix, Matrix.mul_apply, Matrix.updateRow_self, Pi.single_apply, Finset.sum_add_distrib,
      add_mul]
  · simp [shearMatrix, Matrix.mul_apply, Matrix.updateRow_ne hk, Matrix.one_apply]

end ShearOf

theorem shearOf : ShearOf := by
  intro hN hRM hSB p _ _ W n ζ ξ κ hn hp hex hrule hT hU A σ _ _ _ _ Z w a α γ i χ hne hZ hw hlev
  rw [ShearOf.updateRow_eq_shearMatrix_mul]
  refine hRM hN p W n ζ ξ κ hn hp hex hrule hT (ShearOf.shearMatrix α γ ((p : Witt p) ^ i * χ)) a ?_ ?_ Z w hZ hw
  · rw [ShearOf.det_shearMatrix hne]
    exact isUnit_one
  · intro E hE
    exact hSB hN p W n ζ ξ κ hn hp hex hrule hT hU E a α γ i χ hne hE hlev

end AbcNumberFields.DegreeFree.Continued.Frames
