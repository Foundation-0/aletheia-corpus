module

public import AbcConjecture.Foundations.Places.Tags.SylvesterRank
import AbcConjecture.Foundations.Places.Tags.Norms.Values

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace TagSys
variable {T : Type} [Preorder T] (τ : TagSys T)

theorem LenReal.exists_preReal {τ : TagSys T} (R : τ.LenReal) : Nonempty τ.PreReal := by
  have hO : ∀ φ, R.atoms.normSys.shiftedStandardLattice φ Unit = R.O φ := fun φ => (R.shiftedLatticePow_eq φ Unit).trans (PP.Sub.pow_unit _)
  have hU : (fun p : T × ℝ => R.U p.1 ⊔ R.atoms.normSys.shiftedStandardLattice p.2 Unit) = R.atoms.U :=
    funext fun p => congrArg (R.U p.1 ⊔ ·) (hO p.2)
  refine ⟨⟨R.atoms.normSys, R.tame, R.U, R.mono, fun φ => (hO φ).symm, hU ▸ R.atoms.gen, fun ϑ φ l => ?_,
    fun φ ρ κ _ _ v l => ?_⟩⟩
  · simp only [hO]
    exact R.atoms.shift_atom ϑ (l, φ) _
  · rw [R.shiftedLatticePow_eq]
    exact R.vol_window φ v l
theorem exists_preReal : Nonempty τ.PreReal := τ.exists_lenReal.elim LenReal.exists_preReal
end TagSys

end AbcFoundations
