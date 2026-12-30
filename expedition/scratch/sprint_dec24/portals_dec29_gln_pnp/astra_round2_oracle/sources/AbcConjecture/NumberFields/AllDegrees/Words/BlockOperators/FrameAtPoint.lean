import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
open AbcFoundations AbcFoundations.WittJets AbcNumberFields.DegreeFree

namespace FrameAtPoint

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

theorem coeff_zero_single [DecidableEq ι] (a l : G.BlockVariableName dep) :
    ((Pi.single a (1 : Witt p) : G.BlockVariableName dep → Witt p) l).coeff 0 = (Pi.single a (1 : JetTheory.Kb p) : G.BlockVariableName dep → _) l := by
  rw [Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp [WittVector.one_coeff_zero, WittVector.zero_coeff]

def shear (c : ι → JetTheory.Kb p) : (G.BlockVariableName dep → JetTheory.Kb p) →ₗ[JetTheory.Kb p] (G.BlockVariableName dep → JetTheory.Kb p) where
  toFun x α := x α + if α.2 then c α.1.l * x (α.1, false) else 0
  map_add' x x' := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring
  map_smul' a x := by
    funext α
    rcases α with ⟨β, _ | _⟩ <;> simp; ring

theorem ker_shear (c : ι → JetTheory.Kb p) : LinearMap.ker (shear (dep := dep) c) = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun x h => ?_
  have hf : ∀ β, x (β, false) = 0 := fun β => by simpa [shear] using congrFun h (β, false)
  funext ⟨β, b⟩
  cases b
  · exact hf β
  · simpa [shear, hf] using congrFun h (β, true)

end FrameAtPoint

open FrameAtPoint in
theorem frameAtPoint : FrameAtPoint := by
  intro p _ ι _ _ dep y
  have key : (fun α l => (Matrix.of (G.fr dep y fun α : G.BlockVariableName dep => Pi.single α (1 : Witt p)) α l).coeff 0) =
      shear (dep := dep) (fun i => (y i).coeff 0) ∘ Pi.basisFun (JetTheory.Kb p) (G.BlockVariableName dep) := by
    funext α l
    rcases α with ⟨β, _ | _⟩ <;>
      simp only [Matrix.of_apply, G.fr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WittVector.add_coeff_zero,
        WittVector.mul_coeff_zero, coeff_zero_single] <;>
      rcases l with ⟨γ, _ | _⟩ <;> simp [shear, Pi.single_apply] <;> split_ifs <;> simp_all
  have h := (Pi.basisFun (JetTheory.Kb p) (G.BlockVariableName dep)).linearIndependent.map'
    (shear (dep := dep) fun i => (y i).coeff 0) (ker_shear _)
  rw [← key] at h
  exact h

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
