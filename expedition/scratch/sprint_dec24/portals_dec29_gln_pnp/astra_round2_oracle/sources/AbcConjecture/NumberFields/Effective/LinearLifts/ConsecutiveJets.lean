import AbcConjecture.NumberFields.Effective.LinearLifts.Statement
import AbcConjecture.Foundations.JetTheory.LiftCone.Order
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone AbcFoundations.JetTheory.WindowStep

namespace Consecutive
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W} {η l : ℝ}

theorem step (h : Par p η l) (L : Levels D η l) (j : ℕ) :
    ShiftLe ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ IsNormalPoint (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      ShiftLe (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := InvMember.Lift.box (O := O) h hG hG' (O.lift_G h hG)
  exact ⟨(O.lift_G h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.isNormalPoint₂,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end Consecutive

theorem consecutive : Consecutive := by
  intro p _ _ Wb n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, isNormalPoint₂, flat⟩ := Consecutive.step h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (up_up j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨le_up hj' le, ?_, ?_⟩
  · exact isNormalPoint_up (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' isNormalPoint₂
  · exact le_up (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end AbcNumberFields.E.LiftsS
