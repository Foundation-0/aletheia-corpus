import AbcConjecture.NumberFields.AllDegrees.Laws.CurveStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace CurveExists

theorem node_det (N : ℤ) : (FiberClasses.node N).det = 1 := by
  simp [FiberClasses.node, Matrix.det_fin_two_of]

theorem supNorm_node_le {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : supNorm (FiberClasses.node N) ≤ H := by
  unfold supNorm
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [FiberClasses.node]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem node_apart {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => intCastMatrix₂ F (FiberClasses.node (N v)) 0 0 * intCastMatrix₂ F (FiberClasses.node (N w)) 0 1 ≠
      intCastMatrix₂ F (FiberClasses.node (N v)) 0 1 * intCastMatrix₂ F (FiberClasses.node (N w)) 0 0 := by
  intro v w hvw h
  simp [FiberClasses.node, intCastMatrix₂] at h
  exact hvw (hN h).symm

end CurveExists

open CurveExists in
theorem curveExists : CurveExists := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => intCastMatrix₂ A.F (FiberClasses.node (N v))
                  det := fun v => by rw [← Int.cast_det, node_det, Int.cast_one]; exact one_ne_zero
                  apart := node_apart hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  gz := fun v => FiberClasses.node (N v)
                  cast := fun _ => rfl
                  one := fun v => node_det (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => supNorm_node_le (hle v) hH }
           gz := fun _ => rfl
           lab := fun _ => rfl
           range := fun _ => rfl
           H_eq := rfl
           inj := hN
           le := hle }⟩

end AbcNumberFields.DegreeFree.Laws
