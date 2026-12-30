import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.KernelImageStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace EvalKernelImageOf

theorem natAbs_ev_zero_le_one (e : ℕ) (k : Unit) (i : Fin e) : (Contact.ev 0 e k i).natAbs ≤ 1 := by
  rw [Contact.ev_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end EvalKernelImageOf

theorem evalKernelImage : ∀ (_ : AbcNumberFields.DegreeFree.Laws.CurveA.VolumeBound), EvalKernelImage := by
  intro hVol A e S hS
  have h := hVol A (Contact.ev 0 e) S 1 hS one_ne_zero (EvalKernelImageOf.natAbs_ev_zero_le_one e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveB
