import AbcConjecture.NumberFields.Effective.Certificate.Defs
import AbcConjecture.NumberFields.Effective.Bounds.ComputableCalculus

namespace AbcNumberFields.E.Cert
open AbcNumberFields AbcNumberFields.E.Bounds

theorem computable_mB (b : ℕ) : Computable (mB b) := by
  have hdiv : Computable fun l : ℕ => (l + b + 1) / 2 :=
    Primrec.nat_div.to_comp.comp (computable_add₂ (computable_add₂ Computable.id (computable_const₂ b)) (computable_const₂ 1)) (computable_const₂ 2)
  exact (compClosure ℕ _ _ (cpow (computable_const₂ 4) hdiv) (computable_const₂ 1)).2.2.2.2

theorem comp_gE : Computable gE := computable_mul₃ (computable_add₂ Computable.id (computable_const₂ 1)) Computable.id

theorem comp_mOf : Computable mOf := computable_mB bC

theorem comp_kapOf : Computable kapOf := by
  have hm := comp_mOf
  have h1 : Computable fun l => 2 * mOf l := computable_mul₃ (computable_const₂ 2) hm
  have h2 : Computable fun l => 2 * (8 * (mOf l + 1) ^ 2 * (l + (cA + 2))) :=
    computable_mul₃ (computable_const₂ 2) (computable_mul₃ (computable_mul₃ (computable_const₂ 8) (cpow (computable_add₂ hm (computable_const₂ 1)) (computable_const₂ 2))) (computable_add₂ Computable.id (computable_const₂ (cA + 2))))
  exact compIter ℕ gE _ _ comp_gE h1 h2

theorem le_gE (N : ℕ) : N ≤ gE N := Nat.le_mul_of_pos_left N (Nat.succ_pos N)

theorem le_iteratedEliminationBound (S N : ℕ) : N ≤ iteratedEliminationBound S N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    rw [iteratedEliminationBound, Function.iterate_succ_apply]
    exact (le_gE N).trans (ih _)

theorem iteratedEliminationBound_succ (S N : ℕ) : iteratedEliminationBound (S + 1) N = max N (iteratedEliminationBound S (gE N)) := by
  rw [max_eq_right ((le_gE N).trans (le_iteratedEliminationBound _ _)), iteratedEliminationBound, iteratedEliminationBound, Function.iterate_succ_apply]

end AbcNumberFields.E.Cert
