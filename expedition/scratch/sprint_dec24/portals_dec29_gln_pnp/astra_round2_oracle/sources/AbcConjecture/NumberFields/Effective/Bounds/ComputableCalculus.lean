import AbcConjecture.NumberFields.Effective.Bounds.StatementCalculus
import AbcConjecture.NumberFields.UniformInequality.ComputableConstants

namespace AbcNumberFields.E.Bounds
open AbcNumberFields AbcNumberFields.UniformInequality

theorem compPow : CompPow := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem compClosure : CompClosure := fun _ _ _ _ hf hg =>
  ⟨computable_add₂ hf hg, computable_mul₃ hf hg, cpow hf hg, Primrec.nat_max.to_comp.comp hf hg, Primrec.nat_sub.to_comp.comp hf hg⟩

theorem compIter : CompIter := by
  intro α _ f m n hf hm hn
  have key : ∀ (k a : ℕ), Nat.rec (motive := fun _ => ℕ) a (fun _ IH => f IH) k = f^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← ih]
  exact (Computable.nat_rec (h := fun _ p => f p.2) hm hn
    (hf.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun x => key _ _

theorem towerComp : TowerComp := by
  have key : ∀ m n : ℕ, (fun y => 2 ^ y)^[m] n = tower m n := by
    intro m n
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl
  exact (compIter (ℕ × ℕ) (fun y => 2 ^ y) Prod.fst Prod.snd (cpow (computable_const₂ 2) Computable.id) Computable.fst
    Computable.snd).of_eq fun p => key _ _

end AbcNumberFields.E.Bounds
