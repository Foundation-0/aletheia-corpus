import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA.Volume
open AbcFoundations NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace DegBotTop

variable (A : Host)

private theorem permMatrix_mul_symm_eq_one {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    bijectionMatrix A.F e * bijectionMatrix A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [bijectionMatrix, Ne.symm hk])
    (by simp)]
  simp [bijectionMatrix, Matrix.one_apply, eq_comm]

theorem deg_bot_congr {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← PP.Sub.map_bot (bijectionMatrix A.F e), A.dg.reindex e ⊥ (PP.Word.bot ι)]

theorem deg_top_congr {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← PP.Sub.map_top (permMatrix_mul_symm_eq_one A e), A.dg.reindex e ⊤ (PP.Word.top ι)]

theorem deg_bot_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← PP.Sub.oplus_bot, A.dg.oplus _ _ (PP.Word.bot ι) (PP.Word.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.deg_bot
  rw [unit, add_zero]

theorem deg_top_sum_unit (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← PP.Sub.oplus_top, A.dg.oplus _ _ (PP.Word.top ι) (PP.Word.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.deg_top
  rw [unit, add_zero]

theorem deg_bot_top_fin (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← deg_bot_sum_unit, deg_bot_congr A (Equiv.emptySum (Fin 0) Unit), ← deg_top_sum_unit,
      deg_top_congr A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.deg_bot, A.deg_top⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← deg_bot_congr A e, deg_bot_sum_unit, ← deg_top_congr A e, deg_top_sum_unit]
    exact ih

end DegBotTop

theorem degBotTop : DegBotTop := fun A ι _ => by
  rw [DegBotTop.deg_bot_congr A (Fintype.equivFin ι), DegBotTop.deg_top_congr A (Fintype.equivFin ι)]
  exact DegBotTop.deg_bot_top_fin A _

end AbcNumberFields.DegreeFree.Laws.CurveA.Volume
