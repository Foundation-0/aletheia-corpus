import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

theorem degFinZero : DegFinZero := by
  intro A S
  rw [PP.Sub.eq_of_isEmpty S ⊥]
  have hsum : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) =
      A.dg.deg (⊥ : A.M.Sub Unit) + A.dg.deg (⊥ : A.M.Sub (Fin 0)) := by
    rw [← A.dg.oplus ⊥ ⊥ (PP.Word.bot _) (PP.Word.bot _), PP.Sub.oplus_bot]
  have hperm : A.dg.deg (⊥ : A.M.Sub (Unit ⊕ Fin 0)) = A.dg.deg (⊥ : A.M.Sub Unit) := by
    rw [← A.dg.reindex (Equiv.sumEmpty Unit (Fin 0)).symm ⊥ (PP.Word.bot _), PP.Sub.map_bot]
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA
