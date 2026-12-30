import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace DegGraph

theorem intMatrixCast_projLeft (K : Type) [Field K] (ι κ : Type) [DecidableEq ι] :
    intCastMatrix₂ K (fstProjMatrix ι κ) = Matrix.fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K) := by
  ext i (j | j) <;> simp [fstProjMatrix, Matrix.one_apply, eq_comm]

theorem mul_log_two_le_mulLogTwoMul (m : ℕ) : m * Real.log 2 ≤ mg m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [mg]
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log two_pos ?_) (Nat.cast_nonneg m)
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    linarith

end DegGraph

open DegGraph in
theorem degGraph : DegGraph := by
  intro A ι κ _ _ _ _ t Λ hΛ
  set X := SectionHeight.graph (intCastMatrix₂ A.F t) Λ
  have hX : A.B.toLeveledPartitionPartyModel.Word X :=
    PP.Word.inf (PP.Word.oplus (PP.Word.top ι) hΛ) (PP.Word.comap _ (PP.Word.bot κ))
  have cut := A.dg.cut X hX
  have hmap : X.map (intCastMatrix₂ A.F (fstProjMatrix ι κ)) = Λ.comap (intCastMatrix₂ A.F t) := by
    rw [intMatrixCast_projLeft]; exact SectionHeight.map_graph _ _
  have hbot : A.dg.deg (X.comap (intCastMatrix₂ A.F (inrMatrix ι κ)) : A.M.Sub κ) ≤ 0 :=
    A.dg.nonpos _ (PP.Word.comap _ hX)
  have htau : 0 ≤ A.B.tau (fstProjMatrix ι κ) X :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hmg := mul_log_two_le_mulLogTwoMul (Fintype.card ι + Fintype.card κ)
  rw [hmap, Fintype.card_sum] at cut
  push_cast at hmg cut
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveA
