import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace MulTBound
universe u

def shiftEquiv (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem permMatrix_mul_inclRight (F : Type) [Field F] (e : ℕ) :
    bijectionMatrix F (shiftEquiv e) * intCastMatrix₂ F (inrMatrix (Fin 1) (Fin e)) = intCastMatrix₂ F (Contact.mulFirstVarMatrix e) := by
  ext k j
  simp [Matrix.mul_apply, bijectionMatrix, inrMatrix, HarderNarasimhan.mulLin, shiftEquiv]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem transpose_inclRight_mul_inclRight (F : Type) [Field F] (e : ℕ) :
    (intCastMatrix₂ F (inrMatrix (Fin 1) (Fin e))).transpose * intCastMatrix₂ F (inrMatrix (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inrMatrix, Matrix.one_apply, eq_comm]

theorem comap_map_of_mul_eq_one {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).comap t = A := by
  rw [PP.Sub.comap_map]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap t = (((⊥ : M.Sub κ).comap t).map t).map s := by
        rw [PP.Sub.map_map, h, PP.Sub.map_one]
    _ ≤ (⊥ : M.Sub κ).map s := PP.Sub.map_mono s ((PP.Sub.gc_map_comap t).l_u_le ⊥)
    _ = ⊥ := PP.Sub.map_bot s

theorem card_log_two_le (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * mg (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, mg]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end MulTBound

open MulTBound in
theorem mulTBound : MulTBound := by
  intro A e S hS
  have hY : A.B.toLeveledPartitionPartyModel.Word (S.map (intCastMatrix₂ A.F (inrMatrix (Fin 1) (Fin e)))) := PP.Word.map _ hS
  have hX : S.map (intCastMatrix₂ A.F (Contact.mulFirstVarMatrix e)) =
      (S.map (intCastMatrix₂ A.F (inrMatrix (Fin 1) (Fin e)))).map (bijectionMatrix A.F (shiftEquiv e)) := by
    rw [PP.Sub.map_map, permMatrix_mul_inclRight]
  have cut := A.dg.cut _ hY
  rw [comap_map_of_mul_eq_one (transpose_inclRight_mul_inclRight A.F e)] at cut
  have left := A.dg.nonpos _ (PP.Word.map (intCastMatrix₂ A.F (fstProjMatrix (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.tau (fstProjMatrix (Fin 1) (Fin e)) (S.map (intCastMatrix₂ A.F (inrMatrix (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := card_log_two_le e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end AbcNumberFields.DegreeFree.Laws.CurveB
