/- Reading edition
Derives fourth-power transformation formulas for full and fibre theta jet determinants
from triangular changes of columns and proves vanishing when every selected row is left.
-/

import P.Periods.T.ThetaJetFramesAndReducedPeriods

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : ThetaEvaluationPoint g} {s : ThetaTransformation2 g M} {c d : ℂ}

private theorem det_option_upper_triangular (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem ThetaTransformation2.HasTriangularJetRelation.value2 (h : s.HasTriangularJetRelation c d P Q) (r : ThetaRowIndex g M) (e : Bool) :
    thetaJetEntry M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.transformedJetRow Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem ThetaTransformation2.HasTriangularJetRelation.thetaJetDeterminant_pow_four_eq (h : s.HasTriangularJetRelation c d P Q) (f : ThetaColumnIndex g → ThetaRowIndex g M) :
    thetaJetDeterminant M f P ^ 4 = c ^ (4 * (Finset.univ.filter fun i => ¬ (f i).isRight).card + 8 * (g + 2)) *
      d ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) * (of fun i => s.transformedJetRow Q (f i)).det ^ 4 := by
  obtain ⟨B, ⟨X, A, Y, Z, hB, hA, hZ⟩, h⟩ := h
  have e : (of fun i => thetaJetEntry M P (f i)) =
      of fun i j => (if (f i).isRight then d else c) * ((of fun i => s.transformedJetRow Q (f i)) * B) i j := by
    ext i j
    rw [of_apply, h (f i)]
    rfl
  have hDetPow : B.det ^ 4 = c ^ (8 * (g + 2)) := by
    rw [hB, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, one_mul, mul_pow, hA, hZ]
    ring
  rw [thetaJetDeterminant, e, det_mul_column, det_mul, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_pow,
    mul_pow, mul_pow, hDetPow]
  ring

theorem ThetaTransformation2.HasTriangularJetRelation.stableLead (h : s.HasTriangularJetRelation c d P Q) (f : Option (Fin g) → LayeredIndex (Fin g) M) :
    thetaFibreDeterminant M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) => s.transformedJetRow Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) => thetaJetEntry M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.transformedJetRow Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.transformedJetRow Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [ThetaTransformation2.transformedJetRow, thetaJetEntry]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply, Fintype.sum_option, zero]
  rw [thetaFibreDeterminant, e, det_smul, det_mul, det_option_upper_triangular, mul_pow, mul_pow, hA, Fintype.card_option, Fintype.card_fin]
  ring

theorem theta_jet_det_eq_zero_of_all_left {f : ThetaColumnIndex g → ThetaRowIndex g M} (h : ∀ i, ¬ (f i).isRight) (P : ThetaEvaluationPoint g) :
    thetaJetDeterminant M f P = 0 := by
  refine det_eq_zero_of_column_eq_zero (.inl (.inl true)) fun i => ?_
  simp [thetaJetEntry, h i]

end PeriodLatticeRealization
