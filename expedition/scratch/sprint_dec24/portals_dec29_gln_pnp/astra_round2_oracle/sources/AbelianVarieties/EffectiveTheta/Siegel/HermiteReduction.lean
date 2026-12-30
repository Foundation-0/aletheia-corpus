import AbelianVarieties.EffectiveTheta.Siegel.ShortestBasisVector
import AbelianVarieties.EffectiveTheta.Siegel.SchurComplement

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {g : ℕ}

private theorem inBasis_apply {ν : Type} [Fintype ν] [DecidableEq ν] (U : GL ν ℤ) (Y : Matrix ν ν ℝ) (i j : ν) :
    inBasis U Y i j = ∑ a, ∑ b, (U : Matrix ν ν ℤ) a i * Y a b * (U : Matrix ν ν ℤ) b j := by
  rw [Finset.sum_comm]
  simp [inBasis, mul_apply, Finset.sum_mul]

private def liftMatrix (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of (Fin.cons (Fin.cons 1 r) fun i => Fin.cons 0 (W i))

private theorem det_liftMatrix (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : (liftMatrix r W).det = W.det := by
  have e : (liftMatrix r W).submatrix Fin.succ Fin.succ = W := by
    ext i j
    simp [liftMatrix]
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, e]
  simp [liftMatrix]

theorem exists_lift {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (h : Y.IsSymm) (h0 : 0 < Y 0 0) (W : GL (Fin g) ℤ) :
    ∃ U : GL (Fin (g + 1)) ℤ, inBasis U Y 0 0 = Y 0 0 ∧ (∀ i : Fin g, |inBasis U Y 0 i.succ| ≤ Y 0 0 / 2) ∧
      schurComplement (inBasis U Y) = inBasis W (schurComplement Y) := by
  set c : Fin g → ℝ := fun j => ∑ k, Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j with hc
  set r : Fin g → ℤ := fun j => -round (c j / Y 0 0) with hr
  have hdet : IsUnit (liftMatrix r (W : Matrix (Fin g) (Fin g) ℤ)) := by
    rw [isUnit_iff_isUnit_det, det_liftMatrix, ← isUnit_iff_isUnit_det]
    exact W.isUnit
  obtain ⟨U, hU⟩ := hdet
  have hs : ∀ k : Fin g, Y k.succ 0 = Y 0 k.succ := fun k => h.apply _ _
  have e0 : inBasis U Y 0 0 = Y 0 0 := by
    simp [inBasis_apply, hU, liftMatrix, Fin.sum_univ_succ]
  have e1 : ∀ j : Fin g, inBasis U Y 0 j.succ = Y 0 0 * r j + c j := fun j => by
    simp [inBasis_apply, hU, liftMatrix, Fin.sum_univ_succ, hc]
  have e2 : ∀ i j : Fin g, inBasis U Y i.succ j.succ = r i * (Y 0 0 * r j + c j) + c i * r j +
      ∑ a, ∑ b, (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ * (W : Matrix (Fin g) (Fin g) ℤ) b j := by
    intro i j
    have a1 : ∑ k, r i * Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j = r i * c j := by
      simp only [hc, Finset.mul_sum, mul_assoc]
    have a2 : ∑ k, (W : Matrix (Fin g) (Fin g) ℤ) k i * Y 0 k.succ * r j = c i * r j := by
      simp only [hc, Finset.sum_mul, mul_comm (Y _ _)]
    simp only [inBasis_apply, hU, liftMatrix, Fin.sum_univ_succ, of_apply, Fin.cons_zero, Fin.cons_succ, hs,
      Finset.sum_add_distrib, a1, a2]
    ring
  refine ⟨U, e0, fun i => ?_, ?_⟩
  · have : Y 0 0 * r i + c i = Y 0 0 * (c i / Y 0 0 - round (c i / Y 0 0)) := by
      simp only [hr, Int.cast_neg]
      field_simp
      ring
    rw [e1, this, abs_mul, abs_of_pos h0, div_eq_mul_one_div (Y 0 0) 2]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) h0.le
  · ext i j
    have e3 : inBasis W (schurComplement Y) i j = ∑ a, ∑ b, (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ *
        (W : Matrix (Fin g) (Fin g) ℤ) b j - c i * c j / Y 0 0 := by
      simp only [inBasis_apply, schurComplement, of_apply, hc, Finset.sum_mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e3, schurComplement, of_apply, e0, e1, e1, e2]
    field_simp
    ring

theorem exists_hermiteReduced {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ U : GL (Fin g) ℤ, HermiteReduced (inBasis U Y) := by
  induction g with
  | zero => exact ⟨1, fun i => i.elim0, fun x => by simp⟩
  | succ g ih =>
    obtain ⟨U, hU⟩ := exists_minimal_basis h 0
    have hp := posDef_inBasis h U
    have h0 : 0 < inBasis U Y 0 0 := hp.diag_pos
    obtain ⟨W, hW⟩ := ih (posDef_schurComplement hp)
    obtain ⟨T, e0, e1, e2⟩ := exists_lift (isHermitian_iff_isSymm.1 hp.isHermitian) h0 W
    have hT := posDef_inBasis hp T
    refine ⟨U * T, ?_⟩
    rw [inBasis_mul]
    refine HermiteReduced.of_schurComplement (isHermitian_iff_isSymm.1 hT.isHermitian) hT.diag_pos (fun i => ?_)
      (fun i => e0 ▸ e1 i) (e2 ▸ hW)
    rw [e0, ← inBasis_mul]
    exact hU _ i

end ThetaBound
