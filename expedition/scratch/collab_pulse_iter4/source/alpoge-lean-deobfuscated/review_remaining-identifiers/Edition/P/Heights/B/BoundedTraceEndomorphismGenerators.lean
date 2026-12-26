/- Reading edition
Combines trace invariance and commutation identities with the supplied bounds to generate
integral matrices commuting with a complex structure by matrices of bounded trace pairing.
-/

import P.AdditionalResults.B.BoundedGeneratorsAndSymplecticForms
import P.AdditionalResults.T.TraceProjectionsOntoCentralizers
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights2.P.PeriodEndomorphisms
open Matrix TorsionPoints2 TorsionPoints2.P.BoundedGeneratorsAndForms
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2)
open Fintype (card)

theorem trace_pairing_invariant {ι : Type} [Fintype ι] {g g' b E F : Matrix ι ι ℤ} (h : g * F * gᵀ = F) (h' : g'ᵀ * E * g' = E) :
    (F * ((g' * b * g)ᵀ * E * (g' * b * g))).trace = (F * (bᵀ * E * b)).trace := by
  have : F * ((g' * b * g)ᵀ * E * (g' * b * g)) = F * gᵀ * (bᵀ * (g'ᵀ * E * g') * b) * g := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, h', trace_mul_cycle, ← Matrix.mul_assoc g, h]

theorem conj {A : Type} [Monoid A] {g g' b j j' : A} (e1 : g * j = j' * g) (e2 : g' * j' = j * g') (c : b * j' = j' * b) :
    g' * b * g * j = j * (g' * b * g) := by
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc g', c, ← mul_assoc, e2]
  simp only [mul_assoc]

theorem gen (sharedConsequence2 : kernelBoundTransfer) (minimalSpanBound : MinimalSubspaceSpanBound) (consequence_of_common_and_shared : SiegelProjectionStatement) (jointInput3 : ReducedFormGeneratorBound) (adj : IntegralAdjointsAndTraceNondegeneracy) (num : NumericalBounds) {h R : ℕ} {k : Siegel2.ThetaAndLieBounds.ComplexSubfield} {W : CoordinateFamily h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (valuation_condition_algebraic_iff : Over k W) (a : MatrixFamily h ℤ) (ha : intMatrixCast4 ℝ a * -hcLe2 W = -hcLe2 W * intMatrixCast4 ℝ a) :
    a ∈ AddSubgroup.closure {b : MatrixFamily h ℤ | intMatrixCast4 ℝ b * -hcLe2 W = -hcLe2 W * intMatrixCast4 ℝ b ∧
      (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)).trace ≤ scale2 99 R (Module.finrank ℚ k)} := by
  obtain ⟨γ, 𝔥, red, adm, toMatrix3⟩ := sharedConsequence2 h R k W sc fd valuation_condition_algebraic_iff
  obtain ⟨hScSpec, sc⟩ := sc
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have core : Core (Siegel2.act2 γ.1 W) _ := ⟨red, minimalSpanBound h R _ _ 𝔥 hScSpec hR adm toMatrix3⟩
  obtain ⟨hact, hFirstAct, -, hα⟩ := Siegel2.gram_bounds h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : intMatrixCast4 ℝ (γ⁻¹).1 * intMatrixCast4 ℝ γ.1 = 1 := by rw [← int_matrix_cast_mul, h1, P.CentralizerTraceProjections.intMatrixCast_one2]
  have hcx : hcLe2 (Siegel2.act2 γ.1 W) = intMatrixCast4 ℝ γ.1 * hcLe2 W * intMatrixCast4 ℝ (γ⁻¹).1 := by
    have := ((hα _ (hFirstAct γ).1).2 W valuation_condition_algebraic_iff.1).2.1
    rw [← hact] at this
    rw [this, P.CentralizerTraceProjections.to_real_of_integral_lift, Matrix.inv_eq_left_inv hgi]
  clear red adm toMatrix3 hact hFirstAct hα
  generalize Siegel2.act2 γ.1 W = τ at core hcx
  generalize Module.finrank ℚ k = d at core ⊢
  have e1 : intMatrixCast4 ℝ γ.1 * -hcLe2 W = -hcLe2 τ * intMatrixCast4 ℝ γ.1 := by
    rw [hcx, Matrix.neg_mul, Matrix.mul_assoc, hgi, Matrix.mul_one, Matrix.mul_neg]
  have e2 : intMatrixCast4 ℝ (γ⁻¹).1 * -hcLe2 τ = -hcLe2 W * intMatrixCast4 ℝ (γ⁻¹).1 := by
    rw [hcx, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.neg_mul]
  have m := core.1.1
  have c2 : card (SymplecticIndex h) = h + h := by simp
  have o : intMatrixCast4 ℝ (1 : MatrixFamily h ℤ) * -hcLe2 τ = -hcLe2 τ * intMatrixCast4 ℝ (1 : MatrixFamily h ℤ) := by rw [P.CentralizerTraceProjections.intMatrixCast_one2, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (consequence_of_common_and_shared (SymplecticIndex h) h R _ τ (-hcLe2 τ) hScSpec hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ m).2 core
  have hNPos : (0 : ℝ) < Siegel2.N.reduce2 h := Nat.cast_pos.2 (Siegel2.N.siegelConstant_pos h)
  obtain ⟨c', hcBound, c0, hcSpec⟩ := Siegel2.explicit_reduced_metric_bounds h (1 / Siegel2.N.reduce2 h) (one_div_pos.2 hNPos) R hScSpec (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have hTauCore := (hcSpec τ core.1).1
  rw [← neg_structure_mul_neg_form m] at hTauCore
  have toMatrix3 := jointInput3 (SymplecticIndex h) (GrowthBounds.E 2 R) N c' _ _ _ (hScSpec.E 2) (GrowthBounds.le_E_of_le 2 (by omega)) c0 hcBound hTauCore
    (adj Unit (SymplecticIndex h) (.ofComplexStructure (-hcLe2 τ)) 1 _ ⊥ (neg_symplectic_form_compatible m)).1 pr
  have hTensorLe : scale2 12 (GrowthBounds.E 2 R) N ≤ scale2 19 R d := by
    rw [scale2, GrowthBounds.E_comp]
    exact num.1 14 18 19 R N d hScSpec (by omega) (by omega) (hN.trans (num.1 4 17 18 R _ d hScSpec (by omega) (by omega)
      (num.1 9 16 17 R _ d hScSpec (by omega) (by omega) le_rfl)))
  have hTensorAux := scale_le_level_bound 19 R d
  have hTensorPowLe : scale2 19 R d ^ 7 ≤ scale2 99 R d := ((num.2.1 0 R _ hScSpec).2.2 7 (le_trans (by norm_num) hScSpec)).2.1.trans
    (num.1 1 19 99 R _ d hScSpec (by omega) (by omega) le_rfl)
  generalize scale2 19 R d = Y at hTensorLe hTensorAux hTensorPowLe
  generalize scale2 99 R d = Z at hTensorPowLe ⊢
  generalize scale2 12 (GrowthBounds.E 2 R) N = X at hTensorLe toMatrix3
  have hOneLeY : 1 ≤ Y := le_trans (by norm_num) (le_trans hScSpec hTensorAux)
  have hCardLe : card (SymplecticIndex h) ≤ Y := by omega
  have hConjAux := toMatrix3 ((P.CentralizerTraceProjections.mem_end_iff_commute (.ofComplexStructure (-hcLe2 τ)) (γ.1 * a * (γ⁻¹).1)).2 (by rw [int_matrix_cast_mul, int_matrix_cast_mul]; exact conj e2 e1 ha))
  have hConjEq : a = (γ⁻¹).1 * (γ.1 * a * (γ⁻¹).1) * γ.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [hConjEq]
  clear hConjEq
  generalize γ.1 * a * (γ⁻¹).1 = x at hConjAux
  induction hConjAux using AddSubgroup.closure_induction with
  | mem b hb =>
    refine AddSubgroup.subset_closure ⟨by rw [int_matrix_cast_mul, int_matrix_cast_mul]; exact conj e1 e2 hb.1.1, ?_⟩
    rw [trace_pairing_invariant (SymplecticGroup.mem_iff.1 γ.2) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 (γ⁻¹).2])]
    have hbBound : ∀ i l, |b i l| ≤ Y := fun i l => (hb.2 i l).trans (Nat.cast_le.2 hTensorLe)
    have hTransposeBound := abs_triple_product_le_pow_five (p := bᵀ) (fun i l => hbBound l i) (fun i l => (abs_neg_symplectic_entry_le_one i l).trans (Nat.one_le_cast.2 hOneLeY)) hbBound hCardLe
    have hSieveBound := abs_mul_entry_le (p := J (Fin h) ℤ) (A := 1) (fun i l => by simpa using abs_neg_symplectic_entry_le_one i l) hTransposeBound hCardLe
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans (hSieveBound i i)).trans ?_
    have : card (SymplecticIndex h) * (Y * (1 * Y ^ 5)) ≤ Z := (Nat.mul_le_mul_right _ hCardLe).trans ((show _ = Y ^ 7 by ring).trans_le hTensorPowLe)
    rw [nsmul_eq_mul, Finset.card_univ]
    exact_mod_cast this
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx

end CanonicalHeights2.P.PeriodEndomorphisms
