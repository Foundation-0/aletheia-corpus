/- Reading edition
Computes the symmetrization of a period matrix extended by a vector z and corner entry w
as an explicit block matrix, then derives the corresponding quadratic form expansion.
-/

import P.AdditionalResults.P.PeriodPointCoordinateEstimates
import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ZilberPink3.C.BoundedResidueBasisDegree
open Siegel2 GrowthBounds GrowthBounds.GraphParametrization Matrix Complex Finset
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords)
variable {g : ℕ}

theorem sym_coords_of_is_symm {p : CoordinateFamily g} (h : p.IsSymm) : sym (upperTriangularCoords p) = p := Matrix.ext fun i j =>
  (le_total i j).elim (fun l => sym_norm_le _ l) fun l => (sym_symm _ i j).trans ((sym_norm_le _ l).trans (h.apply i j))

theorem sym_extend_eq_blocks (τ : Point3 g) (z : Fin g → ℂ) (w : ℂ) : sym (ignoreExtra τ z w) = of fun i j =>
    Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i :=
  sym_coords_of_is_symm (IsSymm.ext fun i j => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact sym_symm _ _ _)

theorem exists_int_lift_of_reduction : BoundedResidueBasisDegree := by
  intro g τ z w α
  have e : sym (ignoreExtra τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (ignoreExtra τ z w) i.castSucc (Fin.last g) = z i ∧
      sym (ignoreExtra τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (ignoreExtra τ z w) i.castSucc j.castSucc = sym τ i j := by
    simp only [sym_extend_eq_blocks, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, implies_true, and_self]
  refine ⟨e, ?_⟩
  rintro ⟨-, s2, ν, d, a1, a2, a3, hTIterate, hVPrimeIterate, hSymEq, a7⟩ h1 h2 h3 h4 h5
  have u : UnitTriangular ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have hImEntries : ∀ i j, (sym τ i j).im = weightedGramEntry ν d i j := fun i j => (congrFun₂ a7 i j).trans (transpose_diag_mul_apply_eq_gramForm ν d i j)
  have hImMapEq : (sym τ).map im = of (weightedGramEntry ν d) := Matrix.ext hImEntries
  have hGNonneg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hAlphaAbsLe : ∀ i, |α i| ≤ 1 := fun i => by nlinarith [h3 i, abs_nonneg (α i)]
  have q : α ⬝ᵥ of (weightedGramEntry ν d) *ᵥ α ≤ ∑ i, ∑ j, |coordFunction τ i j| := by
    simp only [dotProduct, mulVec, of_apply, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, coordFunction, hImEntries]
    exact (mul_le_of_le_one_left (by positivity) (hAlphaAbsLe i)).trans (mul_le_of_le_one_right (abs_nonneg _) (hAlphaAbsLe j))
  have S0 : 0 ≤ ∑ i, ∑ j, |coordFunction τ i j| := by positivity
  have hDiagLeSum : ∀ i, d i ≤ ∑ i, ∑ j, |coordFunction τ i j| := fun i => (diag_le_gramForm u hTIterate i).trans ((hImEntries i i).ge.trans ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |coordFunction τ i j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun i => ∑ j, |coordFunction τ i j|) (fun _ _ => by positivity) (mem_univ i)))))
  have c : ∀ i, (z i).im = ∑ k, d k * ν k i * ∑ j, ν k j * α j := fun i => by
    rw [show (z i).im = _ from congrFun h4 i, hImMapEq]
    simp only [mulVec, dotProduct, of_apply, weightedGramEntry, sum_mul, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_assoc _ _ _)
  replace q := (quadForm_eq_sum_squares (ν := ν) (d := d) α).ge.trans q
  refine ⟨IsSymm.ext fun i j => sym_symm _ _ _, fun i j => ?_,
    of fun i j => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases (∑ j, ν i j * α j) (ν i) j) i,
    fun i => Fin.lastCases (w.im - ∑ k, d k * (∑ j, ν k j * α j) ^ 2) d i, fun i => ?_, fun i j l => ?_, fun i j l => ?_,
    fun i => ?_, fun i j l => ?_, fun i l => ?_, Matrix.ext fun i j => ?_⟩
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [e.1, e.2]
    exacts [h2, h1 _, h1 _, s2 _ _]
  · induction i using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, a1]
  · induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [absurd l (lt_irrefl _), absurd l (Fin.le_last _).not_gt, a2 _ _ l]
  · induction i using Fin.lastCases with
    | last => exact absurd l (Fin.le_last _).not_gt
    | cast i =>
    induction j using Fin.lastCases <;> simp only [of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    · refine (abs_sum_le_card_mul3 univ (η := 3 / 4 / (g + 1)) (by positivity) fun k _ => (abs_mul _ _).trans_le
        ((mul_le_of_le_one_left (abs_nonneg _) (u.le _ _)).trans ((le_div_iff₀' (by positivity)).2 (h3 k)))).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    · exact a3 _ _ l
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, hTIterate _]
  · induction i using Fin.lastCases with
    | last => exact absurd j.2 (by rw [← l, Fin.val_last]; exact lt_irrefl _)
    | cast i =>
    induction j using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith [hDiagLeSum i], hVPrimeIterate _ _ l]
  · induction i using Fin.lastCases <;> simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    exacts [by linarith, hSymEq _ l]
  · refine (map_apply ..).trans (Eq.trans ?_ ((transpose_diag_mul_apply_eq_gramForm _ _ i j).trans (Fin.sum_univ_castSucc _)).symm)
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [e.1, e.2, of_apply, Fin.lastCases_last, Fin.lastCases_castSucc, mul_one, mul_zero, zero_mul, add_zero]
    · simp only [sq, mul_assoc, add_sub_cancel]
    · exact (c _).trans (sum_congr rfl fun _ _ => mul_right_comm _ _ _)
    · exact c _
    · exact hImEntries _ _

end ZilberPink3.C.BoundedResidueBasisDegree
