/- Reading edition
Bounds the radius and auxiliary energy of selection configurations built from copies of a
tensor, and compares their pairings with matrix pairs by convex interpolation in the
scaling parameter.
-/

module

public import P.Auxiliary.B.BreakpointConfigsAndProductUltrafiltersPart2
public import P.Auxiliary.L.LimitFormProductAndRowDominancePart2
import P.Auxiliary.S.SymmetricRowTensorComparisonPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open CoordinateSplitting2
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : Compatibility A) (n : ℕ)
  {δ h R : ℝ}

theorem insertion_radius_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (selectionConfig c n δ h).radius2 ≤ δ + h + c.radius2 := by
  have : 0 ≤ c.radius2 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun v => ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [selectionConfig, norm_vertical_of_nonneg hh]; linarith)
  · have : ‖c.d v‖ ≤ c.radius2 := le_ciSup (f := fun v => ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [selectionConfig, norm_vertical_of_nonneg hδ] at *; linarith

theorem insertion_pair_tensor_ne_zero (hc : ∃ ω, c.T ω ≠ 0) {u : Compatibility A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (pair2 s (selectionConfig c n δ h) u).T ≠ 0 :=
  sym_tensor_ne_zero n 0 0 hc hu

private theorem pi_mul_radius_log_le_seven (hR : c.radius2 ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ => norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

theorem insertion_value_le (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (selectionConfig c n δ h).basisPairingEval F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((pair2 (δ + h) (Compatibility.basis2 A) c).eval3 F + (δ + h) * Real.log (Fintype.card A)) := by
  have hu : ∃ ω, ((Compatibility.basis2 A).shift !₂[0, δ]).T ω ≠ 0 := exists_identity_tensor_ne_zero
  have h1 := WeightedTensor.value_shift F (diagonalPair 0 (selectionConfig c n δ h) _) (sym_tensor_ne_zero n 0 0 hc exists_identity_tensor_ne_zero) !₂[0, δ]
  have h2 := sym_value_le_of_move_index F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := sym_top_value_le F n (δ + h) hc hu
  rw [shift_diagonal_pair_eq_sym] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : EuclideanPlane) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, norm_vertical_of_nonneg hh] at h2
  rw [show diagonalPair (δ + h) (Compatibility.basis2 A) ((Compatibility.basis2 A).shift !₂[0, δ]) =
      (diagonalPair h (Compatibility.basis2 A) (Compatibility.basis2 A)).shift !₂[0, δ] from relabel_congr (diagonalPair h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [diagonalPair, contract2, Compatibility.basis2, Compatibility.shift, Sum.elim, add_comm]) rfl rfl,
    WeightedTensor.value_shift F _ (identity_diagonal_tensor_ne_zero h exists_identity_tensor_ne_zero), identity_diagonal_value F hh, ← pair_value_add_log_card] at h3
  unfold Compatibility.basisPairingEval
  linarith [pair_value_add_log_card F 0 (selectionConfig c n δ h) (Compatibility.basis2 A)]

open Classical in
theorem stacked_pair_le_insertion_pair (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.radius2 ≤ R) :
    (matrixPair (δ + h) (fun _ : Unit => Compatibility.stack fun _ : Fin (n + 1) => Compatibility.basis2 A)
        (fun i : Fin (n + 1) => Compatibility.stack fun p => if p = i then Compatibility.basis2 A else c)
        fun _ _ => 1).eval3 F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (pair2 δ (selectionConfig c n δ h) (Compatibility.basis2 A)).eval3 F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have h2 := sym_value_le_of_move_index F n (δ + h) !₂[0, δ] hc exists_identity_tensor_ne_zero 0
  rw [dist_zero_right, norm_vertical_of_nonneg hδ] at h2
  rw [pair_value_add_log_card, diagonal_pair_eq_sym]
  linarith [row_value_le_sym_value F n (δ + h) hc hR, pi_mul_radius_log_le_seven c n hR]

theorem insertion_scaled_pair_le (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.radius2 ≤ R) :
    (pair2 δ (selectionConfig c n δ h) (c.scale_transfer_props (h / (δ + h)))).eval3 F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) *
          ((n + 1) * ((pair2 (δ + h) (Compatibility.basis2 A) c).eval3 F + (δ + h) * Real.log (Fintype.card A)) +
            7 * R * Real.log (n + 1)) +
      δ / (δ + h) *
          (n * ((pair2 (δ + h) (Compatibility.basis2 A) c).eval3 F + (δ + h) * Real.log (Fintype.card A)) +
            ((pair2 (δ + h) (Compatibility.basis2 A) (c.scale_transfer_props 0)).eval3 F +
              (δ + h) * Real.log (Fintype.card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := sym_value_le_interpolation F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [pair_value_add_log_card, diagonal_pair_eq_sym]
  linarith [mul_le_mul_of_nonneg_left (pi_mul_radius_log_le_seven c n hR) hs,
    mul_le_mul_of_nonneg_left (sym_origin_value_le F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (sym_top_value_le F n (δ + h) hc (u := c.scale_transfer_props 0) hc) ht]

end AuxiliaryTheory.PlanarValuation
