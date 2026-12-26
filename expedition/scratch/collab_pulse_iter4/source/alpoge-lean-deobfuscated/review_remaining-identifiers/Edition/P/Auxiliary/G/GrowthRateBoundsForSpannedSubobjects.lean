/- Reading edition
Collects growth rate inequalities for closed subobjects of a lattice theory, comparing
shift overlaps, saturation hulls and spans of mapped vectors with sums of individual
growth rates and coordinate counts.
-/

module
public import P.Auxiliary.B.BlockExpressionsAndClosedLattices
public import P.Auxiliary.N.NormalizedStepDimensionIntegral
import P.Auxiliary.L.LatticeGrowthRateViaShifts
import P.Auxiliary.B.BoundedSpanGrowthEstimates

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GaussianTail
open Closed2 SubmoduleModel.Sub

variable {T : Closed2} {ρ κ : Type} [Fintype ρ] [Fintype κ] {S S' : T.Sub ρ}

theorem base_mem_closed : T.o ∈ T.C Unit := Closed2.pow_unit T.o ▸ Closed2.base_pow_mem_closed

omit [Fintype ρ] in
theorem rightInvertible_of_basis_columns [DecidableEq ρ] {v : Matrix ρ κ ℤ} (h : HasStandardBasisColumns v) : IsRightInvertible v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hc j' j]
  split_ifs <;> simp_all

theorem tensorPow_mapVector (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (hU : U ∈ T.C Unit) :
    T.scale2 t (U.mapVector v) = (T.scale2 t U).mapVector v :=
  Closed2.shift_map t (Matrix.of fun i _ => v i) hU

theorem saturate_mono (hS : S ∈ T.C ρ) (hS' : S' ∈ T.C ρ) (ho : S' ≤ T.o.pow ρ) (le : S ≤ S') : T.hom_isSaturated S ≤ T.hom_isSaturated S' :=
  Closed2.saturation_le_of_le_saturated hS (Closed2.saturation_and_growth_limit hS' ho).1 (le.trans (Closed2.saturation_and_growth_limit hS' ho).2.1)

theorem saturate_eq_self (h : T.isIntegralSaturated S) : T.hom_isSaturated S = S :=
  le_antisymm (Closed2.saturation_le_of_le_saturated h.1 h le_rfl) (Closed2.saturation_and_growth_limit h.1 h.2.1).2.1

theorem shiftOverlap_div_le_growthRate (hS : S ∈ T.C ρ) (ho : S ≤ T.o.pow ρ) {φ : ℝ} (hφ : 0 < φ) :
    T.shiftOverlap S φ / φ ≤ T.growthRate (T.hom_isSaturated S) :=
  ge_of_tendsto (Closed2.saturation_and_growth_limit hS ho).2.2 (Filter.eventually_atTop.2 ⟨φ, fun _ hψ =>
    Valuation3.shiftOverlap_div_monotoneOn hS ho hφ (hφ.trans_le hψ) hψ⟩)

theorem growthRate_le_card (ho : S ≤ T.o.pow ρ) : T.growthRate S ≤ Fintype.card ρ := by
  have h := RelShift.rel_shift_unit_le ho (φ := 1) zero_le_one
  rw [one_mul] at h
  exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) h

variable {v : Matrix ρ κ ℤ} {U : κ → T.Sub Unit} (hU : ∀ i, T.isIntegralSaturated (U i))
include hU

theorem span_le_origin_pow : columnImageSpan v U ≤ T.o.pow ρ :=
  Valuation3.matrix_span_le_pow v fun i => Closed2.pow_unit T.o ▸ (hU i).2.1

theorem growthRate_saturate_span_le_sum : T.growthRate (T.hom_isSaturated (columnImageSpan v U)) ≤ ∑ i, T.growthRate (U i) := by
  have h := Valuation3.growth_columnSpan_sub_le_sum_sub v hU (fun _ => (Closed2.saturated_bot_growth_rate (T := T)).1) fun _ => bot_le
  have hb : columnImageSpan v (fun _ : κ => (⊥ : T.Sub Unit)) = ⊥ := by simp [SubmoduleModel.Sub.columnImageSpan, SubmoduleModel.Sub.mapVector]
  rw [hb, saturate_eq_self Closed2.saturated_bot_growth_rate.1] at h
  simpa [(Closed2.saturated_bot_growth_rate (T := T) (ι := ρ)).2, (Closed2.saturated_bot_growth_rate (T := T) (ι := Unit)).2] using h

theorem sum_growthRate_le_shiftOverlap [DecidableEq ρ] {c : ρ → κ} (hc : ∀ j j', v j' (c j) = if j' = j then 1 else 0) {φ : ℝ}
    (hφ : 0 < φ) : ∑ j, T.growthRate (U (c j)) ≤ T.shiftOverlap (columnImageSpan v U) φ / φ := by
  let e := Equiv.uniqueProd ρ Unit
  have hD : (SubmoduleModel.Sub.stack fun j => U (c j)).comap2 (selectionMatrix ℤ e) ≤ columnImageSpan v U := by
    intro x hx
    rw [SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2] at hx
    have hx' : x = ∑ j, fun i => v i (c j) • x j := by
      funext i; simp [Finset.sum_apply, hc]
    rw [hx']
    exact Submodule.sum_mem _ fun j _ => Valuation3.mapVector_le_columnSpan v U (c j) (SubmoduleModel.Sub.mem_vectorImage.2 ⟨x j, hx j, by
      funext i; exact (int_smul_eq_zsmul _ _ _).symm⟩)
  have hTensorPowEq : T.scale2 φ (T.o.pow ρ) = (SubmoduleModel.Sub.stack fun _ : ρ => T.scale2 φ (T.o.pow Unit)).comap2 (selectionMatrix ℤ e) := by
    rw [Closed2.shift_pow φ base_mem_closed, Closed2.pow_unit]
    exact SubmoduleModel.Sub.ext fun x => by rw [SubmoduleModel.Sub.mem_step_iff_fixed, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_pi2]; rfl
  have h₁ : selectionMatrix ℤ e * selectionMatrix ℤ e.symm = 1 := by rw [selection_mul_selection, Equiv.symm_comp_self, selection_id]
  have h₂ : selectionMatrix ℤ e.symm * selectionMatrix ℤ e = 1 := by rw [selection_mul_selection, Equiv.self_comp_symm, selection_id]
  have key : T.shiftOverlap ((SubmoduleModel.Sub.stack fun j => U (c j)).comap2 (selectionMatrix ℤ e)) φ = ∑ j, T.shiftOverlap (U (c j)) φ := by
    unfold Closed2.shiftOverlap
    rw [hTensorPowEq, ← SubmoduleModel.Sub.map_eq_comap_of_inverse h₂ h₁, ← SubmoduleModel.Sub.map_eq_comap_of_inverse h₂ h₁, MeasuredSystem.rel_map_eq _ h₁, MeasuredSystem.rel_stack,
      ENNReal.toReal_sum fun j _ => RelShift.rel_tensor_pow_ne_top (hU (c j)).2.1 hφ.le]
  have hell : ∀ j, T.shiftOverlap (U (c j)) φ = φ * T.growthRate (U (c j)) := fun j =>
    (Closed2.saturated_iff_growth_eq_mul (hU (c j)).1 (hU (c j)).2.1).1 (hU (c j)) φ hφ.le
  calc ∑ j, T.growthRate (U (c j)) = T.shiftOverlap ((SubmoduleModel.Sub.stack fun j => U (c j)).comap2 (selectionMatrix ℤ e)) φ / φ := by
        rw [key, Finset.sum_congr rfl fun j _ => hell j, ← Finset.mul_sum, mul_div_cancel_left₀ _ hφ.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (Valuation3.shiftOverlap_mono (span_le_origin_pow hU) hD φ) hφ.le

omit hU in
theorem mapVector_le_of_closedLUB {A : ℝ → T.Sub Unit} (hA : ∀ b, A b ∈ T.C Unit) {U : T.Sub Unit}
    (h : T.isClosedLUB (Set.range fun b => T.scale2 (-b) (A b)) U) (w : ρ → ℤ) (hS : S ∈ T.C ρ)
    (le : ∀ b, T.scale2 (-b) ((A b).mapVector w) ≤ S) : U.mapVector w ≤ S := by
  obtain ⟨hFamilyAux, hInd, hFResult⟩ := h
  have hB := T.inf_comap (Matrix.of fun i (_ : Unit) => w i) U hFamilyAux S hS
  refine SubmoduleModel.Sub.map_le_iff_le_comap2.2 ((hFResult _ hB ?_).trans inf_le_right)
  rintro _ ⟨b, rfl⟩
  refine le_inf (hInd _ ⟨b, rfl⟩) (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_)
  rw [← Closed2.shift_map (-b) _ (hA b)]
  exact le b

end AuxiliaryTheory.GaussianTail
