/- Reading edition
Bounds absolute sums of scheme slice entries over a fixed row coordinate by the
exponential of a conditional entropy of entry magnitudes plus a polynomial type-counting
correction.
-/

module

public import P.Auxiliary.S.SchemeStabilizerSymmetriesPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MatrixConstruction2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : PathScheme BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

abbrev entryAbs (s : PathScheme BinaryIndex ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem row_fiber_sum_le_of_prod_bound {M : ℝ} (hMNonneg10 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, AdmissibleIndexWords s τ r i) →
      ∑ i ∈ U, ∏ k, entryAbs s (r k) (i k) ≤ M)
    (a : Fin n → SchemeAlphabet ρ κ I j) (W : Finset (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j))
    (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(typeModel s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h0 : ∃ x ∈ W, typeModel s I E j n τ x ≠ 0
  · obtain ⟨x₀, hx₀, h₀⟩ := h0
    obtain ⟨r, i₀, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero h₀
    rw [← sum_filter_ne_zero]
    refine (sum_le_sum_of_subset_of_nonneg
      (t := (univ.filter (AdmissibleIndexWords s τ r)).image (schemeAssignmentTuple s E r · ω)) ?_
      fun _ _ _ => abs_nonneg _).trans ?_
    · intro x hx
      obtain ⟨hxW, hAbsNe⟩ := mem_filter.1 hx
      obtain ⟨r', i, ω', ho, rfl⟩ := exists_admissible_of_apply_ne_zero (Rat.cast_ne_zero.1 (abs_ne_zero.1 hAbsNe))
      obtain ⟨rfl, rfl⟩ := row_assignment_eq_imp ((hW _ hxW).trans (hW _ hx₀).symm)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ho⟩)
    rw [sum_image fun i _ i' _ h => (column_assignment_eq_imp (congrFun h (.inl false))).1]
    refine (sum_congr rfl fun i hi => ?_).trans_le (hM r _ fun i hi => (mem_filter.1 hi).2)
    rw [(mem_filter.1 hi).2.slice_apply_eq_prod]
    push_cast
    exact abs_prod _ _
  · push_neg at h0
    rw [sum_eq_zero fun x hx => by simp [h0 x hx]]
    exact hMNonneg10

theorem exists_joint_type_row_fiber_bound (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), AdmissibleIndexWords s τ r₀ i₀ ∧ ∀ (a : Fin n → SchemeAlphabet ρ κ I j)
      (W : Finset (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(typeModel s I E j n τ x : ℝ)| ≤
        Real.exp (weightedConditionalEntropy (entryAbs s) n (jointMultiplicity r₀ i₀) +
          Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r, i, -, ho⟩ := exists_admissible_of_slice_ne_zero h
  obtain ⟨⟨r₀, i₀⟩, hm, hmax⟩ :=
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => AdmissibleIndexWords s τ p.1 p.2).exists_max_image
      (fun p => weightedConditionalEntropy (entryAbs s) n (jointMultiplicity p.1 p.2)) ⟨(r, i), mem_filter.2 ⟨mem_univ _, ho⟩⟩
  refine ⟨r₀, i₀, (mem_filter.1 hm).2, fun a W hW =>
    row_fiber_sum_le_of_prod_bound (by positivity) (fun r U hU => ?_) a W hW⟩
  refine (sum_le_of_joint_count_fiber_bound r U (fun i => ∏ k, entryAbs s (r k) (i k))
    (Real.exp_nonneg (weightedConditionalEntropy (entryAbs s) n (jointMultiplicity r₀ i₀))) fun i hi => ?_).trans_eq ?_
  · refine (sum_prod_le_exp_weighted_entropy (entryAbs s) hn r (jointMultiplicity r i) _ (fun i' hi' => (mem_filter.1 hi').2)
      fun i' hi' k => ?_).trans
      (Real.exp_le_exp.2 (hmax (r, i) (mem_filter.2 ⟨mem_univ _, hU i hi⟩)))
    exact abs_pos.2 (by exact_mod_cast (hU i' (mem_filter.1 hi').1).ne k)
  · rw [add_comm (weightedConditionalEntropy _ _ _), Real.exp_add, mul_comm (_ * _ : ℝ) (Real.log _), Real.exp_mul,
      Real.exp_log (by positivity)]
    norm_cast

end AuxiliaryTheory.PlanarValuation.MatrixConstruction2
