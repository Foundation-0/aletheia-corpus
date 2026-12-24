/- Reading edition
Relates arithmetic subgroup membership to rational and local congruence conditions, bounds
denominators, and counts matrices modulo N to control reductions of rational matrices.
-/

import P.PureShimura.P.PadicCongruenceNeighborhoods

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.AdelicCongruence
open Matrix L
open Transfer4 (Lower2 queryKey)
open W (reindexRat isIrreducibleDatum)
variable {D : Datum2} {M N : ℕ}
section
variable {δ w : FiniteGrowthAlgebra D.n} (g : DominatesLogIterates D M δ w) {q q' : FiniteGrowthAlgebra D.n}
theorem congruence_le_local_compact (l : pairConsistencyIndicator) : levelCongruenceSubgroup D M l ≤ g.K' l := by rw [levelCongruenceSubgroup, norm_natCast_eq_inv_pow g.pos.2.1]; exact (g.lo l).level2.2.2.1
theorem local_translate_bounded (l : pairConsistencyIndicator) : Control (padicVal l) ‖(M : ℚ_[l])‖⁻¹ (g.t l) := by rw [norm_natCast_eq_inv_pow g.pos.2.1, inv_inv]; exact (g.lo l).level2.2.2.2.2
theorem mem_image_iff_local_conditions : q ∈ g.Γ.map std_properties ↔ q ∈ Q D ∧ ∀ l : pairConsistencyIndicator, shiftedCoordEval l q ∈ g.K' l := by
  refine ⟨?_, fun ⟨a, b⟩ => ?_⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨((mem_principalCongruence_iff2 three_pos dvd_rfl).1 ⟨γ, h.1, rfl⟩).1, Subgroup.mem_iInf.1 h.2⟩
  · obtain ⟨γ, h, rfl⟩ := (mem_principalCongruence_iff2 three_pos dvd_rfl).2 ⟨a, fun l => (g.lo l).level2.1 (b l)⟩
    exact ⟨γ, ⟨h, Subgroup.mem_iInf.2 b⟩, rfl⟩
theorem grading_rep : GeometricPointStabilizers.GradingRep D g.Γ M := ⟨g.pos.2.1, g.pos.2.2.1, fun γ h => by
  obtain ⟨a, b⟩ := (mem_principalCongruence_iff2 g.pos.2.1 g.pos.2.2.1).1 ⟨γ, h, rfl⟩
  exact ⟨Subgroup.closure_mono (fun _ h => by exact ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 g.pos.2.2.1).trans (h.2 i j)⟩) h,
    Subgroup.mem_iInf.2 fun l => congruence_le_local_compact g l (b l)⟩, inf_le_left⟩
theorem denominator_bound_of_mem (h : q ∈ g.CellAssignment) : Lower2 M q.1 := (intMatrix_denom_iff g.pos.2.1).1 fun l => by
  obtain ⟨k, a, b⟩ := h.2 l
  simpa [mul_assoc] using coeff_degree_bound_mul (coeff_degree_bound_mul (bounded_of_mem_congruence ((g.lo l).level2.2.1 a)) (local_translate_bounded g l) one_pos.le (by positivity)) (bounded_of_mem_congruence ((g.lo l).level2.1 b))
    (by positivity) one_pos.le
end
def weightLevelSet (M N : ℕ) (q : FiniteGrowthAlgebra D.n) : SquareMatrix D.n (ZMod N) := fun i j => ((M * q.1 i j : ℚ).num : ZMod N)
theorem quotient_mem_congruence_of_level_eq {q q' : FiniteGrowthAlgebra D.n} (a : q ∈ Q D) (a' : q' ∈ Q D) (b : Lower2 M q.1) (b' : Lower2 M q'.1) {N' : ℕ} (d : N * M ^ 2 ∣ N')
    (e : weightLevelSet M N' q' = weightLevelSet M N' q) (l : pairConsistencyIndicator) : shiftedCoordEval l (q'⁻¹ * q) ∈ levelCongruenceSubgroup D N l := by
  have t : ∀ {q q' : FiniteGrowthAlgebra D.n}, Lower2 M q.1 → Lower2 M q'.1 → weightLevelSet M N' q' = weightLevelSet M N' q →
      RationalPeriodMap (padicVal l) ‖(N : ℚ_[l])‖ ((shiftedCoordEval l (q'⁻¹ * q)).1 - 1) := fun {q q'} b b' e => by
    have o := norm_natCast_pos (p := l) b.1
    have := ((intMatrix_denom_iff b.1).2 b' l).2.mul (s := ‖(N : ℚ_[l])‖ * ‖(M : ℚ_[l])‖) (B := (shiftedCoordEval l q).1 - (shiftedCoordEval l q').1) (fun i j => ?_)
      (by positivity) (by positivity)
    · rw [mul_sub, Units.inv_mul] at this
      rw [map_mul, map_inv]
      exact entry_bound_mono this (le_of_eq (by field_simp))
    obtain ⟨-, -, A, -, p, -⟩ := b
    obtain ⟨-, -, A', -, p', -⟩ := b'
    replace p : (A i j : ℚ) = M * q.1 i j := congrFun₂ p i j
    replace p' : (A' i j : ℚ) = M * q'.1 i j := congrFun₂ p' i j
    have e := congrFun₂ e i j
    rw [weightLevelSet, weightLevelSet, ← p, ← p', Rat.num_intCast, Rat.num_intCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨c, e⟩ := (Int.natCast_dvd_natCast.2 d).trans e
    have : (M : ℚ_[l]) * ((q.1 i j : ℚ_[l]) - q'.1 i j) = M * (N * M * c) := by
      have : (M : ℚ) * (q.1 i j - q'.1 i j) = M * (N * M * c) := by rw [mul_sub, ← p, ← p', ← Int.cast_sub, e]; push_cast; ring
      exact_mod_cast this
    change ‖(q.1 i j : ℚ_[l]) - q'.1 i j‖ ≤ _
    rw [mul_left_cancel₀ (norm_pos_iff.1 o) this, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)
  refine model_dimension_formula (norm_nonneg _) (norm_natCast_le_one7 _) (local_image_mem_aut (mul_mem (inv_mem a') a) l) (t b b' e) ?_
  rw [← map_inv, _root_.mul_inv_rev, inv_inv]
  exact entry_bound_one_of_near_one (t b' b e.symm) (norm_natCast_le_one7 _)
theorem card_matrix_zmod2 [NeZero N] : Fintype.card (SquareMatrix D.n (ZMod N)) = N ^ D.n ^ 2 :=
  (Fintype.card_congr of.symm).trans (by simp [← pow_mul, sq])
theorem exists_finset_section_image {α β : Type} [Fintype β] (S : Set α) (f : α → β) : ∃ R : Finset α, ↑R ⊆ S ∧ R.card ≤ Fintype.card β ∧
    ∀ a ∈ S, ∃ b ∈ R, f b = f a := by
  classical
  obtain ⟨R, a, b, c⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f) S (f '' S).toFinset (by simp [Set.SurjOn])
  exact ⟨R, a, Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) b, fun x m =>
    Finset.mem_image.1 (c ▸ Set.mem_toFinset.2 ⟨x, m, rfl⟩)⟩
theorem local_spec_transfer (auxiliary_bound_of_function_estimate : LocalIntegrality2) : cellCountingStatement := fun D M δ w g => by
  classical
  have m := g.pos.2.1
  have : NeZero (M ^ 3) := ⟨by positivity⟩
  have ce : ∀ q ∈ g.CellAssignment, ∀ q' ∈ g.CellAssignment, weightLevelSet M (M ^ 3) q' = weightLevelSet M (M ^ 3) q → ∀ l : pairConsistencyIndicator, shiftedCoordEval l (q'⁻¹ * q) ∈ g.K' l := fun q a q' a' e l =>
    congruence_le_local_compact g l (quotient_mem_congruence_of_level_eq a.1 a'.1 (denominator_bound_of_mem g a) (denominator_bound_of_mem g a') (dvd_of_eq (by ring)) e l)
  obtain ⟨R, r1, r2, hRSpec⟩ := exists_finset_section_image g.CellAssignment (weightLevelSet M (M ^ 3))
  obtain ⟨q₀, hQ0Bounds, hQ0Spec⟩ := g.q0
  choose 𝒮 s1 s2 using fun l => (g.lo l).sp
  have ex : ∀ k : ∀ l : g.T, 𝒮 l, ∃ q ∈ g.CellAssignment, ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * shiftedCoordEval l.1 q ∈ g.K' l := fun k => by
    choose u u1 hLeMul3 using fun l : g.T => (s2 l _ (k l).2).2.1
    obtain ⟨q, hPredsDefinable, hScalarsFormula⟩ := auxiliary_bound_of_function_estimate D g.pos.1 g.T (fun l => if h : l ∈ g.T then (u ⟨l, h⟩)⁻¹ else 1) (M * M ^ 2) (by positivity)
      (fun l h => by rw [dite_eq_left h]; exact inv_mem (u1 ⟨l, h⟩)) fun l h => dite_eq_right h
    have t := fun l => mul_mem (congruence_le_local_compact g l (conj_mem_congruence_of_denominator m (g.lo l).level2.2.2.2.1 (local_translate_bounded g l) (hScalarsFormula l))) (hQ0Spec l)
    have t' : ∀ l : g.T, ((k l).1 * g.t l)⁻¹ * shiftedCoordEval l.1 (q * q₀) ∈ g.K' l := fun l => by
      convert mul_mem (inv_mem (hLeMul3 l)) (t l) using 1
      rw [dite_eq_left l.2, map_mul]; group
    refine ⟨_, ⟨mul_mem hPredsDefinable hQ0Bounds, fun l => ?_⟩, t'⟩
    by_cases h : l ∈ g.T
    · exact ⟨_, (s2 l _ (k ⟨l, h⟩).2).1, t' ⟨l, h⟩⟩
    · refine ⟨1, one_mem _, ?_⟩
      convert t l using 1
      rw [dite_eq_right h, map_mul]; group
  choose f f1 f2 using ex
  have sp : ∀ k k', (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧ (shiftedCoordEval l (f k'))⁻¹ * d * shiftedCoordEval l (f k) ∈ ProductExpansionNormBounds D.L l) → k = k' :=
    fun k k' h => funext fun l => Subtype.ext <| by
      obtain ⟨d, a, b, c⟩ := h l l.2
      refine (s2 l _ (k l).2).2.2 _ (k' l).2 d a b ?_
      convert mul_mem (mul_mem ((g.lo l).level2.1 (f2 k' l)) c) (inv_mem ((g.lo l).level2.1 (f2 k l))) using 1
      group
  have hInjective : Function.Injective (weightLevelSet M (M ^ 3) ∘ f) := fun k k' e => sp k k' fun l _ => ⟨1, one_mem _, one_mul _, by
    rw [mul_one, ← map_inv, ← map_mul]; exact (g.lo l).level2.1 (ce _ (f1 k) _ (f1 k') e.symm l)⟩
  have hImageSubset : ↑(Finset.univ.image f) ⊆ g.CellAssignment := fun q a => by obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 a; exact f1 k
  refine ⟨grading_rep g, fun _ => denominator_bound_of_mem g, R ∪ Finset.univ.image f, _, Finset.subset_union_right, ?_, ?_, fun q a => ?_, ⟨hImageSubset, ?_⟩, ?_⟩
  · rw [Finset.coe_union]; exact Set.union_subset r1 hImageSubset
  · rw [two_mul, pow_mul, ← card_matrix_zmod2]
    exact (Finset.card_union_le _ _).trans (add_le_add r2 (Finset.card_image_le.trans (Fintype.card_le_of_injective _ hInjective)))
  · obtain ⟨q', b, e⟩ := hRSpec q a
    exact ⟨q', Finset.mem_union_left _ b, (mem_image_iff_local_conditions g).2 ⟨mul_mem (inv_mem (r1 b).1) a.1, ce q a q' (r1 b) e⟩⟩
  · simp only [Finset.forall_mem_image]
    exact fun k _ k' _ h => congrArg f (sp k k' h)
  · rw [Finset.card_image_of_injective _ hInjective.of_comp, Finset.card_univ, Fintype.card_pi, ← g.T.prod_coe_sort]
    exact Finset.prod_congr rfl fun l _ => (Fintype.card_coe _).trans (s1 l)
end PureShimura2.PadicLevelBounds.AdelicCongruence
