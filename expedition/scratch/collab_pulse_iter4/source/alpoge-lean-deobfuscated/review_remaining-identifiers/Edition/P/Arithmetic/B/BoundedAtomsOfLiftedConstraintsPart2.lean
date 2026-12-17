/- Reading edition
Uses coordinate counts and cubic coefficient bounds to verify boundedness and support for
fixed scaling expressions and both Boolean lifts of constraints.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

noncomputable section
namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open scoped NNReal

namespace LiftedAtomBounds

variable {T : ArithmeticCore.RuleSystem} {s : InfiniteDepthScaling} {m : ℕ}

theorem nnreal_half_le_one : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem single_one_apply_le_one (β β' : G.SignedDigitExpansion T.dep) : (Pi.single β (1 : ℝ≥0) : G.SignedDigitExpansion T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hNonzero
  · simp
  · simp [hNonzero]

theorem exists_representative_of_blocks (h : T.WellFormed) (l : T.ι) : ∃ β : G.SignedDigitExpansion T.dep, G.SignedDigitExpansion.slot β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem card_signed_digit_expansion_le (h : T.WellFormed) : Fintype.card (G.SignedDigitExpansion T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.SignedDigitExpansion T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.SignedDigitExpansion T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem restricted_coord_count_le_sq (h : T.WellFormed) (U : Finset T.ι) : G.coordinateCountOverSlots T.dep U ≤ T.k ^ 2 := by
  unfold G.coordinateCountOverSlots
  exact (Finset.card_le_univ _).trans (card_signed_digit_expansion_le h)

theorem one_le_height (h : satisfiesStageHypotheses T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem cast_le_cube_of_stage_hypotheses (h : satisfiesStageHypotheses T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := one_le_height h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem abs_scale_A_le_two_mul_cube (h : satisfiesStageHypotheses T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_height h
  have h3 := cast_le_cube_of_stage_hypotheses h
  have hA := h.A
  have hAPos7 := s.A_pos
  rw [abs_le]; constructor <;> linarith

theorem abs_A_add_eps_mul_N_le_two_mul_cube (h : satisfiesStageHypotheses T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_height h
  have h3 := cast_le_cube_of_stage_hypotheses h
  have hA := h.A
  have hAPos7 := s.A_pos
  have hEpsMulLe : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.N_pos.le
  have hN := h.N
  have hEpsNPos : 0 < s.ε * s.N := mul_pos s.ε_pos s.N_pos
  rw [abs_le]; constructor <;> linarith

theorem abs_gamma_mul_N_le_two_mul_cube (h : satisfiesStageHypotheses T s m) {γ : ℝ} (hGammaNonneg21 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_height h
  have h3 := cast_le_cube_of_stage_hypotheses h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hGammaNonneg21 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hGammaNonneg21 s.N_pos.le
  rw [abs_le]; constructor <;> linarith

theorem abs_count_mul_A_sub_theta_mul_N_le (h : satisfiesStageHypotheses T s m) (U : Finset T.ι) {θ : ℝ} (hThetaNonneg21 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.coordinateCountOverSlots T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le_height h
  have h3 := cast_le_cube_of_stage_hypotheses h
  have hnb : (G.coordinateCountOverSlots T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.coordinateCountOverSlots T.dep U ≤ m ^ 2 := (restricted_coord_count_le_sq h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hAPos7 := s.A_pos
  have hCardMulLe : (G.coordinateCountOverSlots T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hAPos7.le (sq_nonneg _)
  have hCubeEq : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hDepNonneg : 0 ≤ (G.coordinateCountOverSlots T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hAPos7.le
  have hThetaMulLe : θ * s.N ≤ θ := mul_le_of_le_one_right hThetaNonneg21 h.N
  have hThetaNNonneg : 0 ≤ θ * s.N := mul_nonneg hThetaNonneg21 s.N_pos.le
  rw [abs_le]; constructor <;> linarith

theorem volume_withinBounds (h : satisfiesStageHypotheses T s m) (β : G.SignedDigitExpansion T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    FieldInequalityAt.withinBounds T m (G.InfiniteDepthScaling.volume3 (V := CoordinateFamily T) T.dep β α) ∧ FieldInequalityAt.GenericFiberDistBound T (G.InfiniteDepthScaling.volume3 (V := CoordinateFamily T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold FieldInequalityAt.withinBounds
  refine ⟨fun β' => ⟨single_one_apply_le_one β β', single_one_apply_le_one β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.SignedDigitExpansion T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact nnreal_half_le_one

theorem single_withinBounds_and_fixed (h : satisfiesStageHypotheses T s m) (β : G.SignedDigitExpansion T.dep) :
    FieldInequalityAt.withinBounds T m (⟨0, 0, Pi.single β 1, 0⟩ : FieldInequalityAt T) ∧ FieldInequalityAt.GenericFiberDistBound T (⟨0, 0, Pi.single β 1, 0⟩ : FieldInequalityAt T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold FieldInequalityAt.withinBounds
  refine ⟨fun β' => ⟨zero_le_one, single_one_apply_le_one β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.SignedDigitExpansion T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact nnreal_half_le_one
  · have := cast_le_cube_of_stage_hypotheses h
    have := one_le_height h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem weight_cut_withinBounds (h : satisfiesStageHypotheses T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hEq15 : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    FieldInequalityAt.withinBounds T m (G.InfiniteDepthScaling.cut2 (V := CoordinateFamily T) T.dep s ω γ) ∧ FieldInequalityAt.GenericFiberDistBound T (G.InfiniteDepthScaling.cut2 (V := CoordinateFamily T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold FieldInequalityAt.withinBounds
  obtain ⟨l, hl⟩ := hEq15
  obtain ⟨β, hβ⟩ := exists_representative_of_blocks h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.SignedDigitExpansion.slot β)
  rw [hβ]
  exact hl

theorem threshold_datum_withinBounds (h : satisfiesStageHypotheses T s m) {y : CoordinateFamily T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hThetaNonneg21 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    FieldInequalityAt.withinBounds T m (G.InfiniteDepthScaling.slotSubsetStageDatum (V := CoordinateFamily T) T.dep s y U θ) := by
  unfold FieldInequalityAt.withinBounds
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := exists_representative_of_blocks h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, abs_count_mul_A_sub_theta_mul_N_le h U hThetaNonneg21 (hθ.trans hk), hy⟩
  · show (if G.SignedDigitExpansion.slot β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.SignedDigitExpansion.slot β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact nnreal_half_le_one

theorem everyAtom_M_bounded_and_fixed (h : satisfiesStageHypotheses T s m) :
    (G.InfiniteDepthScaling.M (V := CoordinateFamily T) T.dep s).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.GenericFiberDistBound T a) := by
  have hBranchSpec : ∀ β, (G.InfiniteDepthScaling.slotCell (V := CoordinateFamily T) T.dep s β).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.GenericFiberDistBound T a) :=
    fun β => ⟨volume_withinBounds h β (abs_scale_A_le_two_mul_cube h), single_withinBounds_and_fixed h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := exists_representative_of_blocks h.wf l
  have hNonzero : (Finset.univ : Finset (G.SignedDigitExpansion T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.InfiniteDepthScaling.M
  split
  · rename_i he
    exact absurd he hNonzero
  · exact (LatticeExpression.everyAtom_infList ..).2 ⟨hBranchSpec _, List.forall_mem_map.2 fun β _ => hBranchSpec β⟩

theorem everyAtom_witt_bounded_and_fixed (h : satisfiesStageHypotheses T s m) :
    (G.InfiniteDepthScaling.CoordPolynomial (V := CoordinateFamily T) T.dep s).everyAtom (fun a => FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.GenericFiberDistBound T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨everyAtom_M_bounded_and_fixed h, (LatticeExpression.everyAtom_supList ..).2 ⟨weight_cut_withinBounds h (fun _ => le_rfl) ⟨l, nnreal_half_le_one⟩
    (abs_gamma_mul_N_le_two_mul_cube h zero_le_one (one_le_height h)), List.forall_mem_map.2 fun β _ => volume_withinBounds h β (abs_A_add_eps_mul_N_le_two_mul_cube h)⟩⟩

end LiftedAtomBounds

open LiftedAtomBounds

theorem fixed_scale_atom_bounds : fixedScaleAtomBounds := fun _ _ _ h => ⟨everyAtom_M_bounded_and_fixed h, everyAtom_witt_bounded_and_fixed h⟩

theorem up_false_atom_bounds_and_support : falseLiftAtomBoundsAndSupport := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : FieldInequalityAt T, FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.GenericFiberDistBound T a → FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine LatticeExpression.everyAtom.substituteAtoms (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hState3 : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨LatticeExpression.everyAtom.mono hfix (everyAtom_M_bounded_and_fixed h), ⟨threshold_datum_withinBounds h hState3.1.1 hState3.1.2.1 hState3.1.2.2 (fun _ => hState3.2), rfl⟩⟩,
      LatticeExpression.everyAtom.mono hfix (everyAtom_witt_bounded_and_fixed h)⟩
  | c ω γ =>
    have hState3 : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨LatticeExpression.everyAtom.mono hfix (everyAtom_M_bounded_and_fixed h), hfix _ (weight_cut_withinBounds h hState3.1 hState3.2.1
      (abs_gamma_mul_N_le_two_mul_cube h hState3.2.2.1 (hState3.2.2.2.trans hk)))⟩, LatticeExpression.everyAtom.mono hfix (everyAtom_witt_bounded_and_fixed h)⟩

theorem up_true_t_atom_bounds_and_support : trueThresholdAtomBoundsAndSupport := by
  intro T s m h z U θ hRegionData
  have hRegionData2 : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hRegionData
  have hfix : ∀ a : FieldInequalityAt T, FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.GenericFiberDistBound T a → FieldInequalityAt.withinBounds T m a ∧ FieldInequalityAt.supportedAtVertex T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨LatticeExpression.everyAtom.mono hfix (everyAtom_M_bounded_and_fixed h),
    ⟨threshold_datum_withinBounds h hRegionData2.1 hRegionData2.2.1 hRegionData2.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, LatticeExpression.everyAtom.mono hfix (everyAtom_witt_bounded_and_fixed h)⟩

end ArithmeticCore.E.LiftedConstraints
