/- Reading edition
Compares explicit exponential towers with Ackermann bounds and transfers several
dimension, matrix and theta estimates into a common quantitative framework.
-/

import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.Siegel.N.NonexplicitPairingBoxLowerBound
import P.Siegel.E.ExplicitTowerBoundsCollection
import P.Siegel.L.LieSizeAndEntryBounds
import P.Siegel.C.CommutantAndKernelBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer
open Siegel2 Siegel2.ThetaAndLieBounds Polynomial IntermediateField
theorem tower_bound_le_growth (k R : ℕ) : GrowthBounds.E k R ≤ A k R := by
  have t : ∀ x j, GrowthBounds.slotDegree j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [GrowthBounds.tower_succ2, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [GrowthBounds.E_succ, A, Function.iterate_succ_apply']
    exact (t _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem finrank_adjoin_primitive_root_le {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [adjoin.finrank (h.isIntegral p).tower_top]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z (p := X ^ n - C 1) (by simp [h.pow_eq_one])) (X_pow_sub_C_ne_zero p 1)).trans_eq
    natDegree_X_pow_sub_C
theorem card_perm_layered_index_le_factorial (g M : ℕ) : Fintype.card (Equiv.Perm (LayeredIndex g M)) ≤ (M ^ (g + g)).factorial := by simp [Fintype.card_perm]
theorem card_double_index_le {g R : ℕ} (h : g + g ≤ R) : Fintype.card (SymplecticIndex g) ≤ R := by simpa using h
variable [Sc]
theorem of_explicit_tower_bound {S : KernelTestBounds} {β : Type} {F : β → KernelTestBounds} {P : β → Prop} (j : ℕ) (o : ∃ c, P c)
    (h : ∀ R, ScaleAtLeast65536 R → S.p R → ∃ c, (F c).p (GrowthBounds.E j R) ∧ P c) : ExponentVector S (Nat.add j 2) F P :=
  .ofA o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (tower_bound_le_growth j R), x.2⟩
theorem exists_lower_bound_of_four_places (g : ℕ) (c : ℝ) (hc : 0 < c) : ExponentVector ((Condition g).conj2 (Lower c)) 4 Lower (rowSchedule fun h : placesFour => h g c hc) :=
  of_explicit_tower_bound 2 (reduced_metric_and_complex_structure_bounds g c hc) fun R b s => (explicit_reduced_metric_bounds g c hc R b s.1 ((le_abs_self _).trans s.2)).imp fun _ h =>
    ⟨(abs_of_pos (inv_pos.2 h.2.1)).trans_le h.1, h.2⟩
theorem hFrame7 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) (hc : 0 < c) :
    ExponentVector ((Condition (Fintype.card κ)).conj2 (Lower c)) 7 Condition (rowSchedule fun h : TraceBoundedConjugatesInSet => h κ c hc) :=
  of_explicit_tower_bound 5 (integer_entries_bounded_by_trace κ c hc) fun R b s => let ⟨C, l, h⟩ := explicit_integer_entry_trace_bound κ c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨max C 0, (abs_of_nonneg (le_max_right _ _)).trans_le (max_le l (Nat.cast_nonneg _)), fun Q χ ν 𝒜 w n a A m e i j =>
      (h Q χ ν 𝒜 w n a A m e i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n.le)⟩
theorem dvd_of_hat_eq_zero (κ : Type) [Fintype κ] [DecidableEq κ] : ExponentVector (Condition (Fintype.card κ)) 4 Condition (rowSchedule fun h : ThetaMatrixArithmetic.MatrixSubspaceSizeProperties => h κ) :=
  of_explicit_tower_bound 2 (ThetaMatrixArithmetic.Z.dvd_of_hat_eq_zero ThetaMatrixArithmetic.trace_duality_and_real_span ThetaMatrixArithmetic.Z.hOneLeZ2 κ) (ThetaMatrixArithmetic.Z.effective_matrix_subspace_bounds ThetaMatrixArithmetic.trace_duality_and_real_span κ)
theorem hGLe4 (o : FactorNormBound) (g : ℕ) (c : ℝ) (hc : 0 < c) : ExponentVector ((Condition g).conj2 (Lower c)) 15 Condition (rowSchedule fun h : FactorNormBound => h g c hc) :=
  of_explicit_tower_bound 13 (o g c hc) fun R b s => lie_size_exponent_bound projection_structure_bounds explicit_projection_entry_bound g c hc R b s.1 ((le_abs_self _).trans s.2)
theorem zilber_pink_of_orthogonal_to_both (h2 : GramDeterminantBounds) (d : ThetaStandardAndRational) (f : ThetaMatrixArithmetic.pairedRowProduct) (g M c 𝒯) (b : Base g M c 𝒯) (hM : 0 < M) :
    ExponentVector ((Condition M).conj2 (Condition (M ^ (2 * g)))) 3 Condition (rowSchedule fun h : ThetaAndLieBounds.ValuationMatrixBounds => h g M c 𝒯 b hM) :=
  of_explicit_tower_bound 1 (T.zilber_pink_of_orthogonal_to_both h2 d f g M c 𝒯 b hM) fun R B s => T.field_degree_orbit_bound_proof h2 d f g M c 𝒯 b hM R B s.1 s.2
theorem leading_block_matrix_bound (g : ℕ) (c : ℝ) (hc : 0 < c) : ExponentVector ((Condition g).conj2 (Lower c)) 6 Lower (rowSchedule fun h : FirstAuxIndex => h g c hc) :=
  of_explicit_tower_bound 4 (translation_rules_hold g c hc) fun R b s => let ⟨x, η, l, h⟩ := explicit_bounds_bundle.2.2.2.2.1 g c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨x, (abs_of_pos (inv_pos.2 h.1)).trans_le l, η, h⟩
theorem grading_rep (hDistLe6 : WeightedTensor.ThetaBaseExistence) (gatherAt : WeightedTensor.AdaptedPolynomialBasis) (g : ℕ) : WeightedTensor.BoundedEventuallyOnPositiveMultiples (affineLineGrading 2) (Condition g) fun M => ∃ 𝒯, Siegel2.GradingRep g M 𝒯 := by
  obtain ⟨c, hc, mv⟩ := gatherAt g
  obtain ⟨c', η, h1, h2, h3, h4⟩ := leading_block_matrix_bound g c hc
  obtain ⟨M₀, m0, l⟩ := hDistLe6 g c' h1
  exact ⟨M₀, m0, fun M hM d => let ⟨f, 𝒯, b⟩ := l M hM d; ⟨𝒯, hM, f, c, c', η, h1, h2, h3, mv, h4, b⟩⟩
end PureShimuraBounds2.WeightedTensor.ExplicitTowerTransfer
