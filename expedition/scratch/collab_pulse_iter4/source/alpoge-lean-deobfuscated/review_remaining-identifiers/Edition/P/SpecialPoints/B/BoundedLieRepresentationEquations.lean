/- Reading edition
Bounds the complexity of equations prescribing Lie representations and normalized
coefficient vectors, then uses bounded solutions to construct the required representation
data.
-/

import P.SpecialPoints.A.AlgebraicHeightBoundsForLieOperations
import P.PureShimura.W.WeightRepresentationsOfFrames
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.A.AckermannIterationArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels
open PureShimura2 Matrix PureShimuraBounds2.AlgebraicHeight
open PureShimuraBounds2.K (scaleOfGrowthBound levelPowerOperator smallCols predicate_bound_at_level le_affineLineGrading_of_le)
open PureShimura2.LT.M (DegreeCompatible IsRelated exists_weight_representation eq_of_agree_on_generators eq_sum_single)
variable {F G : Sc} {R n r : ℕ} {L : LieLattice2 n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem output (g : MonotoneWithAckermannLowerBound F) {β : Type} [FiniteCoords ℂ β] {S : Unit × β → Prop} (b : ScaleAtLeast65536 R) (c : lexKey ℂ β ≤ R ∧ coeffBound2 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ hasBoundedCoords ℂ (F R) y :=
  have z : ∀ R, lexKey ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (K.everyAtom.complex_fiber_witnesses Unit β R b (z _) c.1 _ c.2 () () x hx).1
  ⟨y, p, fun j => alg_bound_mono (K.everyAtom.coordinate_height_transfer.1 Unit β _ (Setup6.hundred_le_lam b) (z _) (Setup6.standardProductBasis c.1) () y (fun j => j.elim) q j) (Setup6.A_comp_eq_add.le.trans (ack_le_ground (F := F) g R))⟩
section
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
theorem lie_representation_equations_bound (g : MonotoneWithAckermannLowerBound F) (s : BoxRow R L) (c : Fintype.card ι ≤ R) {e f : Fin r → Vec2 n ℂ} {X Y : Fin r → Matrix ι ι ℂ}
    (h : ∀ i, IsIrreducibleClosed R (e i) ∧ IsIrreducibleClosed R (f i)) (h' : ∀ i, Condition R (X i) ∧ Condition R (Y i)) :
    lexKey ℂ (Fin n → Matrix ι ι ℂ) ≤ F^[30] R ∧ coeffBound2 (F^[30] R) fun p : Unit × (Fin n → Matrix ι ι ℂ) =>
      (∀ i, ∑ k, e i k • p.2 k = X i ∧ ∑ k, f i k • p.2 k = Y i) ∧ (∀ x y : Vec2 n ℂ, ∑ k, (ad L ℂ x *ᵥ y) k • p.2 k =
        (∑ k, x k • p.2 k) * (∑ k, y k • p.2 k) - (∑ k, y k • p.2 k) * ∑ k, x k • p.2 k) ∧
      ∀ x : Vec2 n ℂ, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ∑ k, x k • p.2 k = 0 := by
  have b := s.1
  have := K.everyAtom.complex_equivalence_extension.scaleOfGrowthBound g b
  have : levelPowerOperator (scaleOfGrowthBound g b) n 0 := ⟨s.2.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ k, smallCols ℂ (scaleOfGrowthBound g b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun k => ⟨fun y => of_int_cast_abs_le (s.2.2 k y.1 y.2.1) (b2 b)⟩
  have : ∀ i, smallCols ℂ (scaleOfGrowthBound g b) (e i) 0 := fun i => ⟨fun y => (h i).1 y.1⟩
  have : ∀ i, smallCols ℂ (scaleOfGrowthBound g b) (f i) 0 := fun i => ⟨fun y => (h i).2 y.1⟩
  have : ∀ i, smallCols ℂ (scaleOfGrowthBound g b) (X i) 0 := fun i => ⟨fun y => (h' i).1 y.1 y.2.1⟩
  have : ∀ i, smallCols ℂ (scaleOfGrowthBound g b) (Y i) 0 := fun i => ⟨fun y => (h' i).2 y.1 y.2.1⟩
  unfold ad
  exact ⟨le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 30, predicate_bound_at_level (scaleOfGrowthBound g b) 30⟩
omit [DecidableEq ι] in
theorem normalized_ratio_equations_bound (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (c : Fintype.card ι ≤ R) {a : Fin r → ℂ} (h : IsIrreducibleClosed R a) (o : ι) (T : ι → ι → Fin r → Prop) :
    lexKey ℂ (ι → ℂ) ≤ F^[30] R ∧ coeffBound2 (F^[30] R) fun p : Unit × (ι → ℂ) => p.2 o = 1 ∧ ∀ m m' i, T m m' i → p.2 m' * a i = p.2 m := by
  have := K.everyAtom.complex_equivalence_extension.scaleOfGrowthBound g b
  have : levelPowerOperator (scaleOfGrowthBound g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ i, smallCols ℂ (scaleOfGrowthBound g b) (a i) 0 := fun i => ⟨fun _ => h i⟩
  exact ⟨le_affineLineGrading_of_le (scaleOfGrowthBound g b) _ 30, predicate_bound_at_level (scaleOfGrowthBound g b) 30⟩
end
theorem shifted_power_root_bound (h : DominatesIterates F G) (pj : frameCoordinateAndSubspaceBounds F) : boundedAbelianWeightRepresentation G := fun D E r A P R s cm sp hArg => by
  have g := h.1
  have sl := (bounded_datum_iff_lattice_and_point.1 s).1
  obtain ⟨r1, c1, -⟩ := pj D R _ E r A ⊤ P sl (mem_connectedComponentIn D.mem) cm sp
  obtain ⟨t, o, ht, Q, val, z, hh⟩ := exists_weight_representation P D.mem cm hArg
  have c : Fintype.card t ≤ F R := (Fintype.card_coe t).trans_le (ht.trans ((Setup6.scale2 (j := 0) s.1 (b2 s.1) (r1.trans sl.2.1)).trans (ack_le_ground (F := F) g R)))
  have em : ∀ i, Condition (F R) (IsRelated t i) := fun i p q => by
    rw [IsRelated, of_apply]; split_ifs; exacts [height_bound_one (exists_model_with_given_periods (F := F) g s.1), bounded_zero3 (b2 (exists_model_with_given_periods (F := F) g s.1))]
  obtain ⟨X, ⟨x1, hScaledLe, hCubicBoundLe⟩, hXSpec⟩ := output g (large_growth_iterate g s.1 31) (lie_representation_equations_bound g (sl.mono (self_le_ground (F := F) g R)) c (Y := fun i => (IsRelated t i)ᵀ) (sp.mono (self_le_ground (F := F) g R)).2
    fun i => ⟨em i, fun p q => em i q p⟩) (x := fun k => Q.ρ (Pi.single k 1)) (by
      simp only [← eq_sum_single Q.ρ]; exact ⟨val, Q.lie, z⟩)
  obtain ⟨y, hy1, y2⟩ := output g (large_growth_iterate g s.1 32) (normalized_ratio_equations_bound g (large_growth_iterate g s.1 2) (c.trans (self_le_ground (F := F) g _)) (a := fun i => -P.c i)
    (fun i => height_bound_neg (F := F) g (exists_model_with_given_periods (F := F) g s.1) (c1 i)) ⟨0, o⟩ fun m m' i => m'.1 = m.1 + Pi.single i 1) ((hh _).2 rfl)
  have u : ∀ k, F (F^[k] R) = F^[k + 1] R := fun k => (Function.iterate_succ_apply' F k R).symm
  refine ⟨t, ⟨0, o⟩, Q, c.trans (h.iterate_le_dominating_scale R 1), fun m => (hh y).1 hy1 ▸ alg_bound_mono (y2 (m, ())) ((u 32).trans_le (h.iterate_le_dominating_scale R 33)), fun k p q => ?_⟩
  rw [← eq_of_agree_on_generators P D.mem cm (ρ := Fintype.linearCombination ℂ X) hScaledLe Q.lie (fun i => ⟨(x1 i).1.trans (val i).1.symm,
    (x1 i).2.trans (val i).2.symm⟩) (fun x a => (hCubicBoundLe x a).trans (z x a).symm), Fintype.linearCombination_apply_single, one_smul]
  exact alg_bound_mono (hXSpec (k, p, q, ())) ((u 31).trans_le (h.iterate_le_dominating_scale R 32))

end PureShimuraBounds2.LatticeExpressionJoinBound.BoundedMatrixModels
