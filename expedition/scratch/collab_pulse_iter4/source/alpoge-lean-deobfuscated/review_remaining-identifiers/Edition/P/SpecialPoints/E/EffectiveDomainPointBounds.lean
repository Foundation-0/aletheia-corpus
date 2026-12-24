/- Reading edition
Derives explicit bounds for coordinates of a domain point and a further domain condition
using estimates for the Ackermann growth scale.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds
import P.PureShimura.S.StructureMatrixOrbitFiniteness
import P.PureShimura.P.PlaneNormsAndCayleyDistances
import P.PureShimura.C.CompatibleLiftComposition

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.DomainPointBounds
open PureShimura2 PureShimura2.L Matrix K
variable {F : ℕ → ℕ}

theorem ack_le_scale_add {R : ℕ} (b : ScaleAtLeast65536 R) (i j : ℕ) : A i ((hcLe3 b).affineLineGrading j) ≤ (hcLe3 b).affineLineGrading (i + j) := (Function.iterate_add_apply _ _ _ _).ge
theorem exists_point_with_bounded_coords (D : Datum2) {R : ℕ} (b : ScaleAtLeast65536 R) (l : Small2 D.L R) : ∃ z ∈ D.X, hasBoundedCoords ℝ (A 65 R) z := by
  have := everyAtom.real_equivalence_extension.hcLe3 b
  have : BoxRow (hcLe3 b) D.L 0 := ⟨l⟩
  obtain ⟨⟨y, k, a⟩, -⟩ := real_bounded_witness (β := Vec2 D.n ℝ) ((hcLe3 b).exists_model_with_given_periods 30) (le_affineLineGrading_of_le (hcLe3 b) _ 30) (S := fun y => y ∈ periodPoints2 D.L) (predicate_bound_of_prod_unit (hcLe3 b) 30) D.mem
  have : K.smallCols ℝ (hcLe3 b) y 35 := ⟨bounded_coords_mono2 a (ack_le_scale_add b 5 30)⟩
  obtain ⟨Y, -, z, k', t, e⟩ := isActiveSlot k D.mem
  have m : D.y₀ ∈ hermitianDomain2 D.L z := (congrArg (· ∈ hermitianDomain2 D.L z) e).mpr ((exp_ad_preserves_domain ⟨D.n, D.L, z, k'⟩ Y).2 z (mem_connectedComponentIn k'))
  exact ⟨z, (connectedComponentIn_eq m).le (mem_connectedComponentIn k'), bounded_coords_mono2 ((real_bounded_witness (β := Vec2 D.n ℝ) ((hcLe3 b).exists_model_with_given_periods 60) (le_affineLineGrading_of_le (hcLe3 b) _ 60)
    (S := fun z => z ∈ periodPoints2 D.L ∧ N.exceptionRateNNReal D z = N.exceptionRateNNReal D y) (predicate_bound_of_prod_unit (hcLe3 b) 60) ⟨k', t⟩).2 (PureShimura2.R.finite_fiber2 k).countable).1 (ack_le_scale_add b 5 60)⟩
theorem hyPos (g : MonotoneWithAckermannLowerBound F) : approxPoint (hxPolar F) := fun n L R b l J m =>
  (exists_point_with_bounded_coords ⟨n, L, J, m⟩ b l).imp fun _ h => ⟨h.1, bounded_coords_mono2 h.2 (aLeM g (n := 99) (by omega) R)⟩

theorem domain_condition_of_ack_bound {D : Datum2} {R b : ℕ} (s : isBoundedDatum D R) (l : A 86 R ≤ b) : GenericBoundedPoint D b := by
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  obtain ⟨c, -, Z⟩ := GrowthHypothesis.hPrimeCase D.n
  have o : {v | c * SubdataAndModularForms.domainSeparation D D.y₀ v < 1} ∈ nhds D.y₀ :=
    (isOpen_lt (by unfold SubdataAndModularForms.domainSeparation SubdataAndModularForms.hPolar; fun_prop) continuous_const).mem_nhds (by simp [SubdataAndModularForms.domainSeparation, SubdataAndModularForms.hPolar])
  obtain ⟨q, a, h⟩ := everyAtom.exists_finite_valuation_conditions (Fin D.n) _ (fun v => ∃ x ∈ D.X, ad D.L ℝ v *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0)
    ((hcLe3 s.1).exists_model_with_given_periods 60) (le_affineLineGrading_of_le (hcLe3 s.1) _ 60) (predicate_bound_of_prod_unit (hcLe3 s.1) 60) ⟨D.y₀, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset o fun v o =>
      (Z D le_rfl _ (mem_connectedComponentIn D.mem) v (le_of_lt o)).imp fun x k => ⟨k.1, (k.2.2.1 x k.1).2 rfl, k.2.2.2⟩)⟩
  have : K.smallCols ℚ (hcLe3 s.1) q 65 := ⟨fun y => AlgebraicHeight.alg_bound_mono (a y.1) (ack_le_scale_add s.1 5 60)⟩
  obtain ⟨x, hx⟩ := h (countable_algebraicClosure_rat q) ((dist_self _).trans_le (by positivity))
  obtain ⟨⟨z, ⟨m, e, u⟩, a'⟩, -⟩ := real_bounded_witness (β := Vec2 D.n ℝ) ((hcLe3 s.1).exists_model_with_given_periods 80) (le_affineLineGrading_of_le (hcLe3 s.1) _ 80) (S := fun x => x ∈ D.X ∧
    ad D.L ℝ (countable_algebraicClosure_rat q) *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ (countable_algebraicClosure_rat q) *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0) (predicate_bound_of_prod_unit (hcLe3 s.1) 80) hx
  replace a' := bounded_coords_mono2 a' (ack_le_scale_add s.1 5 80)
  replace l := (le_affineLineGrading_of_le (hcLe3 s.1) ((hcLe3 s.1).affineLineGrading (5 + 80) + 1) 86).trans l
  refine ⟨z, ⟨m, (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => (Complex.norm_real _).ge.trans
    ((everyAtom.algebraic_height_properties _ _ (P.height_bound_map Complex.ofRealHom (a' (i, ())))).1.trans (by exact_mod_cast l))⟩, bounded_coords_mono2 a' (Nat.le_of_succ_le l),
    Top.U.shiftDerivation_eq_bot_iff.2 fun φ ψ => ?_⟩
  have k : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, ad D.L ℝ (countable_algebraicClosure_rat x) *ᵥ z = 0 → ad D.L ℚ x *ᵥ (φ ∘ z) = 0 := fun φ x h => by
    rw [← functional_comp_realMatrix_mulVec, ← ad_rat_cast_real, h, Top.U.comp_zero_vec]
  refine k ψ _ ?_
  rw [ad_mul_vec_antisymm, u _ ((ad_cast_mulVec_cast _ _).trans ((congrArg countable_algebraicClosure_rat (k φ q e)).trans (funext fun _ => Rat.cast_zero))), neg_zero]
theorem genericFiberMap (g : MonotoneWithAckermannLowerBound F) : IsSpecialPoint (hxPolar F) := fun _ R _ s l => domain_condition_of_ack_bound s ((aLeM g (n := 99) (by omega) R).trans l)

end PureShimuraBounds2.ValuationMatrixBounds.DomainPointBounds
