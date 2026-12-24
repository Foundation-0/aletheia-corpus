/- Reading edition
Characterizes complex spans by annihilating linear functionals and uses bounded matrix
conditions to obtain an invertible adjoint intertwiner with controlled coordinates.
-/

import P.SpecialPoints.B.BoundedLieModelsAndEnvironmentAssembly
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.B.BoundedBracketsAndGradedLieModels
import P.SpecialPoints.U.UniformGradedLieGrowthBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction.BoundedMatrixModels
open Matrix PureShimura2 PureShimura2.LatticeModel AlgebraicHeight PureShimuraBounds2.K
variable {R n l : ℕ} {ι : Type} {v : ι → Vec2 n ℂ}

theorem mem_span_iff_dot_product_vanishes {x : Vec2 n ℂ} : x ∈ Submodule.span ℂ (Set.range v) ↔ ∀ φ : Vec2 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ x = 0 := by
  refine ⟨fun h φ a => Submodule.span_induction (p := fun x _ => φ ⬝ᵥ x = 0) (by rintro _ ⟨t, rfl⟩; exact a t) (dotProduct_zero _)
    (fun _ _ _ _ p q => by rw [dotProduct_add, p, q, add_zero]) (fun c _ _ p => by rw [dotProduct_smul, p, smul_zero]) h,
    fun h => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ x).1 fun f hf => ?_⟩
  obtain ⟨φ, rfl⟩ := (dotProductEquiv ℂ (Fin n)).surjective f
  exact h φ fun t => (Submodule.mem_dualAnnihilator _).1 hf _ (Submodule.subset_span ⟨t, rfl⟩)
theorem map_mem_of_mem_span {k : Type} [Field k] (f : k →+* ℂ) {S : Set (Vec2 n k)} {W : Submodule ℂ (Vec2 n ℂ)} (h : ∀ x ∈ S, f ∘ x ∈ W) {x}
    (hx : x ∈ Submodule.span k S) : f ∘ x ∈ W := Submodule.span_induction (p := fun x _ => f ∘ x ∈ W) h
  ((show f ∘ (0 : Vec2 n k) = 0 from funext fun _ => map_zero f) ▸ W.zero_mem)
  (fun x y _ _ p q => (show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun _ => map_add f _ _) ▸ W.add_mem p q)
  (fun c x _ p => (show f ∘ (c • x) = f c • f ∘ x from funext fun _ => map_mul f _ _) ▸ W.smul_mem _ p) hx
theorem span_eq_span_bounded_points {U : RationalSubspace n} (h : LatticeExpressionJoinBound.hasBoundedSpanningSet R U) : Submodule.span ℂ (permutationTags '' (project2 U : Set (Vec2 n ℝ))) =
    Submodule.span ℂ (Set.range fun t : {x // x ∈ U ∧ LatticeExpressionJoinBound.IsIrreducibleClosed R x} => permutationTags (countable_algebraicClosure_rat t.1)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨y, hy, rfl⟩
    refine map_mem_of_mem_span Complex.ofRealHom ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    exact map_mem_of_mem_span (Complex.ofRealHom.comp (Rat.castHom ℝ)) (fun x a => Submodule.subset_span
      (Set.mem_range_self (f := fun t : {x // x ∈ U ∧ LatticeExpressionJoinBound.IsIrreducibleClosed R x} => permutationTags (countable_algebraicClosure_rat t.1)) ⟨x, a⟩)) (h hx)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨_, t.2.1, rfl⟩, rfl⟩
theorem exists_bounded_coords_of_invariant2 {β : Type} [FiniteCoords ℂ β] {S : Unit × β → Prop} (b : ScaleAtLeast65536 R) (c : lexKey ℂ β ≤ R) (h : coeffBound2 R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ hasBoundedCoords ℂ (A 3 R) y :=
  have z : ∀ R, lexKey ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (everyAtom.complex_fiber_witnesses Unit β R b (z _) c _ h () () x hx).1
  ⟨y, p, fun j => alg_bound_mono (everyAtom.coordinate_height_transfer.1 Unit β _ (Setup6.hundred_le_lam b) (z _) (Setup6.standardProductBasis c) () y (fun j => j.elim) q j) Setup6.A_comp_eq_add.le⟩
set_option synthInstance.maxSize 99999 in
set_option synthInstance.maxHeartbeats 300000 in
theorem adjoint_intertwiner_predicate_bound (b : ScaleAtLeast65536 R) (H : Transfer4.WeightedLieData n l) (L : LieLattice2 n) (h1 : Small2 H.L R) (h2 : Small2 L R) (hWitness : ∀ t, LatticeExpressionJoinBound.IsIrreducibleClosed R (v t)) :
    lexKey ℂ (SquareMatrix n ℂ) ≤ A 30 R ∧ coeffBound2 (A 30 R) fun p : Unit × SquareMatrix n ℂ => p.2.det ≠ 0 ∧
      (∀ x, p.2 * ad H.L ℂ x = ad L ℂ (p.2 *ᵥ x) * p.2) ∧
      ∀ x : Vec2 n ℂ, (∀ i, H.wt i ≠ 0 → x i = 0) → ∀ φ : Vec2 n ℂ, (∀ t, φ ⬝ᵥ v t = 0) → φ ⬝ᵥ p.2 *ᵥ x = 0 := by
  have := everyAtom.complex_equivalence_extension.hcLe3 b
  have : levelPowerOperator (hcLe3 b) n 0 := ⟨h1.1⟩
  have z : ∀ {L : LieLattice2 n}, Small2 L R → ∀ k, smallCols ℂ (hcLe3 b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun h k =>
    ⟨fun y => of_int_cast_abs_le (h.2 k y.1 y.2.1) (P.eq_zero_of_zsmul_eq_zero b)⟩
  have := z h1
  have := z h2
  have : ∀ t, smallCols ℂ (hcLe3 b) (v t) 0 := fun t => ⟨fun y => hWitness t y.1⟩
  clear z
  unfold ad
  exact ⟨le_affineLineGrading_of_le (hcLe3 b) _ 30, predicate_bound_at_level (hcLe3 b) 30⟩
theorem bounded_lie_model_of_period_domain (model_bound_of_growth_and_coordinates : LatticeModel.PeriodCoordinatesSatisfyDomain) : BoundedLieModelExists (A 34) := fun D 𝔱 R selectionMatrix b => by
  obtain ⟨-, l, H, P, m1, hRhoInvMul, -, hBoundTwo, hMul⟩ := model_bound_of_growth_and_coordinates D 𝔱 selectionMatrix b.2.1
  have B := b.1.1
  obtain ⟨H', e, σ, s, β, u, sh, m⟩ := FiniteGrowthAlgebra.exists_conjugate_standard_model m1 b.1.2.1.1 (FiniteGrowthAlgebra.ninety_nine_le_of_large B)
  have s' : Small2 H'.L (A 1 R) := small_lie_lattice_mono s (FiniteGrowthAlgebra.power_scale_le_ack B (by have := FiniteGrowthAlgebra.ninety_nine_le_of_large B; omega))
  rw [span_eq_span_bounded_points b.2.2.1] at hMul ⊢
  obtain ⟨c, d⟩ := adjoint_intertwiner_predicate_bound (v := fun t : {x // x ∈ 𝔱 ∧ LatticeExpressionJoinBound.IsIrreducibleClosed R x} => permutationTags (countable_algebraicClosure_rat t.1)) (Setup6.hundred_le_lam B) H' D.L s' (small_lie_lattice_mono b.1.2.1 (Setup6.standardProductBasis le_rfl))
    fun t i => alg_bound_mono ((congrArg (flagWeightsSatisfy R) (Complex.ofReal_ratCast _)).mpr (height_bound_rat_cast (t.2.2 i))) (Setup6.standardProductBasis le_rfl)
  obtain ⟨P', ⟨p1, p2, hPEq⟩, a⟩ := exists_bounded_coords_of_invariant2 (Setup6.hundred_le_lam (Setup6.hundred_le_lam B)) c d (x := P * β) ⟨((isUnit_iff_isUnit_det _).1 (hRhoInvMul.mul u)).ne_zero,
    fun x => by rw [mul_assoc, m, ← mul_assoc, hBoundTwo, mulVec_mulVec, mul_assoc], fun x hx => mem_span_iff_dot_product_vanishes.1 (mulVec_mulVec x P β ▸
      hMul _ fun i hi => show ∑ j, β i j * x j = 0 from Finset.sum_eq_zero fun j _ => (eq_or_ne (H.wt j) 0).elim
        (fun z => mul_eq_zero_of_left (sh i j (by rwa [z, sub_zero])) _) fun z => mul_eq_zero_of_right _ (hx j (e ▸ z)))⟩
  exact ⟨l, H', P', small_lie_lattice_mono s' (Setup6.ack_iterate_mono_index (by omega)), fun i j => alg_bound_mono (a (i, j, ())) (by rw [Setup6.A_comp_eq_add, Setup6.A_comp_eq_add]), σ,
    (isUnit_iff_isUnit_det _).2 p1.isUnit, p2, fun x hx => mem_span_iff_dot_product_vanishes.2 (hPEq x hx)⟩
theorem norm_sq_variation_bounds {F : ℕ → ℕ} {S : Scheme2} (output : LatticeModel.boundedFiberWitnesses) (model_bound_of_growth_and_coordinates : LatticeModel.PeriodCoordinatesSatisfyDomain) (g : MonotoneWithAckermannLowerBound F) (nm : ExplicitInequalities2 F S) (sl : LatticeExpressionJoinBound.BoundedToriAndFrameReductions F)
    (mod : M.DefiningMatrixHeightBound F S fun R 𝒢 => ∀ a ∈ 𝒢, PureShimuraBounds2.C.RankPresentation R a) (all : M.GoodReductionAndHeckeBounds F S) : hasUniformReductionData (hxPolar F) S :=
  environment_bound_of_lie_models g everyAtom.algebraic_height_properties everyAtom.kerFixedField output (fun D R s => (nm.nm D 3 R s ⟨by omega, dvd_rfl, P.eq_zero_of_zsmul_eq_zero s.1⟩).r) sl (bounded_lie_model_of_period_domain model_bound_of_growth_and_coordinates) (aLeM g (by omega)) mod all

end PureShimuraBounds2.QuantitativeReduction.BoundedMatrixModels
