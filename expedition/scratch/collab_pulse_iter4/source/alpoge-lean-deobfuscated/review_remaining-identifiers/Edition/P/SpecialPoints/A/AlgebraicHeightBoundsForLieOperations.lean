/- Reading edition
Proves monotonicity of bounded data and propagates algebraic height bounds through
arithmetic, finite sums, matrix operations, Lie brackets and the Killing form.
-/

import P.SpecialPoints.S.SupplementaryBoundStatements
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.A.AckermannIterateAndEquivalence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix Finset MvPolynomial PureShimuraBounds2.AlgebraicHeight
open PureShimura2.Top (TriBits)
open PureShimuraBounds2.K.everyAtom (algebraic_height_properties coordinate_height_transfer complex_fiber_witnesses complex_equivalence_extension bounded_integral_kernel)
variable {F G : Sc} {R R' k n : ℕ} {σ τ υ ι K K' : Type} {L : LieLattice2 n} {D : Datum2} {E : TriBits}

theorem ack_le_ground (g : MonotoneWithAckermannLowerBound F) (R : ℕ) (h : k ≤ 9 := by omega) : A k R ≤ F R := (monotone_A h R).trans (g.le R)
theorem self_le_ground (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : R ≤ F R := ack_le_ground g R (k := 0)
theorem exists_model_with_given_periods (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) : ScaleAtLeast65536 (F R) := b.trans (self_le_ground g R)
theorem tensor_pow_iterate_le_growth (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (h : k ≤ 16384 := by omega) : scale2^[k] R ≤ F R := (iterate_le_A_one_of_large b h).trans (ack_le_ground g R)
theorem up (g : MonotoneWithAckermannLowerBound F) (R j k : ℕ) (h : j ≤ k := by omega) : F^[j] R ≤ F^[k] R := Function.monotone_iterate_of_id_le (self_le_ground g) h R
theorem large_growth_iterate (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R) (k : ℕ) : ScaleAtLeast65536 (F^[k] R) := b.trans (up g R 0 k)
theorem DominatesIterates.iterate_le_dominating_scale (h : DominatesIterates F G) (R k : ℕ) (l : k ≤ 99 := by omega) : F^[k] R ≤ G R := (up h.1 R k 99).trans (h.2 R)
theorem DominatesIterates.ack_le_iterate (h : DominatesIterates F G) (R : ℕ) : A 9 R ≤ G R := (h.1.le R).trans (h.iterate_le_dominating_scale R 1)
theorem b2 (b : ScaleAtLeast65536 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b

section
variable (l : R ≤ R')
include l
theorem IsIrreducibleClosed.mono [CommRing K] {x : σ → K} (h : IsIrreducibleClosed R x) : IsIrreducibleClosed R' x := fun i => alg_bound_mono (h i) l
theorem Condition.mono [CommRing K] {M : Matrix σ τ K} (h : Condition R M) : Condition R' M := fun i j => alg_bound_mono (h i j) l
theorem BoxRow.mono (h : BoxRow R L) : BoxRow R' L := ⟨h.1.trans l, h.2.1.trans l, fun i j k => (h.2.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem bounded_datum_mono (h : isBoundedDatum D R) : isBoundedDatum D R' := ⟨h.1.trans l, (BoxRow.mono l ⟨h.1, h.2.1⟩).2, fun j => alg_bound_mono (h.2.2 j) l⟩
theorem hasBoundedSpanningSet.mono {U : RationalSubspace n} (h : hasBoundedSpanningSet R U) : hasBoundedSpanningSet R' U := le_trans h (Submodule.span_mono fun _ a => ⟨a.1, a.2.mono l⟩)
theorem IsBoundedIntegral.mono (h : IsBoundedIntegral R E) : IsBoundedIntegral R' E := le_trans h (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, alg_bound_mono a.2 l⟩)
theorem SubFamily.mono {J r U} {A : IntSquareMatrix r} {P : Lie.RationalSlTwoFrame L J E A U} (h : SubFamily R P) : SubFamily R' P := ⟨h.1.mono l, fun i => (h.2 i).imp (.mono l) (.mono l)⟩
theorem hasBoundedFrameReduction.mono {P} (h : hasBoundedFrameReduction R D E P) : hasBoundedFrameReduction R' D E P := ⟨bounded_datum_mono l h.1, h.2.1.mono l, h.2.2.imp fun _ a => ⟨a.1, fun j => (a.2 j).mono l⟩⟩
theorem boundedSubspaceWithPrime.mono {U} (h : boundedSubspaceWithPrime R D U) : boundedSubspaceWithPrime R' D U :=
  ⟨h.1.mono l, h.2.1, h.2.2.imp fun _ a => ⟨a.1.mono l, a.2.imp fun _ c => ⟨c.1.trans l, c.2⟩⟩⟩
theorem hasBoundedFullSymmetricFrame.mono (h : hasBoundedFullSymmetricFrame R D) : hasBoundedFullSymmetricFrame R' D :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h; ⟨bounded_datum_mono l s, J, j, E, r, A, P, a, b, c, d, e.mono l⟩
theorem boundedPointAndTorus.mono {c 𝔱} (h : boundedPointAndTorus R D c 𝔱) : boundedPointAndTorus R' D c 𝔱 := ⟨bounded_datum_mono l h.1, h.2.1, h.2.2.1.mono l, h.2.2.2.mono l⟩
theorem boundedPointAndMatrixPair.mono {y t} (h : boundedPointAndMatrixPair R D y t) : boundedPointAndMatrixPair R' D y t := ⟨h.1, h.2.1.mono l, h.2.2.1.mono l, fun i => Condition.mono l (h.2.2.2 i)⟩
theorem boundedSubdatumEmbedding.mono {t H φ c} (h : boundedSubdatumEmbedding R D t H φ c) : boundedSubdatumEmbedding R' D t H φ c := ⟨h.1, bounded_datum_mono l h.2.1, Condition.mono l h.2.2.1, h.2.2.2.mono l⟩
variable {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {y : Vec2 D.n ℝ}
theorem boundedPolynomialMatrixLift.mono {φ : Matrix (Fin D.n) (Fin k) ℚ} {e} (h : boundedPolynomialMatrixLift R ρ ψ a y φ e) : boundedPolynomialMatrixLift R' ρ ψ a y φ e :=
  ⟨h.1, Condition.mono l h.2.1, h.2.2.imp fun _ a => ⟨fun i j => permutation_expansion_mono (a.1 i j) l, a.2⟩⟩
theorem BoundedRepresentationData.mono {z t e} (h : BoundedRepresentationData R ρ ψ a y z t e) : BoundedRepresentationData R' ρ ψ a y z t e :=
  let ⟨s1, s2, hBlock7, hSecondBlock, hFrame7, hBlocks3⟩ := h.sz
  ⟨⟨h.chartData2.1, h.chartData2.2.mono l⟩, ⟨s1.trans l, fun i => Condition.mono l (s2 i), Condition.mono l hBlock7, Condition.mono l hSecondBlock, hFrame7.mono l, fun i => Condition.mono l (hBlocks3 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', p, q, u⟩ := h.sub i
    ⟨H, φ, c, y', t', p.mono l, q.mono l, fun j => let ⟨H', φ', c', e', p, q, v, w⟩ := u j; ⟨H', φ', c', e', p.mono l, q, v, w.mono l⟩⟩⟩
theorem CoordStepRel.mono {t} (h : CoordStepRel R D y t) : CoordStepRel R' D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.mono l⟩
theorem hasBoundedRepresentationData.mono (h : hasBoundedRepresentationData R D) : hasBoundedRepresentationData R' D := let ⟨y, t, c⟩ := h; ⟨y, t, c.mono l⟩
theorem upperThreshold.mono [Fintype ι] {J} {ρ : Vec2 D.n ℂ →ₗ[ℂ] LieFrameReduction.weights5 ι} (h : upperThreshold R E D J ρ) : upperThreshold R' E D J ρ :=
  ⟨bounded_datum_mono l h.1, h.2.1.mono l, h.2.2.1.mono l, h.2.2.2.1.trans l, fun k => (h.2.2.2.2 k).mono l⟩
end
theorem bounded_datum_iff_lattice_and_point : isBoundedDatum D R ↔ BoxRow R D.L ∧ IsIrreducibleClosed R D.y₀ := ⟨fun h => ⟨⟨h.1, h.2.1⟩, has_bounded_coords_iff.1 h.2.2⟩, fun h => ⟨h.1.1, h.1.2, has_bounded_coords_iff.2 h.2⟩⟩
theorem boundedSubspaceWithPrime.to_combined_input {U} (h : boundedSubspaceWithPrime R D U) : Top.boundedSubspaceWithPrime D U := let ⟨_, f, E, ⟨_, _, p, a, _⟩, r, _, c⟩ := h; ⟨f, E, p, a, r, c⟩
theorem hasBoundedFullSymmetricFrame.to_combined_input (h : hasBoundedFullSymmetricFrame R D) : SubdataAndModularForms.hasBoundedFullSymmetricFrame D := let ⟨_, J, j, E, r, A, P, a, b, c, d, _⟩ := h; ⟨J, j, E, r, A, P, a, b, c, d⟩
theorem CoordStepRel.to_combined_input {y t} (h : CoordStepRel R D y t) : SubdataAndModularForms.CoordStepRel D y t := let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d.chartData2.1⟩
theorem hasBoundedRepresentationData.to_combined_input (h : hasBoundedRepresentationData R D) : SubdataAndModularForms.hasBoundedRepresentationData D := let ⟨y, t, c⟩ := h; ⟨y, t, c.to_combined_input⟩

section
variable [CommRing K] [CommRing K'] {x y : K}
theorem height_bound_map (f : K →+* K') (h : flagWeightsSatisfy R x) : flagWeightsSatisfy R (f x) := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply f.toIntAlgHom x P).trans ((congrArg _ p.2.2.2).trans (map_zero _))⟩
theorem bound_of_injective_map (f : K →+* K') (i : Function.Injective f) (h : flagWeightsSatisfy R (f x)) : flagWeightsSatisfy R x := h.imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  i (((Polynomial.aeval_algHom_apply f.toIntAlgHom x P).symm.trans p.2.2.2).trans (map_zero f).symm)⟩
theorem height_bound_one (b : ScaleAtLeast65536 R) : flagWeightsSatisfy R (1 : K) := Int.cast_one (R := K) ▸ of_int_cast_abs_le (Int.ofNat_le.2 (b2 b (k := 1))) (b2 b)
theorem abs_int_le_height {c : ℤ} (h : flagWeightsSatisfy R c) : |c| ≤ R := by
  simpa using ((algebraic_height_properties R c (height_bound_map (Int.castRingHom ℂ) h)).2.2.2.2.2.2 c (by simp)).2
theorem height_bound_single_one [DecidableEq σ] (b : ScaleAtLeast65536 R) (i : σ) : IsIrreducibleClosed R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]; split_ifs; exacts [height_bound_one b, bounded_zero3 (b2 b)]
theorem Condition.map (f : K →+* K') {M : Matrix σ τ K} (h : Condition R M) : Condition R (M.map f) := fun i j => height_bound_map f (h i j)
variable (g : MonotoneWithAckermannLowerBound F) (b : ScaleAtLeast65536 R)
include g b
theorem height_bound_add (h : flagWeightsSatisfy R x) (h' : flagWeightsSatisfy R y) : flagWeightsSatisfy (F R) (x + y) := alg_bound_mono (bounded_add4 h h' (b2 b)) (tensor_pow_iterate_le_growth g b)
theorem height_bound_mul (h : flagWeightsSatisfy R x) (h' : flagWeightsSatisfy R y) : flagWeightsSatisfy (F R) (x * y) := alg_bound_mono (bounded_mul6 h h' (b2 b)) (tensor_pow_iterate_le_growth g b)
theorem height_bound_sub (h : flagWeightsSatisfy R x) (h' : flagWeightsSatisfy R y) : flagWeightsSatisfy (F R) (x - y) := by
  have := bounded_add4 (alg_bound_mono h (ground_le_iterated_scale 4 R)) (bounded_mul6 (of_int_cast_abs_le (c := -1) (by simpa using b2 b (k := 1)) (b2 b)) h' (b2 b)) ((b2 b).trans (ground_le_iterated_scale 4 R))
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact alg_bound_mono this (tensor_pow_iterate_le_growth g b (k := 8))
theorem height_bound_neg (h : flagWeightsSatisfy R x) : flagWeightsSatisfy (F R) (-x) := zero_sub x ▸ height_bound_sub g b (bounded_zero3 (b2 b)) h
theorem height_bound_sum {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, flagWeightsSatisfy R (f a)) : flagWeightsSatisfy (F R) (∑ a ∈ s, f a) := alg_bound_mono (bounded_sum4 c h) (tensor_pow_iterate_le_growth g b)
theorem height_bound_prod {s : Finset ι} {f : ι → K} (c : #s ≤ R) (h : ∀ a ∈ s, flagWeightsSatisfy R (f a)) : flagWeightsSatisfy (F R) (∏ a ∈ s, f a) := alg_bound_mono (bounded_prod3 c h) (tensor_pow_iterate_le_growth g b)
theorem height_bound_sum_mul {s : Finset ι} {u v : ι → K} (c : #s ≤ R) (h : IsIrreducibleClosed R u) (h' : IsIrreducibleClosed R v) : flagWeightsSatisfy (F R) (∑ a ∈ s, u a * v a) :=
  alg_bound_mono (bounded_sum4 (c.trans (ground_le_iterated_scale 4 R)) fun a _ => bounded_mul6 (h a) (h' a) (b2 b)) (tensor_pow_iterate_le_growth g b (k := 8))
theorem vector_height_bound_sum {s : Finset ι} {f : ι → σ → K} (c : #s ≤ R) (h : ∀ a ∈ s, IsIrreducibleClosed R (f a)) : IsIrreducibleClosed (F R) (∑ a ∈ s, f a) := fun i =>
  (Finset.sum_apply i s f).symm ▸ height_bound_sum g b c fun a m => h a m i
theorem matrix_height_bound_sum {s : Finset ι} {f : ι → Matrix σ τ K} (c : #s ≤ R) (h : ∀ a ∈ s, Condition R (f a)) : Condition (F R) (∑ a ∈ s, f a) := fun i j =>
  (Matrix.sum_apply i j s f).symm ▸ height_bound_sum g b c fun a m => h a m i j
theorem vector_height_bound_mul_vec [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {v : τ → K} (h : Condition R M) (h' : IsIrreducibleClosed R v) : IsIrreducibleClosed (F R) (M *ᵥ v) :=
  fun i => height_bound_sum_mul g b c (h i) h'
theorem matrix_height_bound_mul [Fintype τ] (c : Fintype.card τ ≤ R) {M : Matrix σ τ K} {N : Matrix τ υ K} (h : Condition R M) (h' : Condition R N) : Condition (F R) (M * N) :=
  fun i j => height_bound_sum_mul g b c (h i) (h' · j)
theorem height_bound_det [Fintype τ] [DecidableEq τ] (c : Fintype.card τ ≤ R) {M : Matrix τ τ K} (h : Condition R M) : flagWeightsSatisfy (F R) M.det := by
  rw [det_apply']
  refine alg_bound_mono (bounded_sum4 (R := scale2^[8] R) ?_ fun p _ => bounded_mul6 (of_int_cast_abs_le ?_ ((b2 b).trans (ground_le_iterated_scale 4 R))) (bounded_prod3 c fun i _ => h _ i)
    ((b2 b).trans (ground_le_iterated_scale 4 R))) (tensor_pow_iterate_le_growth g b (k := 12))
  · rw [card_univ, Fintype.card_perm]
    exact ((Nat.factorial_le c).trans (factorial_le_tensorPow R)).trans (iterated_scale_mono (k := 1) (by omega) R)
  · rw [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)]
    exact Int.ofNat_le.2 ((b2 b (k := 1)).trans (ground_le_iterated_scale 4 R))
theorem three_pow_le_growth (h : k ≤ R) : 3 ^ k ≤ F R := (twice_pow_le ((b2 b).trans (Nat.le_add_right _ _)) (h.trans (Nat.le_add_right _ _))).trans (tensor_pow_iterate_le_growth g b (k := 1))
theorem add_le_ground (h : k ≤ R) (h' : n ≤ R) : k + n ≤ F R := le_trans (show _ ≤ scale2 R by nlinarith [square_le_bound R]) (tensor_pow_iterate_le_growth g b (k := 1))
omit b
theorem matrix_height_bound_ad (s : BoxRow R L) {v : Vec2 n K} (h : IsIrreducibleClosed R v) : Condition (F R) (ad L K v) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact height_bound_sum_mul g s.1 ((card_fin n).trans_le s.2.1) h fun a => of_int_cast_abs_le (s.2.2 a i j) (b2 s.1)
theorem vector_height_bound_lie_bracket (s : BoxRow R L) {v w : Vec2 n K} (h : IsIrreducibleClosed R v) (h' : IsIrreducibleClosed R w) : IsIrreducibleClosed (F (F R)) (ad L K v *ᵥ w) :=
  vector_height_bound_mul_vec g (exists_model_with_given_periods g s.1) (((Fintype.card_fin n).trans_le s.2.1).trans (self_le_ground g R)) (matrix_height_bound_ad g s h) (h'.mono (self_le_ground g R))
theorem matrix_height_bound_killing (s : BoxRow R L) : Condition (F^[3] R) (killingMatrix2 L K) := fun i j => by
  have c := fun k => ((Fintype.card_fin n).trans_le s.2.1).trans (up g R 0 k)
  have := PureShimura2.L.killing_eq_trace_ad_mul (L := L) (R := K) (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_single_one] at this
  exact (show killingMatrix2 L K i j = _ from this) ▸ height_bound_sum g (large_growth_iterate g s.1 2) (c 2) fun a _ =>
    matrix_height_bound_mul g (exists_model_with_given_periods g s.1) (c 1) (matrix_height_bound_ad g s (height_bound_single_one s.1 i)) (matrix_height_bound_ad g s (height_bound_single_one s.1 j)) a a
end
theorem bounded_span_of_matrix_range {m : ℕ} {φ : Matrix (Fin n) (Fin m) ℚ} (h : ReducedFourVertexData R φ) : hasBoundedSpanningSet R (LinearMap.range φ.mulVecLin) :=
  (range_mulVecLin φ).le.trans (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨Pi.single j 1, mulVec_single_one φ j⟩, (h · j)⟩))

end PureShimuraBounds2.LatticeExpressionJoinBound
