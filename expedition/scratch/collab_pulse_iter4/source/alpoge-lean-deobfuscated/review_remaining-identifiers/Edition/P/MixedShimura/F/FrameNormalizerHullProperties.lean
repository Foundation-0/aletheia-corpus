/- Reading edition
Derives from a frame of structural inputs that normalizer hulls are admissible, complex
structures restrict compatibly, actions compose and invert, and parabolic elements in hull
normalizers lie in the hull.
-/

import P.MixedShimura.M.MatrixCastsAndLowProjections
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

structure Frame2 : Prop where
  (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (hPullCompat : MumfordTateAlgebraStatement) (auxInput6 : ConjugationTransportStatement) (extInput : WeaklySpecialLatticeStatement) (hRegular18 : ProductCompatibilityStatement)
section
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]
omit [Algebra ℚ K] in
theorem cast_lowProjection : cast2 K (lowProjection g r ℚ) = lowProjection g r K := lowProjection_map (Rat.castHom K)
omit [Algebra ℚ K] in
theorem cast_highProjection : cast2 K (pp g r ℚ) = pp g r K := highProjection_map (Rat.castHom K)
omit [Algebra ℚ K] in
theorem infSymplectic_cast {G : ℕ} {A : MatrixFamily G ℚ} (h : IsInfinitesimallySymplectic A) : IsInfinitesimallySymplectic (cast2 K A) := by
  have := congrArg (cast2 K) h
  rwa [cast_add6, cast_mul5, cast_mul5, cast_J, cast_zero7] at this
omit [CharZero K] in
theorem infinitesimal_symplectic_map {G : ℕ} {Y : MatrixFamily G K} (h : IsInfinitesimallySymplectic Y) (l : K →ₗ[ℚ] ℚ) : IsInfinitesimallySymplectic (Y.map l) := by
  have := congrArg (fun M : MatrixFamily G K => M.map l) h
  simp only [← cast_J (K := K), map_add_linear, map_rat_cast_matrix_mul, map_mul_rat_cast2, Matrix.map_zero _ (map_zero l)] at this
  exact this
omit [Algebra ℚ K] in
theorem IsSymplecticLieWithLowScalar.cast2 {c : ℚ} {A : MatrixFamily (g + r) ℚ} (h : IsSymplecticLieWithLowScalar c A) : IsSymplecticLieWithLowScalar (c : K) (cast2 K A) :=
  ⟨infSymplectic_cast h.1, by rw [← cast_lowProjection, ← cast_mul5, h.2, cast_smul3]⟩
theorem IsSymplecticLieWithLowScalar.zero_add_shift_eq_mixed_add_zero {c : K} {Y : MatrixFamily (g + r) K} (h : IsSymplecticLieWithLowScalar c Y) (l : K →ₗ[ℚ] ℚ) : IsSymplecticLieWithLowScalar (l c) (Y.map l) :=
  ⟨infinitesimal_symplectic_map h.1 l, by rw [← map_mul_rat_cast2, cast_lowProjection, h.2, ← cast_lowProjection, map_smul_cast]⟩
end
def symplecticLowScalarLie (g r : ℕ) : Lie (g + r) := lieOfPredicate (fun A => ∃ c, IsSymplecticLieWithLowScalar c A) ⟨0, lowEigen_zero⟩ (fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.add k⟩)
  (fun c _ ⟨_, h⟩ => ⟨_, h.smul c⟩) fun _ _ ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.monoElt k⟩
theorem mem_beta_iff {𝔲 : Sub r} {T : CoordinateFamily (g + r)} {A : MatrixFamily (g + r) ℚ} :
    A ∈ beta2 𝔲 T ↔ (∀ b ∈ specialHull 𝔲 T, A * b - b * A ∈ specialHull 𝔲 T) ∧ IsParabolicInfinitesimal A :=
  (LieSubalgebra.mem_inf _ _ _).trans (and_congr mem_normalizer_iff3 ⟨fun h => block_condition_iff_decomposition.2
    (LieSubalgebra.lieSpan_le (K := symplecticLowScalarLie g r).2 (fun _ h => block_condition_iff_decomposition.1 h) h), fun h => LieSubalgebra.subset_lieSpan h⟩)
theorem mem_complexification_iff_forall_linear_map {G : ℕ} {𝔩 : Lie G} {Y : MatrixFamily G ℂ} : Y ∈ MixedShimura2.degreeBlock 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  mem_base_change_iff_forall_linear_map (U := 𝔩.toSubmodule)
theorem rat_cast_mem_complexification {G : ℕ} {𝔩 : Lie G} {A : MatrixFamily G ℚ} (h : A ∈ 𝔩) : cast2 ℂ A ∈ MixedShimura2.degreeBlock 𝔩 := rat_cast_mem_base_change (U := 𝔩.toSubmodule) h
theorem complexification_mono {G : ℕ} {𝔩 liePrime : Lie G} (h : 𝔩 ≤ liePrime) : MixedShimura2.degreeBlock 𝔩 ≤ MixedShimura2.degreeBlock liePrime := Submodule.span_mono (Set.image_mono h)
theorem commutator_mem_complexification2 {G : ℕ} {U V W : Lie G} (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) :
    ∀ Y ∈ MixedShimura2.degreeBlock U, ∀ Z ∈ MixedShimura2.degreeBlock V, Y * Z - Z * Y ∈ MixedShimura2.degreeBlock W :=
  commutator_mem_span (U := U.toSubmodule) (V := V.toSubmodule) (W := W.toSubmodule) h
theorem exists_lowEigen_of_complex_span {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) {Y : MatrixFamily (g + r) ℂ} (hY : Y ∈ MixedShimura2.degreeBlock 𝔩) : ∃ c, IsSymplecticLieWithLowScalar c Y := by
  induction hY using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; obtain ⟨c, hc⟩ := block_condition_iff_decomposition.1 (h A hA); exact ⟨_, hc.cast2⟩
  | zero => exact ⟨0, lowEigen_zero⟩
  | add x y _ _ hx hy => exact ⟨_, hx.choose_spec.add hy.choose_spec⟩
  | smul a x _ hx => exact ⟨_, hx.choose_spec.smul a⟩
theorem parabolic_conj {A : MatrixFamily (g + r) ℚ} (h : IsParabolicInfinitesimal A) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : IsParabolicInfinitesimal (conjAction3 ℚ γ A) :=
  block_condition_iff_decomposition.2 ((block_condition_iff_decomposition.1 h).imp fun _ h => h.conjugate_of_fixes_low_vectors k)
theorem real_cast_mul {m n k : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n k ℝ) : local_rules (A * B) = local_rules A * local_rules B :=
  Matrix.map_mul (f := ofRealHom)
theorem real_cast_sub {m n : Type} (A B : Matrix m n ℝ) : local_rules (A - B) = local_rules A - local_rules B := by ext; simp [local_rules]
theorem complexify_cast {m n : Type} (A : Matrix m n ℚ) : local_rules (cast2 ℝ A) = cast2 ℂ A := by ext; simp [local_rules]
theorem complexify_conj {G : ℕ} (γ : SubFamily G) (A : MatrixFamily G ℝ) : local_rules (conjAction3 ℝ γ A) = conjAction3 ℂ γ (local_rules A) := by
  rw [conjAction3, real_cast_mul, real_cast_mul, ← cast_intMatrix2 (K := ℝ) γ, ← cast_intMatrix2 (K := ℝ) γ⁻¹, complexify_cast, complexify_cast, cast_intMatrix2, cast_intMatrix2]; rfl

namespace Frame2
variable (F : Frame2) {T : CoordinateFamily (g + r)} {𝔲 : Sub r}
include F
theorem partner_admissible (h : T ∈ siegelBlockMatrices g r) : MixedShimura2.IsAdmissibleExtension (MixedShimura2.partner T) T := ((F.hPullCompat g r).2.2 T h).1
theorem partner_le_of_graph_mem_complexification (h : T ∈ siegelBlockMatrices g r) {𝔥 : Lie (g + r)} (k : inducedMap T ∈ MixedShimura2.degreeBlock 𝔥) : MixedShimura2.partner T ≤ 𝔥 := ((F.hPullCompat g r).2.2 T h).2.1 𝔥 k
theorem generated_lie_admissible (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) : MixedShimura2.IsAdmissibleExtension (specialHull 𝔲 T) T := (((F.hPullCompat g r).2.2 T h).2.2.2.2.2 𝔲 u).1
theorem compatible_of_admissible2 {𝔥 : Lie (g + r)} (h : MixedShimura2.IsAdmissibleExtension 𝔥 T) : MixedShimura2.TorsionMatrixCompatibility 𝔥 T := (((F.hPullCompat g r).2.2 T h.1).2.2.1 𝔥 h).1
theorem compatible_iff_partner_le_normalizer (h : T ∈ siegelBlockMatrices g r) {𝔩 : Lie (g + r)} (k : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : MixedShimura2.TorsionMatrixCompatibility 𝔩 T ↔ MixedShimura2.partner T ≤ 𝔩.normalizer :=
  ((F.hPullCompat g r).2.2 T h).2.2.2.1 𝔩 k
theorem complexStructure_lowEigen (h : T ∈ siegelBlockMatrices g r) : IsSymplecticLieWithLowScalar (-I) (inducedMap T) :=
  ⟨(exists_lowEigen_of_complex_span (F.partner_admissible h).2.1 (F.partner_admissible h).2.2).choose_spec.1, mul_vec_low_iff_mul_low_projection.1 (((F.hPullData g r T h).2.1 _).2 rfl).2.2⟩
theorem graph_mul_self_eq_neg_one (h : T ∈ siegelBlockMatrices g r) : inducedMap T * inducedMap T = -1 := by
  have d := (F.hPullData g r T h).1.isUnit
  have e : (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg, fromBlocks_multiply]; simp [smul_smul]
  unfold inducedMap
  generalize (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) = D at e
  linear_combination (norm := noncomm_ring) periodBasisMatrix T * D * nonsing_inv_mul _ d * D * (periodBasisMatrix T)⁻¹ + periodBasisMatrix T * e * (periodBasisMatrix T)⁻¹
    - mul_nonsing_inv _ d
theorem projection_frame {R : Type} [Field R] (c : R) (a : MatrixFamily g R) (v : MixedShimura2.IsPowerProductForm g r R) (S : ReducedFourVertexData r R) : castBlock (toSubmodule2 c a v S) = a :=
  ((F.m1 g r).1 R c c c a a v v S S).2.2.1
theorem restrict_complexStructure (h : T ∈ siegelBlockMatrices g r) : castBlock (inducedMap T) = local_rules (hcLe2 (tau2 T)) := by rw [(F.hPullData g r T h).2.2.1, F.projection_frame]
theorem matrix_condition_of_fixes_low_vectors {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : IsLowFixingSymplectic (intToRat γ.1) := ((F.rho_inv_mul_rho g r).2.2.1 γ k).1
theorem arithmetic_action_of_mem {G : ℕ} (γ : MatrixFamily G ℤ) (τ : CoordinateFamily G) : act2 γ τ = rationalSymplecticAction (intToRat γ) τ := (F.routing_lower_bound G).1 γ τ
theorem action_mem_and_complexStructure (h : T ∈ siegelBlockMatrices g r) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) :
    act2 γ.1 T ∈ siegelBlockMatrices g r ∧ inducedMap (act2 γ.1 T) = conjAction3 ℂ γ (inducedMap T) := by
  obtain ⟨a, b, -⟩ := (F.hPullData g r T h).2.2.2 _ (F.matrix_condition_of_fixes_low_vectors k)
  rw [F.arithmetic_action_of_mem, b, show MixedShimura2.toC (intToRat γ.1) = repMatrix ℂ γ from cast_intMatrix2 γ, castMatrix_inv_eq]
  exact ⟨a, rfl⟩
theorem action_mul12 (h : T ∈ siegelBlockMatrices g r) {γ δ : SubFamily (g + r)} (k : FixesLowVectors γ) (k' : FixesLowVectors δ) :
    act2 (γ * δ).1 T = act2 γ.1 (act2 δ.1 T) := by
  rw [F.arithmetic_action_of_mem, F.arithmetic_action_of_mem, F.arithmetic_action_of_mem, Submonoid.coe_mul, uniformHeightOrSubspace.G.rat_matrix_mul]
  exact ((F.hPullData g r T h).2.2.2 _ (F.matrix_condition_of_fixes_low_vectors k')).2.2 _ (F.matrix_condition_of_fixes_low_vectors k)
theorem action_inv_cancel (h : T ∈ siegelBlockMatrices g r) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : act2 (γ⁻¹).1 (act2 γ.1 T) = T := by
  rw [← F.action_mul12 h (fixes_low_inv k) k, inv_mul_cancel, uniformHeightOrSubspace.G.arithmeticAction_one_apply F.routing_lower_bound]
theorem tau_arithmetic_action2 (h : T ∈ siegelBlockMatrices g r) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) {γ₀ : SubFamily g} (e : γ₀.1 = castBlock γ.1) :
    tau2 (act2 γ.1 T) = act2 γ₀.1 (tau2 T) := by
  obtain ⟨a, b⟩ := F.action_mem_and_complexStructure h k
  obtain ⟨c, d⟩ := siegel_action_mem_and_equivariant F.routing_lower_bound γ₀ (τ := tau2 T) h.2
  refine (F.l1 g).2.1 a.2 c (Matrix.map_injective ofReal_injective ?_)
  change local_rules (hcLe2 (tau2 _)) = local_rules _
  rw [← F.restrict_complexStructure a, b, restrict_conj (F.complexStructure_lowEigen h) k e, F.restrict_complexStructure h, d, complexify_conj]
theorem continuousOn_complexStructure2 : ContinuousOn inducedMap (siegelBlockMatrices g r) := fun T h => by
  have c1 : Continuous (periodGraphInclusion : CoordinateFamily (g + r) → _) := continuous_matrix fun a b => by
    rcases a with a | a
    · exact continuous_id.matrix_elem a b
    · exact continuous_const
  have c2 : Continuous (periodBasisMatrix : CoordinateFamily (g + r) → _) := continuous_matrix fun a b => by
    rcases b with b | b
    · exact c1.matrix_elem a b
    · induction b using Fin.addCases with
      | left b => simpa [periodBasisMatrix] using (c1.matrix_elem a (Fin.castAdd r b)).star
      | right b => simpa [periodBasisMatrix] using continuous_const
  have e : (fun T : CoordinateFamily (g + r) => (periodBasisMatrix T)⁻¹) = fun T => ((periodBasisMatrix T).det)⁻¹ • (periodBasisMatrix T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hContInv : ContinuousAt (fun T : CoordinateFamily (g + r) => (periodBasisMatrix T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ (F.hPullData g r T h).1).smul c2.matrix_adjugate.continuousAt
  exact ((c2.continuousAt.mul continuousAt_const).mul hContInv).continuousWithinAt
theorem exists_frame_decomposition {R : Type} [Field R] {c : R} {A : MatrixFamily (g + r) R} (h : IsSymplecticLieWithLowScalar c A) :
    ∃ (v : MixedShimura2.IsPowerProductForm g r R) (S : ReducedFourVertexData r R), IsInfinitesimallySymplectic (castBlock A) ∧ S.IsSymm ∧ A = toSubmodule2 (-c) (castBlock A) v S := by
  obtain ⟨a, v, S, h1, h2, h3⟩ := ((F.m1 g r).2.1 R A (-c)).1 ⟨h.1, by rw [neg_neg]; exact mul_vec_low_iff_mul_low_projection.2 h.2⟩
  have : castBlock A = a := by rw [h3, F.projection_frame]
  exact ⟨v, S, this ▸ h1, h2, this ▸ h3⟩
theorem frame_commutator {R : Type} [Field R] (c c' : R) {a a' : MatrixFamily g R} (v v' : MixedShimura2.IsPowerProductForm g r R) (S S' : ReducedFourVertexData r R) (h : IsInfinitesimallySymplectic a)
    (h' : IsInfinitesimallySymplectic a') : toSubmodule2 c a v S * toSubmodule2 c' a' v' S' - toSubmodule2 c' a' v' S' * toSubmodule2 c a v S =
      toSubmodule2 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (scaledBoxBudget v v' + (2 * c') • S - (2 * c) • S') :=
  ((F.m1 g r).1 R c c' c a a' v v' S S').2.2.2.2 h h'
theorem commutator_mem_unipotent_hull {A u : MatrixFamily (g + r) ℚ} (h : IsParabolicInfinitesimal A) (hu : u ∈ modular_uniform_below_budget g 𝔲) : A * u - u * A ∈ modular_uniform_below_budget g 𝔲 := by
  obtain ⟨c, h⟩ := block_condition_iff_decomposition.1 h
  obtain ⟨v, S, h1, -, h3⟩ := F.exists_frame_decomposition h
  obtain ⟨S', k, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 u).1 hu
  refine ((F.m1 g r).2.2.1 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ k, ?_⟩
  rw [h3, F.frame_commutator _ _ _ _ _ _ h1 infinitesimal_symplectic_zero]
  simp [scaledBoxBudget]
theorem lie_le_beta (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) : specialHull 𝔲 T ≤ beta2 𝔲 T := fun A hA =>
  mem_beta_iff.2 ⟨fun _ hb => commutator_mem hA hb, (F.generated_lie_admissible h u).2.1 A hA⟩
theorem normalizer_hull_admissible (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) : MixedShimura2.IsAdmissibleExtension (beta2 𝔲 T) T :=
  ⟨h, fun _ hA => (mem_beta_iff.1 hA).2, complexification_mono (F.lie_le_beta h u) (F.generated_lie_admissible h u).2.2⟩
theorem commutator_complexStructure_mem (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) {Y : MatrixFamily (g + r) ℂ} (k : Y ∈ MixedShimura2.degreeBlock (beta2 𝔲 T)) :
    Y * inducedMap T - inducedMap T * Y ∈ MixedShimura2.degreeBlock (specialHull 𝔲 T) := commutator_mem_complexification2 (fun _ hA => (mem_beta_iff.1 hA).1) Y k _ (F.generated_lie_admissible h u).2.2
theorem mem_normalizer_hull_of_commutator (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) {A : MatrixFamily (g + r) ℚ} (hA : IsParabolicInfinitesimal A)
    (k : cast2 ℂ A * inducedMap T - inducedMap T * cast2 ℂ A ∈ MixedShimura2.degreeBlock (beta2 𝔲 T)) : A ∈ beta2 𝔲 T := by
  have hFk := F.commutator_complexStructure_mem h u (complexification_mono (F.lie_le_beta h u) (F.commutator_complexStructure_mem h u k))
  have hCommMem : cast2 ℂ A * inducedMap T - inducedMap T * cast2 ℂ A ∈ MixedShimura2.degreeBlock (specialHull 𝔲 T) := by
    refine (Submodule.smul_mem_iff _ (show ((4 : ℕ) : ℂ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert neg_mem hFk using 1
    have s := F.graph_mul_self_eq_neg_one h
    generalize inducedMap T = j at *
    generalize cast2 ℂ A = a
    linear_combination (norm := noncomm_ring) a * j * s - 3 * j * a * s + 3 * s * a * j - s * j * a
  have : specialHull 𝔲 T ≤ intStep A (specialHull 𝔲 T) := sup_le (F.partner_le_of_graph_mem_complexification h (mem_base_change_of_commutator_mem (F.generated_lie_admissible h u).2.2 hCommMem)) fun x hx =>
    ⟨(le_sup_right : modular_uniform_below_budget g 𝔲 ≤ specialHull 𝔲 T) hx, (le_sup_right : modular_uniform_below_budget g 𝔲 ≤ specialHull 𝔲 T) (F.commutator_mem_unipotent_hull hA hx)⟩
  exact mem_beta_iff.2 ⟨fun b hb => (this hb).2, hA⟩
theorem mem_of_mem_normalizer (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) {A : MatrixFamily (g + r) ℚ} (hA : IsParabolicInfinitesimal A) (k : A ∈ (beta2 𝔲 T).normalizer) :
    A ∈ beta2 𝔲 T := F.mem_normalizer_hull_of_commutator h u hA (commutator_mem_complexification2 (fun _ hA => mem_normalizer_iff3.1 hA) _ (rat_cast_mem_complexification k) _ (F.normalizer_hull_admissible h u).2.2)
theorem weaklySpecial_subset_hull (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) : MixedShimura2.lieLocus (beta2 𝔲 T) T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T := by
  refine ((F.extInput g r _ T (F.compatible_of_admissible2 (F.normalizer_hull_admissible h u))).2.2.2.1 _ (F.compatible_of_admissible2 (F.generated_lie_admissible h u))).2.2.2.1.2 ?_
  rw [inf_eq_right.2 (F.lie_le_beta h u)]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have r1 : inducedMap T * periodGraphInclusion T = I • periodGraphInclusion T := (((F.hPullData g r T h).2.1 _).2 rfl).1
  have e : periodGraphQuotient T = (periodGraphInclusion T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [periodGraphInclusion, transpose_fromRows, h.1.eq, J, fromCols_mul_fromBlocks]; simp [periodGraphQuotient]
  have r2 : periodGraphQuotient T * inducedMap T = -(I • periodGraphQuotient T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (F.complexStructure_lowEigen h).1, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← transpose_mul, r1, transpose_smul, Matrix.smul_mul]
  let f : MatrixFamily (g + r) ℂ →ₗ[ℂ] CoordinateFamily (g + r) :=
    ⟨⟨fun Y => periodGraphQuotient T * Y * periodGraphInclusion T, fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩
  have k : periodGraphQuotient T * (cast2 ℂ A * inducedMap T - inducedMap T * cast2 ℂ A) * periodGraphInclusion T ∈ lieTangentSubspace (specialHull 𝔲 T) T :=
    span_induction_cast (U := (specialHull 𝔲 T).toSubmodule) f (lieTangentSubspace (specialHull 𝔲 T) T) (fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩) _ (F.commutator_complexStructure_mem h u (rat_cast_mem_complexification hA))
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc _ (inducedMap T), r2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (inducedMap T), r1,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul] at k
  exact (Submodule.smul_mem_iff _ (by simp [← two_mul])).1 k
theorem conj_transport_special_hull (h : T ∈ siegelBlockMatrices g r) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : Siegel2.HasBoundedDuplicationModel (intToRat γ.1) (specialHull 𝔲 T) (specialHull 𝔲 (act2 γ.1 T)) := by
  rw [F.arithmetic_action_of_mem]; exact (F.auxInput6 g r _ (F.matrix_condition_of_fixes_low_vectors k)).2.2.1 𝔲 T h
theorem conj_normalizer_hull (h : T ∈ siegelBlockMatrices g r) {γ : SubFamily (g + r)} (k : FixesLowVectors γ) : Siegel2.HasBoundedDuplicationModel (intToRat γ.1) (beta2 𝔲 T) (beta2 𝔲 (act2 γ.1 T)) := by
  have c := mem_iff_conj_mem_of_transport (F.conj_transport_special_hull (𝔲 := 𝔲) h k)
  refine conjugates_of_mem_iff fun A => ?_
  rw [mem_beta_iff, mem_beta_iff]
  refine ⟨fun ⟨a, b⟩ => ⟨fun x hx => ?_, parabolic_conj b k⟩, fun ⟨a, b⟩ => ⟨fun x hx => ?_, ?_⟩⟩
  · have := (c _).1 (a (conjAction3 ℚ γ⁻¹ x) ((c _).2 (by rwa [conjAct_conjAct_inv])))
    rwa [conj_commutator, conjAct_conjAct_inv] at this
  · rw [c, conj_commutator]; exact a _ ((c x).1 hx)
  · have := parabolic_conj b (fixes_low_inv k)
    rwa [conjAct_inv_conjAct] at this
theorem exists_neg_one_low_scalar_in_partner (h : T ∈ siegelBlockMatrices g r) : ∃ w ∈ MixedShimura2.partner T, IsSymplecticLieWithLowScalar (-1) w ∧ castBlock w = 0 := by
  obtain ⟨l, hl⟩ := exists_rat_functional_one ℝ
  refine ⟨_, mem_complexification_iff_forall_linear_map.1 (F.partner_admissible h).2.2 (l ∘ₗ imLm.restrictScalars ℚ), ?_, ?_⟩
  · have := (F.complexStructure_lowEigen h).zero_add_shift_eq_mixed_add_zero (l ∘ₗ imLm.restrictScalars ℚ)
    simpa [hl] using this
  · change (castBlock (inducedMap T)).map (l ∘ₗ imLm.restrictScalars ℚ) = (0 : MatrixFamily g ℚ)
    rw [F.restrict_complexStructure h]; ext; simp [local_rules]
end Frame2

end MixedShimura2.Special2.G
