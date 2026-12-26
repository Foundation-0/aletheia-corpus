/- Reading edition
Constructs block-diagonal and restricted Lie subalgebras and proves membership transfers,
inclusion of hulls in restricted algebras, block-matrix linearity, and existence of
central elements and symmetric partners.
-/

import P.MixedShimura.U.UnipotentConjugationSpans
import P.MixedShimura.B.BoundedIntegralIdempotents
import P.MixedShimura.P.ProductActionsOnSiegelPairs
import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def blockDiagonalPreimageLie (𝔪 : Lie (g + r)) : Lie ((g + g) + (r + r)) := lieOfPredicate (fun Y => block3 false true Y = 0 ∧ block3 true false Y = 0 ∧
    block3 true true Y ∈ 𝔪) ⟨rfl, rfl, zero_mem _⟩
  (fun a b h k => by
    simp only [block_add, h.1, h.2.1, k.1, k.2.1, add_zero, true_and]; exact add_mem h.2.2 k.2.2)
  (fun c a h => by simp only [block_smul, h.1, h.2.1, smul_zero, true_and]; exact 𝔪.smul_mem c h.2.2)
  fun a b h k => by
    simp only [block_sub, block_mul, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and]
    exact commutator_mem h.2.2 k.2.2
theorem corner_mem_of_blockDiagonal {𝔪 : Lie (g + r)} {Y} (h : Y ∈ MixedShimura2.degreeBlock (blockDiagonalPreimageLie 𝔪)) : block3 true true Y ∈ MixedShimura2.degreeBlock 𝔪 :=
  mem_complexification_iff_forall_linear_map.2 fun l => (mem_complexification_iff_forall_linear_map.1 h l).2.2
def projectionPreimageLie (r : ℕ) (𝔪 : Lie g) : Lie (g + r) := lieOfPredicate (fun A => (∃ c, IsSymplecticLieWithLowScalar c A) ∧ castBlock A ∈ 𝔪) ⟨⟨0, lowEigen_zero⟩, zero_mem _⟩
  (fun _ _ h k => ⟨add_mem (S := Lie _) (s := symplecticLowScalarLie g r) h.1 k.1, add_mem h.2 k.2⟩)
  (fun c _ h => ⟨(symplecticLowScalarLie g r).smul_mem c h.1, 𝔪.smul_mem c h.2⟩)
  fun _ _ ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, a.monoElt b⟩, by rw [restrict_sub, restrict_mul_of_lowEigen a b, restrict_mul_of_lowEigen b a]; exact commutator_mem h k⟩
theorem restrict_mem_realSpan {𝔪 : Lie g} {Y : MatrixFamily (g + r) ℂ} {X : MatrixFamily g ℝ} (h : Y ∈ MixedShimura2.degreeBlock (projectionPreimageLie r 𝔪)) (e : castBlock Y = local_rules X) : X ∈ project2 𝔪 :=
  (real_cast_mem_complex_span_iff (U := 𝔪.toSubmodule)).1 (e ▸ mem_base_change_iff_forall_linear_map.2 fun l => (mem_complexification_iff_forall_linear_map.1 h l).2)
theorem conj_relation_inv {G : ℕ} {α : MatrixFamily G ℚ} (d : IsUnit α.det) {a b : Lie G} (h : Siegel2.HasBoundedDuplicationModel α a b) : Siegel2.HasBoundedDuplicationModel α⁻¹ b a := fun A => by
  rw [h, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one]
theorem symmetricSpan_isSymm : depth4 (symmetricSpan r) := fun S hS => by
  induction hS using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
namespace Frame2
variable (F : Frame2) {T : CoordinateFamily (g + r)} {𝔲 : Sub r}
include F
theorem consequence_of_common_and_shared (bounded_lie_generators_holds : BoundedLieGeneratorsStatement) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (a : Bool → CoordinateFamily (g + r)) (N : ℕ), (∀ j, IsReducedMixedPoint c (a j)) →
    SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) N → ∃ 𝔮, SizeAtMost2 𝔮 ((N + 2) ^ e) ∧ MixedShimura2.partner (a true) ≤ 𝔮 ∧ 𝔮 ≤ beta2 ⊥ (a true) ∧
      ∀ T : Bool → CoordinateFamily (g + r), (∀ j, T j ∈ siegelBlockMatrices g r) → MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 T) → inducedMap (T true) ∈ MixedShimura2.degreeBlock (MixedShimura2.partner (a true)) := by
  obtain ⟨e, bounded_lie_generators_holds⟩ := bounded_lie_generators_holds (g + g) (r + r) c hc
  refine ⟨e, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.product_mem_and_graph_eq fun j => (ha j).1
  have ad := F.normalizer_hull_admissible m bot_is_symmetric
  obtain ⟨h, _, h1, h2, -⟩ := bounded_lie_generators_holds _ _ N (((F.hRegular18 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have b1 : inducedMap (pairedProduct2 a) ∈ MixedShimura2.degreeBlock (blockDiagonalPreimageLie (MixedShimura2.partner (a true))) := mem_complexification_iff_forall_linear_map.2 fun l => by
    rw [gb, map_paired_matrix _ (map_zero l)]
    exact ⟨block_diag _ _ _, block_diag _ _ _, by rw [block_diag, if_pos rfl]; exact mem_complexification_iff_forall_linear_map.1 (F.partner_admissible (ha true).1).2.2 l⟩
  have b2 : specialHull ⊥ (pairedProduct2 a) ≤ blockDiagonalPreimageLie (MixedShimura2.partner (a true)) := sup_le (F.partner_le_of_graph_mem_complexification m b1) (lie_span_bot_le _)
  let 𝔮 : Lie (g + r) := lieOfPredicate (fun A => ∃ Y ∈ beta2 ⊥ (pairedProduct2 a) ⊓ blockDiagonalPreimageLie ⊤, block3 true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, commutator_mem h k, by rw [block_sub, block_mul, block_mul, h.2.1, k.2.1]; simp⟩)
  have hFormMem : ∀ Y ∈ beta2 ⊥ (pairedProduct2 a), block3 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨hSpan31, y2⟩ := mem_beta_iff.1 hY
    obtain ⟨d, y2⟩ := block_condition_iff_decomposition.1 y2
    refine ⟨pairedConstruction fun j => block3 j j Y, ⟨mem_beta_iff.2 ⟨fun b hb => ?_, block_condition_iff_decomposition.2 ⟨d, analytic_cover_diag y2.block3⟩⟩, block_diag _ _ _, block_diag _ _ _,
      trivial⟩, block_diag _ _ _⟩
    obtain ⟨hAdjoint, hKAddTwo, -⟩ := b2 hb
    obtain ⟨hLower, hUpper, -⟩ := b2 (hSpan31 b hb)
    refine (congrArg (· ∈ specialHull ⊥ (pairedProduct2 a)) (ext_of_blocks fun s t => ?_)).mpr (hSpan31 b hb)
    rw [block_sub, block_diag_mul2, block_mul_diag]
    cases s <;> cases t
    · rw [block_sub, block_mul, block_mul, hAdjoint, hKAddTwo]; simp
    · rw [hAdjoint, hLower]; simp
    · rw [hKAddTwo, hUpper]; simp
    · rw [block_sub, block_mul, block_mul, hAdjoint, hKAddTwo]; simp
  refine ⟨𝔮, ⟨1, fixes_low_vectors_one, ?_⟩, F.partner_le_of_graph_mem_complexification (ha true).1 (mem_complexification_iff_forall_linear_map.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have hSpan31 : Y ∈ Submodule.span ℚ (Set.range fun k => intToRat (h k)) := mem_of_cast_mem_span (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact rat_cast_mem_base_change (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (rat_cast_mem_complexification hY.1)))
    refine (Submodule.mem_comap (f := blockLinear true true)).1 (Submodule.span_le.2 ?_ hSpan31)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨hFormMem _ (mem_of_cast_mem_span (K := ℂ) (U := (beta2 ⊥ (pairedProduct2 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), block3 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (conjAct_one _).symm⟩
  · have := hFormMem _ (mem_complexification_iff_forall_linear_map.1 ad.2.2 l)
    rwa [gb, map_paired_matrix _ (map_zero l), block_diag, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := corner_mem_of_blockDiagonal (complexification_mono b2 (F.commutator_complexStructure_mem m bot_is_symmetric (rat_cast_mem_complexification hY.1)))
    rw [gb, block_sub, block_diag_mul2, block_mul_diag] at this
    exact F.mem_normalizer_hull_of_commutator (ha true).1 bot_is_symmetric (block_condition_iff_decomposition.2 ((block_condition_iff_decomposition.1 (mem_beta_iff.1 hY.1).2).imp fun _ h => h.block3 true))
      (complexification_mono (le_sup_left.trans (F.lie_le_beta (ha true).1 bot_is_symmetric)) this)
  · have := corner_mem_of_blockDiagonal (F.hermitianDomain2 m k b1)
    rwa [(F.product_mem_and_graph_eq hT).2, block_diag, if_pos rfl] at this
theorem hull_le_restricted_lie (locUnif : LocalUniformization) (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) : specialHull 𝔲 T ≤ projectionPreimageLie r (Siegel2.partner (tau2 T)) :=
  sup_le (F.partner_le_of_graph_mem_complexification h (mem_complexification_iff_forall_linear_map.2 fun l => ⟨⟨_, (F.complexStructure_lowEigen h).zero_add_shift_eq_mixed_add_zero l⟩, by
    change (castBlock (inducedMap T)).map l ∈ _
    rw [F.restrict_complexStructure h]
    exact mem_base_change_iff_forall_linear_map.1 ((real_cast_mem_complex_span_iff (U := (Siegel2.partner (tau2 T)).toSubmodule)).2 ((locUnif g).2.2.2.2 _ h.2).1.2.2) l⟩)) fun x hx =>
    ⟨block_condition_iff_decomposition.1 ((F.generated_lie_admissible h u).2.1 x ((le_sup_right : modular_uniform_below_budget g 𝔲 ≤ specialHull 𝔲 T) hx)), by
      obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 x).1 hx
      rw [F.projection_frame]; exact zero_mem _⟩
theorem restrict_mem_normalizer (locUnif : LocalUniformization) (h : T ∈ siegelBlockMatrices g r) (u : depth4 𝔲) {A} (hA : A ∈ beta2 𝔲 T) : castBlock A ∈ (Siegel2.partner (tau2 T)).normalizer := by
  obtain ⟨c, hc⟩ := block_condition_iff_decomposition.1 (mem_beta_iff.1 hA).2
  refine norm2 locUnif h.2 (restrict_mem_realSpan (complexification_mono (F.hull_le_restricted_lie locUnif h u) (F.commutator_complexStructure_mem h u (rat_cast_mem_complexification hA))) ?_)
  rw [restrict_sub, restrict_mul_of_lowEigen hc.cast2 (F.complexStructure_lowEigen h), restrict_mul_of_lowEigen (F.complexStructure_lowEigen h) hc.cast2, F.restrict_complexStructure h, real_cast_sub, real_cast_mul, real_cast_mul, complexify_cast]; rfl
theorem blockMatrix_add_smul (t : ℚ) (a a' : MatrixFamily g ℚ) (v v' : MixedShimura2.IsPowerProductForm g r ℚ) (S S' : ReducedFourVertexData r ℚ) :
    toSubmodule2 0 a v S + t • toSubmodule2 0 a' v' S' = toSubmodule2 0 (a + t • a') (v + t • v') (S + t • S') := by
  simpa only [mul_zero, add_zero] using ((F.m1 g r).1 ℚ 0 0 t a a' v v' S S').1
theorem frame_components_eq_of_eq {c c' : ℚ} {a a' : MatrixFamily g ℚ} {v v' : MixedShimura2.IsPowerProductForm g r ℚ} {S S' : ReducedFourVertexData r ℚ} (h : toSubmodule2 c a v S = toSubmodule2 c' a' v' S') :
    a = a' ∧ v = v' ∧ S = S' := (((F.m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 h).2
theorem exists_central_lowEigen_element (h : T ∈ siegelBlockMatrices g r) : ∃ w ∈ MixedShimura2.partner T, IsSymplecticLieWithLowScalar (-1) w ∧ castBlock w = 0 ∧ ∃ v, ∀ (b : MixedShimura2.IsPowerProductForm g r ℚ) S,
    toSubmodule2 0 0 b S * w - w * toSubmodule2 0 0 b S = toSubmodule2 0 0 b (scaledBoxBudget b v + (2 : ℚ) • S) := by
  obtain ⟨w, w0, hWidth, hGeodesic⟩ := F.exists_neg_one_low_scalar_in_partner h
  obtain ⟨v, S', -, -, e⟩ := F.exists_frame_decomposition hWidth
  refine ⟨w, w0, hWidth, hGeodesic, v, fun b S => ?_⟩
  rw [e, hGeodesic, F.frame_commutator _ _ _ _ _ _ infinitesimal_symplectic_zero infinitesimal_symplectic_zero]
  simp
theorem exists_hull_partner (h : T ∈ siegelBlockMatrices g r) {b : MixedShimura2.IsPowerProductForm g r ℚ} {S} (k : toSubmodule2 0 0 b S ∈ beta2 𝔲 T) : ∃ S', toSubmodule2 0 0 b S' ∈ specialHull 𝔲 T := by
  obtain ⟨w, w0, -, -, v, e⟩ := F.exists_central_lowEigen_element h
  exact ⟨_, e b S ▸ (mem_beta_iff.1 k).1 w ((le_sup_left : MixedShimura2.partner T ≤ specialHull 𝔲 T) w0)⟩
theorem zero_symm_mem_symmetricHull (h : T ∈ siegelBlockMatrices g r) {b : MixedShimura2.IsPowerProductForm g r ℚ} {S} (k : toSubmodule2 0 0 b S ∈ specialHull (symmetricSpan r) T) :
    toSubmodule2 0 0 b 0 ∈ specialHull (symmetricSpan r) T := by
  obtain ⟨c, hc⟩ := block_condition_iff_decomposition.1 ((F.generated_lie_admissible h symmetricSpan_isSymm).2.1 _ k)
  obtain ⟨v, S', -, s, e⟩ := F.exists_frame_decomposition hc
  have := add_mem k (LieSubalgebra.smul_mem _ (-1) ((le_sup_right : modular_uniform_below_budget g _ ≤ specialHull (symmetricSpan r) T)
    (((F.m1 g r).2.2.1 _ _).2 ⟨S, Submodule.subset_span ((F.frame_components_eq_of_eq e).2.2 ▸ s), rfl⟩)))
  rw [F.blockMatrix_add_smul] at this
  simpa using this
theorem unipotent_lift_conj_and_siegel_action (b : MixedShimura2.IsPowerProductForm g r ℚ) {c : ReducedFourVertexData r ℚ} (hc : c.IsSymm) : IsLowFixingSymplectic (jacobiBlockMatrix 1 b c) ∧ IsUnit (jacobiBlockMatrix 1 b c).det ∧
    (∀ a v S, IsInfinitesimallySymplectic a → jacobiBlockMatrix 1 b c * toSubmodule2 0 a v S * (jacobiBlockMatrix 1 b c)⁻¹ =
      toSubmodule2 0 a (v - a * b) (S + scaledBoxBudget b v - (2 : ℚ)⁻¹ • scaledBoxBudget b (a * b))) ∧
    ∀ T ∈ siegelBlockMatrices g r, rationalSymplecticAction (jacobiBlockMatrix 1 b c)⁻¹ T ∈ siegelBlockMatrices g r ∧ rationalSymplecticAction (jacobiBlockMatrix 1 b c) (rationalSymplecticAction (jacobiBlockMatrix 1 b c)⁻¹ T) = T ∧
      tau2 (rationalSymplecticAction (jacobiBlockMatrix 1 b c)⁻¹ T) = tau2 T ∧ lowerUnit (rationalSymplecticAction (jacobiBlockMatrix 1 b c)⁻¹ T) = lowerUnit T - realMatrix b := by
  obtain ⟨a1, -, a3⟩ := (F.rho_inv_mul_rho g r).1 ℚ
  have p : IsLowFixingSymplectic (jacobiBlockMatrix 1 b c) := (a1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have d := SymplecticGroup.symplectic_det p.1
  refine ⟨p, d, fun a v S h => ?_, fun T h => ?_⟩
  · rw [(a3 1 (one_mem _) b c).2.2 0 a v S h, mul_assoc, mul_nonsing_inv _ d]; simp
  · obtain ⟨m, -, k⟩ := (F.hPullData g r T h).2.2.2 _ (F.auxInput6 g r _ p).1
    have e := k _ p
    rw [mul_nonsing_inv _ d, ((F.routing_lower_bound _).2.2.1 T).1] at e
    refine ⟨m, e.symm, ?_⟩
    generalize rationalSymplecticAction (jacobiBlockMatrix 1 b c)⁻¹ T = T' at m e
    obtain ⟨b1, b2, -⟩ := (F.base_ad_cube_mul_vec g r).1 T' m
    have e2 := ((F.base_ad_cube_mul_vec g r).2.1 _ m.2 (lowerUnit T') _ b2).2.2.2.2 1 (one_mem _) b c hc
    rw [show toR (1 : MatrixFamily g ℚ) = 1 from cast_one6, Matrix.one_mul, ((F.routing_lower_bound _).2.2.1 _).1] at e2
    have hBoundApp := (F.base_ad_cube_mul_vec g r).2.1 _ m.2 (lowerUnit T' + realMatrix b) (hSignSq T' + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (lowerUnit T')))
      (b2.add (((hc.map _).add (((F.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)).map _))
    rw [e, ← congrArg (rationalSymplecticAction (jacobiBlockMatrix 1 b c)) b1]
    exact ⟨((congrArg tau2 e2).trans hBoundApp.2.1).symm, eq_sub_of_add_eq ((congrArg lowerUnit e2).trans hBoundApp.2.2.1).symm⟩
end Frame2
theorem row_span_bound_map {m n k : Type} [Fintype n] {U : Submodule ℚ (Matrix n k ℚ)} {ε : Matrix m n ℚ} {e : Matrix m n ℤ}
    {q N K N' : ℕ} (hq : 0 < q) (he : e.map (Int.cast : ℤ → ℚ) = (q : ℚ) • ε) (b : Control K e) (h : SpannedByBounded U N)
    (le : Fintype.card n * (K * N) ≤ N') : SpannedByBounded (U.map (leftMulLinearMap ε)) N' := by
  rintro _ ⟨A, hA, rfl⟩
  refine (Submodule.mem_comap (f := leftMulLinearMap ε)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, hB, rfl⟩
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq.ne')).1 (Submodule.subset_span
    ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem a), e * B, int_matrix_bound_iff.1 (bound_mono8 (coeff_degree_bound_mul b (int_matrix_bound_iff.2 hB)) (by exact_mod_cast le)), ?_⟩))
  rw [show (e * B).map (Int.cast : ℤ → ℚ) = _ from Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact (congrArg (· * _) he).trans (Matrix.smul_mul _ _ _)

end MixedShimura2.Special2.G
