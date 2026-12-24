/- Reading edition
Reproves idempotent integrality, lifting reductions, unipotent level bounds and level
operator existence with exponents controlled explicitly by an iterated tower function of a
parameter bounding dimension and constants.
-/

import P.MixedShimura.E.ExplicitBoundStatementsAndCardinalities
import P.Siegel.S.SiegelThetaLevelConstants
import P.Siegel.L.LieCoreAndCongruenceStatements
import P.MixedShimura.B.BoundedIntegralIdempotents
import P.MixedShimura.B.BlockDiagonalHullsAndParabolics
import P.MixedShimura.U.UnipotentLevelBound
import P.MixedShimura.S.ScaledPairSpanAndSplitGadgets
import P.MixedShimura.L.LevelDivisibilityForOrbitTensors
set_option autoImplicit false
noncomputable section

section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem exists_explicit_integral_idempotent (l1 : coefficientNorm2) (exists_uniform_linear_system_bound : SmallIntegerSolutionStatement) (g : ℕ) (R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 7 R₀ ∧
    ∀ (𝔥 : Lie g) τ (N : ℕ) (ε : MatrixFamily g ℚ), Siegel2.IsAdmissibleExtension 𝔥 τ →
    SpannedByBounded 𝔥.toSubmodule N → ε * ε = ε → εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → (∀ A ∈ 𝔥, A * ε = ε * A) →
    (∀ φ : MatrixFamily g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) → ∃ (q : ℕ) (e : MatrixFamily g ℤ), 0 < q ∧ q ≤ (N + 2) ^ c ∧
      Control ((N + 2) ^ c : ℕ) e ∧ intToRat e = (q : ℚ) • ε := by
  obtain ⟨c₁, hConstPos5, exists_uniform_linear_system_bound⟩ := exists_uniform_linear_system_bound (SymplecticIndex g × SymplecticIndex g) _ (hB₀.E 1) (ZilberPink3.R.card_symplectic_index_sq_le hB₀ hg₀)
  rw [GrowthBounds.E_comp] at hConstPos5
  have hDimBound4 := ZilberPink3.R.card_symplectic_index_le hB₀ hg₀
  set n := Fintype.card (SymplecticIndex g)
  obtain ⟨c₂, hCTwoBound, h2⟩ := ZilberPink3.R.exists_const_mul_pow_le_pow (n + n * n + 4) (2 * (2 * c₁ + 2))
  refine ⟨c₂ * c₁, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 6) hB₀ ?_) (by norm_num); rw [hCTwoBound]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun 𝔥 τ N ε ad sp e1 e2 e3 hSub16 => ?_⟩
  let ι := {A : MatrixFamily g ℤ // Control N A ∧ intToRat A ∈ 𝔥} × (SymplecticIndex g × SymplecticIndex g)
  have cm : ∀ X : MatrixFamily g ℚ, (∀ i : ι, (intToRat i.1.1 * X - X * intToRat i.1.1) i.2.1 i.2.2 = 0) → ∀ A ∈ 𝔥, A * X = X * A :=
    fun X h A hA => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight ℚ X - LinearMap.mulLeft ℚ X))).2
      (by rintro _ ⟨a, B, b, rfl⟩; exact Matrix.ext fun i j => h (⟨B, int_matrix_bound_iff.2 b, a⟩, (i, j))) (sp hA))
  have hCommute : ∀ X : MatrixFamily g ℚ, (∀ A ∈ 𝔥, A * X = X * A) → cast2 ℝ X * hcLe2 τ = hcLe2 τ * cast2 ℝ X := fun X h =>
    sub_eq_zero.1 (commutator_mem_of_span2 (U := ⊥) (fun A hA => by
      change cast2 ℝ X * cast2 ℝ A - cast2 ℝ A * cast2 ℝ X = 0
      rw [← cast_mul5, ← cast_mul5, h A hA, sub_self]) _ ad.2.2)
  have b1 : ∀ (i : ι) k, |adTensor i.1.1 i.2 k| ≤ (2 * N : ℕ) := fun i k =>
    int_matrix_bound_iff.1 (by push_cast; exact adMatrix_entryBound_two_mul i.1.2.1) _ _
  set P := (N + 2) ^ (2 * c₁ + 2) with hP
  have p1 : 2 * N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have p2 : (2 * N + 2) ^ c₁ ≤ P := by
    rw [hP, pow_add, pow_mul]
    exact (Nat.pow_le_pow_left p1 _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hPLarge : 2 * N + 2 ≤ P := p1.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hTotalBound : n + n * (n * (P * P)) + P + 2 ≤ (N + 2) ^ c₂ := by
    have := h2 N
    rw [mul_comm 2, pow_mul, ← hP] at this
    have hPLeSq : P ≤ P * P := Nat.le_mul_self P
    nlinarith [Nat.mul_le_mul_left n (show 1 ≤ P * P by omega)]
  let ι' := {φ : MatrixFamily g ℤ // Control P φ ∧ ∀ A ∈ 𝔥, A * intToRat φ = intToRat φ * A}
  have hIdempotent : cast2 ℝ ε * cast2 ℝ ε = cast2 ℝ ε := by rw [← cast_mul5, e1]
  have ex : ∀ φ : ι', ∃ y : ℤ, (y : ℝ) = (φ.1.map (Int.cast : ℤ → ℝ) * cast2 ℝ ε).trace := fun φ =>
    LatticeIndexProof.trace_isInteger_of_idempotent φ.1 (cast2 ℝ ε) (intToRat φ.1 * ε).trace (by
      rw [← toR_castRat_eq_map]; change _ * (cast2 ℝ _ * _) = cast2 ℝ _ * _
      rw [← cast_mul5, ← cast_mul5, ← mul_assoc, ← hSub16 _ φ.2.2, mul_assoc, e1]) (by rw [← trace_ratCast, cast_mul5, ← toR_castRat_eq_map]; rfl)
  choose y hy using ex
  obtain ⟨q, z, hqPos4, hSpec42, theta_structure_properties, hzExtra⟩ := (exists_uniform_linear_system_bound (ι ⊕ ι') (n + n * (n * (P * P)) + P)
    (Sum.elim (fun i => adTensor i.1.1 i.2) fun φ k => φ.1 k.2 k.1) (Sum.elim 0 y) (by
      rintro (i | φ)
      · exact ⟨by simp; positivity, fun k => (b1 i k).trans (by exact_mod_cast (by omega))⟩
      · refine ⟨?_, fun k => (int_matrix_bound_iff.1 φ.2.1 _ _).trans (by exact_mod_cast (by omega))⟩
        have := abs_trace_mul_idempotent_le l1 ad.1 hIdempotent (by rw [← cast_J, ← cast_mul5, ← e2, cast_mul5]; rfl) (hCommute ε e3)
          (toR_castRat_eq_map φ.1 ▸ hCommute _ φ.2.2) (entryBound_intCast_iff.2 φ.2.1)
        rw [← hy] at this
        have k : 2 * |y φ| ≤ n + n * (n * (P * P)) := by exact_mod_cast this
        have := abs_nonneg (y φ)
        change |y φ| ≤ _
        push_cast; linarith [Int.natCast_nonneg P])).2 ⟨flattenMatrix (cast2 ℝ ε), by
      rintro (i | φ)
      · refine (row i.1.1 _ i.2).trans ?_
        rw [← toR_castRat_eq_map]; change (cast2 ℝ (intToRat i.1.1) * cast2 ℝ ε - cast2 ℝ ε * cast2 ℝ (intToRat i.1.1)) _ _ = _
        rw [← cast_mul5, ← cast_mul5, e3 _ i.1.2.2]; simp
      · exact (sum_transpose_mul_eq_trace φ.1 _).trans (hy φ).symm⟩
  have hKernelSol : ∀ z : SymplecticIndex g × SymplecticIndex g → ℤ, (∀ i : ι, ∑ k, adTensor i.1.1 i.2 k * z k = 0) →
      ∀ A ∈ 𝔥, A * intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) = intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) * A := fun z h => cm _ fun i =>
    (row i.1.1 (fun k => (z k : ℚ)) i.2).symm.trans (by exact_mod_cast h i)
  have le : (n + n * (n * (P * P)) + P + 2) ^ c₁ ≤ (N + 2) ^ (c₂ * c₁) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hTotalBound _
  refine ⟨q, uniformHeightOrSubspace.G.modular_uniform_below_budget z, hqPos4, hSpec42.trans le, int_matrix_bound_iff.2 fun i j => (theta_structure_properties (i, j)).trans (by exact_mod_cast le), sub_eq_zero.1 ?_⟩
  have d1 : ∀ A ∈ 𝔥, A * (intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε) = (intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε) * A := fun A hA => by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e3 A hA, hKernelSol z (fun i => by simpa using hzExtra (.inl i)) A hA]
  have d2 : ∀ φ : ι', (intToRat φ.1 * (intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε)).trace = 0 := fun φ => by
    have k1_2 : (intToRat φ.1 * intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z)).trace = q * y φ :=
      (sum_transpose_mul_eq_trace φ.1 fun k => (z k : ℚ)).symm.trans (by exact_mod_cast hzExtra (.inr φ))
    have k2 : (intToRat φ.1 * ε).trace = y φ := Rat.cast_injective (α := ℝ) (by
      rw [← trace_ratCast, cast_mul5, Rat.cast_intCast, hy, ← toR_castRat_eq_map]; rfl)
    rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, k1_2, k2, smul_eq_mul, sub_self]
  generalize intToRat (uniformHeightOrSubspace.G.modular_uniform_below_budget z) - (q : ℚ) • ε = δ at *
  let f : (SymplecticIndex g × SymplecticIndex g → ℚ) →ₗ[ℚ] ℚ := traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulRight ℚ δ ∘ₗ
    ⟨⟨uniformHeightOrSubspace.G.modular_uniform_below_budget, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d3 : (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ).trace = 0 := (Submodule.span_le (p := LinearMap.ker f)).2
    (by rintro _ ⟨w, hWidthBound, hMNonneg24, rfl⟩
        exact d2 ⟨uniformHeightOrSubspace.G.modular_uniform_below_budget w, int_matrix_bound_iff.2 fun i j => (hWidthBound (i, j)).trans (by exact_mod_cast p2), hKernelSol w hMNonneg24⟩)
    ((exists_uniform_linear_system_bound ι (2 * N) (fun i => adTensor i.1.1 i.2) 0 fun i => ⟨by simp, b1 i⟩).1 (flattenMatrix (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ)) fun i => by
      refine (row i.1.1 _ i.2).trans ?_
      have s := ad.2.1 _ i.1.2.2
      have k := congrArg transpose (d1 _ i.1.2.2)
      have hJSq := J_squared (Fin g) ℚ
      rw [transpose_mul, transpose_mul] at k
      unfold IsInfinitesimallySymplectic at s
      change (intToRat i.1.1 * (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ) - J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * intToRat i.1.1) _ _ = 0
      generalize intToRat i.1.1 = A at *
      generalize J (Fin g) ℚ = j at *
      rw [show A * (j * δᵀ * j) - j * δᵀ * j * A = 0 by
        linear_combination (norm := noncomm_ring) j * k * j - j * δᵀ * s - j * s * j * δᵀ * j + hJSq * A * j * δᵀ * j
          + j * Aᵀ * hJSq * δᵀ * j]
      rfl)
  refine cast_injective4 (K := ℝ) (((trace_form_nonpos_of_comm l1 ad.1 (hCommute δ d1)).2 ?_).trans cast_zero7.symm)
  have := trace_ratCast (K := ℝ) (J (Fin g) ℚ * δᵀ * J (Fin g) ℚ * δ)
  rw [d3, cast_mul5, cast_mul5, cast_mul5, cast_J, Rat.cast_zero] at this
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc]; exact this
end MixedShimura2.Special2.G
end
section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem Frame2.exists_exponent_graph_mem_complexification (F : Frame2) (bounded_lie_generators_holds : BoundedLieEquationsStatement) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ GrowthBounds.E 1 R₀) : ∃ e : ℕ, e ≤ GrowthBounds.E 11 R₀ ∧ ∀ (a : Bool → CoordinateFamily (g + r)) (N : ℕ), (∀ j, IsReducedMixedPoint c (a j)) →
    SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) N → ∃ 𝔮, SizeAtMost2 𝔮 ((N + 2) ^ e) ∧ MixedShimura2.partner (a true) ≤ 𝔮 ∧ 𝔮 ≤ beta2 ⊥ (a true) ∧
      ∀ T : Bool → CoordinateFamily (g + r), (∀ j, T j ∈ siegelBlockMatrices g r) → MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 T) → inducedMap (T true) ∈ MixedShimura2.degreeBlock (MixedShimura2.partner (a true)) := by
  obtain ⟨e, heBound3, bounded_lie_generators_holds⟩ := bounded_lie_generators_holds (g + g) (r + r) c hc _ (hB₀.E 1) (ZilberPink3.R.add_le_E_one hB₀ hg₀ hg₀) (ZilberPink3.R.add_le_E_one hB₀ hr₀ hr₀) hc₀
  rw [GrowthBounds.E_comp] at heBound3
  refine ⟨e, heBound3, fun a N ha sz => ?_⟩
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
  have hqPos4 : ∀ Y ∈ beta2 ⊥ (pairedProduct2 a), block3 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨hSpan31, y2⟩ := mem_beta_iff.1 hY
    obtain ⟨d, y2⟩ := block_condition_iff_decomposition.1 y2
    refine ⟨pairedConstruction fun j => block3 j j Y, ⟨mem_beta_iff.2 ⟨fun b hb => ?_, block_condition_iff_decomposition.2 ⟨d, analytic_cover_diag y2.block3⟩⟩, block_diag _ _ _, block_diag _ _ _,
      trivial⟩, block_diag _ _ _⟩
    obtain ⟨k1_2, k2, -⟩ := b2 hb
    obtain ⟨hLower, hUpper, -⟩ := b2 (hSpan31 b hb)
    refine (congrArg (· ∈ specialHull ⊥ (pairedProduct2 a)) (ext_of_blocks fun s t => ?_)).mpr (hSpan31 b hb)
    rw [block_sub, block_diag_mul2, block_mul_diag]
    cases s <;> cases t
    · rw [block_sub, block_mul, block_mul, k1_2, k2]; simp
    · rw [k1_2, hLower]; simp
    · rw [k2, hUpper]; simp
    · rw [block_sub, block_mul, block_mul, k1_2, k2]; simp
  refine ⟨𝔮, ⟨1, fixes_low_vectors_one, ?_⟩, F.partner_le_of_graph_mem_complexification (ha true).1 (mem_complexification_iff_forall_linear_map.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have hSpan31 : Y ∈ Submodule.span ℚ (Set.range fun k => intToRat (h k)) := mem_of_cast_mem_span (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact rat_cast_mem_base_change (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (rat_cast_mem_complexification hY.1)))
    refine (Submodule.mem_comap (f := blockLinear true true)).1 (Submodule.span_le.2 ?_ hSpan31)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨hqPos4 _ (mem_of_cast_mem_span (K := ℂ) (U := (beta2 ⊥ (pairedProduct2 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), block3 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (conjAct_one _).symm⟩
  · have := hqPos4 _ (mem_complexification_iff_forall_linear_map.1 ad.2.2 l)
    rwa [gb, map_paired_matrix _ (map_zero l), block_diag, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := corner_mem_of_blockDiagonal (complexification_mono b2 (F.commutator_complexStructure_mem m bot_is_symmetric (rat_cast_mem_complexification hY.1)))
    rw [gb, block_sub, block_diag_mul2, block_mul_diag] at this
    exact F.mem_normalizer_hull_of_commutator (ha true).1 bot_is_symmetric (block_condition_iff_decomposition.2 ((block_condition_iff_decomposition.1 (mem_beta_iff.1 hY.1).2).imp fun _ h => h.block3 true))
      (complexification_mono (le_sup_left.trans (F.lie_le_beta (ha true).1 bot_is_symmetric)) this)
  · have := corner_mem_of_blockDiagonal (F.hermitianDomain2 m k b1)
    rwa [(F.product_mem_and_graph_eq hT).2, block_diag, if_pos rfl] at this
end MixedShimura2.Special2.G
end
section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem Frame2.explicit_lift_reduction_bound (F : Frame2) (hAdmissible42 : UnipotentDecompositionStatement) (ms : BoundedLiftNormalizerStatement) (g r : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀)
    (hc₀ : c⁻¹ ≤ GrowthBounds.E 1 R₀) : ∃ e : ℕ, e ≤ GrowthBounds.E 11 R₀ ∧ ∀ (𝔮 : Lie (g + r)) a N,
    IsReducedMixedPoint c a → MixedShimura2.IsAdmissibleExtension 𝔮 a → SizeAtMost2 𝔮 N → ∃ (q : ℕ) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ Control ((N + 2) ^ e : ℕ) v₀ ∧ SpannedByBounded 𝔥.toSubmodule ((N + 2) ^ e) ∧ SpannedByBounded B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, castBlock A' = A) ∧ (∀ b ∈ B, ∃ S, toSubmodule2 0 0 b S ∈ 𝔮) ∧
      ∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → Siegel2.IsAdmissibleExtension 𝔥 (tau2 T) ∧ lowerUnit T - cast2 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ baseChangeSubmodule ℝ B := by
  obtain ⟨e, heBound3, ms⟩ := ms g r c hc _ (hB₀.E 1) (GrowthBounds.le_E_of_le 1 hg₀) (GrowthBounds.le_E_of_le 1 hr₀) hc₀
  rw [GrowthBounds.E_comp] at heBound3
  refine ⟨e, heBound3, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, hqPos4, hSpec42, s1, v1, -, hTransport10, hWidthBound, hMNonneg24, hQBound, p1', -⟩ := ms 𝔮 a N red (F.compatible_of_admissible2 ad) sz
  obtain ⟨p, d, hDen5, ten_pow_eight_le_T⟩ := F.unipotent_lift_conj_and_siegel_action ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : MixedShimura2.IsAdmissibleExtension 𝔮 T) => (((F.auxInput6 g r _ (F.auxInput6 g r _ p).1).2.2.2 _ _ (conj_relation_inv d hTransport10)).2.2 T h.1).2.1 h
  obtain ⟨hGen17, le, eq, -⟩ := (hAdmissible42 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 hWidthBound
  have mem : ∀ A ∈ baseBlockLieSubalgebra 𝔩, ∀ v ∈ weight_polynomial_matrix_bound 𝔩, _ ∈ 𝔮 := fun A hA v hWitness => hDen5 A v 0 (hGen17.1 A hA) ▸
    (hTransport10 _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ hGen17).1 _).2 ⟨0, fun _ => rfl, A, hA, v, hWitness, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, hqPos4, hSpec42, int_matrix_bound_iff.2 (by exact_mod_cast v1), hQBound, p1', hGen17.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.projection_frame _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := ten_pow_eight_le_T T h.1
    have := ((hAdmissible42 g r _ t1).2.1 _ _ _ hGen17).1.1 ((congrArg (MixedShimura2.IsAdmissibleExtension · _) (eq (hMNonneg24 ad))).mp (tr T h))
    rw [hEstimate13, zilber_pink_of_orthogonal_to_both] at this
    exact ⟨this.1, this.2.1⟩
theorem explicit_unipotent_level_bound (F : Frame2) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (hAdmissible42 : UnipotentDecompositionStatement) (ms : BoundedLiftNormalizerStatement) (bounded_lie_generators_holds : BoundedLieEquationsStatement) (exists_uniform_linear_system_bound : SmallIntegerSolutionStatement) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) (R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hc₀ : c₀⁻¹ ≤ GrowthBounds.E 1 R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 20 R₀ ∧
    ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily (g + r)) π 𝒯 (R : G) (N : ℕ), PairedMonodromyData ρ π 𝒯 →
    (repMatrix ℚ (ρ true R) - 1) * (repMatrix ℚ (ρ true R) - 1) = 0 → IsInfinitesimallySymplectic (repMatrix ℚ (ρ true R) - 1) → castBlock (repMatrix ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, IsReducedMixedPoint c₀ (a j)) → SizeAtMost2 (beta2 ⊥ (pairedProduct2 a)) N → (∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (pairedProduct2 a)) (pairedProduct2 T)) → ∀ s ∈ 𝒯,
    (∀ γ, repMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ beta2 (symmetricSpan r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeight2 N' (s true) := by
  obtain ⟨c₁, hConstPos5, hc1Spec⟩ := F.exists_exponent_graph_mem_complexification bounded_lie_generators_holds g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₂, hcTwoBound, hc2Spec2⟩ := F.explicit_lift_reduction_bound hAdmissible42 ms g r hc R₀ hB₀ hg₀ hr₀ hc₀
  obtain ⟨c₃, hConst10, hc3Spec⟩ := exists_explicit_integral_idempotent F.l1 exists_uniform_linear_system_bound g R₀ hB₀ hg₀
  have hDimBound4 := ZilberPink3.R.card_symplectic_index_le hB₀ hg₀
  obtain ⟨c₄, hCFourBound, hc4Spec⟩ := ZilberPink3.R.exists_const_mul_pow_le_pow (Fintype.card (SymplecticIndex g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 11) hB₀ ?_) (by norm_num); rw [hCFourBound]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun G _ ρ π 𝒯 R N D r1 r2 hNe29 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, hOneLeZ2, hTransfer49, hQuadForm, hQuadSpec⟩ := hc1Spec a N red sz
  have hTPreserves : ∀ T ∈ 𝒯, MixedShimura2.IsAdmissibleExtension 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (mem_beta_iff.1 (hQuadForm hA)).2, complexification_mono hTransfer49 (hQuadSpec T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, hqPos4, bv, s1, s2, hb, h1, h2, h3⟩ := hc2Spec2 𝔮 _ _ (red true) (hTPreserves a ha) hOneLeZ2
  have hAdConj : ∀ γ δ, conjAction3 ℚ (ρ true γ) (repMatrix ℚ (ρ true δ) - 1) = repMatrix ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [conj_sub_one, map_mul, map_mul, map_inv]
  have hConj9 : ∀ δ, castBlock (repMatrix ℚ (ρ true δ) - 1) = repMatrix ℚ (π true δ) - 1 := fun δ => by
    rw [restrict_sub, projection_one, repMatrix, repMatrix, (D.rho_spec true δ).2]; rfl
  have hNilp2 : ∀ γ, IsSymplecticLieWithLowScalar 0 (repMatrix ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => hAdConj γ R ▸ IsSymplecticLieWithLowScalar.conjugate_of_fixes_low_vectors
    ⟨r2, by rw [sub_mul, cast_mul_lowProjection (D.rho_spec true R).1]; simp⟩ (D.rho_spec true γ).1
  have hSqZeroQ : ∀ γ, (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) * (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← hConj9, ← restrict_mul_of_lowEigen (hNilp2 γ) (hNilp2 γ), ← hAdConj, ← conjAct_mul_apply, r1, conj_zero2]; rfl
  have hSqZeroR : ∀ γ, (repMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) * (repMatrix ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← rat_cast_sub_one, ← cast_mul5, hSqZeroQ, cast_zero7]
  have xs : ∀ γ, IsInfinitesimallySymplectic (repMatrix ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.exists_frame_decomposition (hNilp2 γ)
    rwa [hConj9] at h
  obtain ⟨𝒰, u1, hLeMul3⟩ := exists_unipotent_conjugate_span D.pure R hSqZeroQ xs
  have hTMem : ∀ T ∈ 𝒯, hcLe2 (tau2 (T true)) ∈ project2 (Siegel2.partner (tau2 (a true))) := fun T h =>
    restrict_mem_realSpan (complexification_mono (le_sup_left.trans (F.hull_le_restricted_lie locUnif (m a ha _) bot_is_symmetric)) (hQuadSpec T (m T h) (ad T h))) (F.restrict_complexStructure (m T h _))
  have ja : ∀ δ, conjAction3 ℝ (π true δ) (hcLe2 (tau2 (a true))) ∈ project2 (Siegel2.partner (tau2 (a true))) := fun δ => by
    have := hTMem _ (D.diagonal_equalizer_stable δ a ha)
    rwa [F.tau_arithmetic_action2 (m a ha _) (D.rho_spec true δ).1 (D.rho_spec true δ).2, (siegel_action_mem_and_equivariant F.routing_lower_bound _ (τ := tau2 _) (m a ha _).2).2] at this
  have haMem : Siegel2.TorsionMatrixCompatibility 𝒰 (tau2 (a true)) := hLeMul3 _ ⟨a, ha, rfl⟩
  have hsMem : Siegel2.TorsionMatrixCompatibility 𝒰 (tau2 (s true)) := hLeMul3 _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, k1_2, k2, e3, hSub16, hk, sk, hMem89, hWidthBound⟩ := exists_idempotent_cut_subalgebra F.l1 locUnif overflow_le_bucket_capacity energyBounds u1 (by rintro _ ⟨γ, rfl⟩; exact hSqZeroQ γ) haMem hsMem
    (by rintro _ ⟨γ, rfl⟩
        refine norm2 locUnif haMem.1 (mem_of_two_smul_mem ?_)
        rw [rat_cast_sub_one, (cellsFromWires (hSqZeroR γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.restrict_mem_normalizer locUnif (m s hs _) symmetricSpan_isSymm (nu γ); rwa [hConj9] at this) (hTMem s hs) (h3 _ (hTPreserves a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.restrict_mem_normalizer locUnif (m a ha _) bot_is_symmetric (hQuadForm x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := hc3Spec 𝔥 _ _ ε (h3 _ (hTPreserves a ha)).1 (row_spans_mono2 s1 (add_two_pow_add_two_pow_le N c₁ c₂)) E.idem E.adj e3 hSub16
  have K1 := add_two_pow_add_two_pow_le N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have hNLe := (add_two_pow_add_two_pow_le N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have hPowBound := hc4Spec N
  rw [pow_mul] at hPowBound
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 hNLe hPowBound K0
  refine ⟨_, le_trans ?_ hPowBound, cut_out_in_weight_of_bounded_data q0 p0 K0 (bound_mono8 be (Nat.cast_le.2 K2)) (bound_mono8 bv (Nat.cast_le.2 hNLe)) he
    (row_spans_mono2 s1 hNLe) (row_spans_mono2 s2 hNLe) E.idem E.adj e3 hb hk sk (fun b h => ?_) hMem89 (h3 _ (hTPreserves s hs)).2 hWidthBound ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (hqPos4.trans hNLe))).trans_eq (by ring)
  · obtain ⟨b₁, hSpan31, y2⟩ := exists_scaled_trace_projection F.l1 haMem (fun x hx => hb x (k1_2 hx))
      (fun w hw => mul_mem_span_of_mul_mem (U := 𝔥.toSubmodule) hb _ (h3 _ (hTPreserves a ha)).1.2.2 _ (rat_cast_mem_base_change hw)) b h
    have hKill2 := E.kill _ (cast2 ℝ (b - b₁)) fun x hx => by rw [← cast_mul5, y2 x hx, cast_zero7]
    have hZeroDiff : cast2 ℝ ε * cast2 ℝ b₁ - cast2 ℝ b₁ = 0 := map_cast_mem_of_mem_span (leftMulLinearMap (cast2 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change cast2 ℝ ε * cast2 ℝ (x * w) - cast2 ℝ (x * w) = 0
      rw [cast_mul5, ← Matrix.mul_assoc, E.unit (cast2 ℝ x) (toR_mem_span hx), sub_self]) b₁ hSpan31
    rw [cast_sub2, Matrix.mul_sub, sub_eq_zero.1 hZeroDiff, ← cast_mul5, sub_eq_zero] at hKill2
    rw [cast_injective4 hKill2]
    have z0 : toSubmodule2 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 = 0 := by simpa using (F.blockMatrix_add_smul (-1) 0 0 (0 : MixedShimura2.IsPowerProductForm g r ℚ) 0 0 0).symm
    let f : MixedShimura2.IsPowerProductForm g r ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ := ⟨⟨fun v => toSubmodule2 0 0 v 0, fun v v' => by
      simpa using (F.blockMatrix_add_smul 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.blockMatrix_add_smul t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (specialHull (symmetricSpan r) (s true)).toSubmodule.comap f)).2 ?_ hSpan31
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (specialHull (symmetricSpan r) (s true)).toSubmodule.comap (f ∘ₗ rightMulLinearMap w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.exists_hull_partner (m a ha _) (hQuadForm t1)
    have hDecomp := conjugate_beta_compatible F D symmetricSpan_isSymm hs a ha
    have hEstimate13 := neg_mem (mem_normalizer_iff3.1 (sup_le ((F.compatible_iff_partner_le_normalizer hDecomp.1 hDecomp.2.1).1 hDecomp) (lie_span_bot_le _) t2) _ fun δ => by
      rw [hAdConj δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, zilber_pink_of_orthogonal_to_both⟩ := F.exists_frame_decomposition (hNilp2 γ)
    rw [map_one, conjAct_one, neg_sub, zilber_pink_of_orthogonal_to_both, hConj9, F.frame_commutator _ _ _ _ _ _ (xs γ) infinitesimal_symplectic_zero] at hEstimate13
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at hEstimate13
    obtain ⟨_, hMemSup⟩ := F.exists_hull_partner (m s hs _) hEstimate13
    exact F.zero_symm_mem_symmetricHull (m s hs _) hMemSup
  · obtain ⟨hSpan31, y2⟩ := siegel_action_mem_and_equivariant F.routing_lower_bound (π true (1 * R * 1⁻¹)) hsMem.1
    have hKill2 : repMatrix ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ project2 𝒰 := rat_cast_sub_one (K := ℝ) _ ▸ toR_mem_span (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have hZeroDiff := neg_mem (commutator_mem_of_span2 hsMem.2.2 _ hKill2)
    rw [neg_sub] at hZeroDiff
    refine ⟨_, ⟨hSpan31, lie_image_span_mono k2 (mem_of_two_smul_mem ?_)⟩, fun h => hNe29 ?_⟩
    · rw [y2, (cellsFromWires (hSqZeroR 1) _).2]
      exact add_mem (nsmul_mem hZeroDiff 2) (commutator_mem_realSpan3 (fun _ a _ b => commutator_mem a b) _ hKill2 _ hZeroDiff)
    · rw [h, conjAction3] at y2
      have hNilp := (trace_form_nonpos_of_comm F.l1 hsMem.1 (z := repMatrix ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := castMatrix_inv_mul2 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize repMatrix ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize repMatrix ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * hcLe2 (tau2 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (isInfinitesimallySymplectic_of_mem_span2 locUnif hsMem.2.1 hKill2), neg_mul, mul_assoc (J (Fin g) ℝ), hSqZeroR]; simp)
      rw [← rat_cast_sub_one, ← cast_zero7] at hNilp
      rw [hConj9]; simpa using cast_injective4 hNilp
theorem explicit_unipotent_level_holds (F : Frame2) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (red : N.SiegelReductionBound2) (hAdmissible42 : UnipotentDecompositionStatement) (ms : BoundedLiftNormalizerStatement) (bounded_lie_generators_holds : BoundedLieEquationsStatement) (exists_uniform_linear_system_bound : SmallIntegerSolutionStatement) : UnipotentSpecialStatement :=
  fun g r R₀ hB₀ hg₀ hr₀ => by
  obtain ⟨c₀, hc, hc₀, red⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀⁻¹ ≤ GrowthBounds.E 1 R₀ ∧ ∀ τ ∈ siegelProof g, ∃ γ : SubFamily g, IsReduced3 c₀ (act2 γ.1 τ) :=
    ⟨1 / N.reduce2 g, by unfold N.reduce2; positivity, by
      rw [one_div, inv_inv]; exact Nat.cast_le.2 (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hB₀ ?_) (by norm_num); unfold N.reduce2; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
      fun τ h => ((red g).1 τ h).imp fun _ => (red g).2 _⟩
  obtain ⟨c, hcUpper, e0⟩ := explicit_unipotent_level_bound F locUnif overflow_le_bucket_capacity energyBounds hAdmissible42 ms bounded_lie_generators_holds exists_uniform_linear_system_bound g r hc R₀ hB₀ hg₀ hr₀ hc₀
  refine ⟨c, hcUpper, fun G _ ρ π 𝒯 R N D r1 r2 hNe29 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.base_ad_cube_mul_vec g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.exists_conjugated_action_data D hα
  obtain ⟨δ, d1, -, -, hDelta25⟩ := F.exists_paired_action hα
  have c := F.conj_normalizer_hull (𝔲 := ⊥) (F.product_mem_and_graph_eq (D.mem a ha)).1 d1
  rw [hDelta25 a (D.mem a ha)] at c
  have e : ∀ x : SubFamily (g + r), intToRat (x.1 - 1) = repMatrix ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have hNilp2 : IsSymplecticLieWithLowScalar 0 (repMatrix ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, cast_mul_lowProjection (D.rho_spec true R).1]; simp⟩
  obtain ⟨N', n1, neg_one_zpow_mul_self3⟩ := e0 G _ π' _ R N D' (by
      rw [conjHom_apply, ← conj_sub_one, ← conjAct_mul_apply, ← e, ← uniformHeightOrSubspace.G.rat_matrix_mul, r1, show intToRat 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        conj_zero2]) (by rw [conjHom_apply, ← conj_sub_one]; exact conjAct_infSymplectic _ _ hNilp2.1) (fun h => hNe29 (by
      obtain ⟨α₀, e0⟩ := F.exists_restricted_element (hα true)
      rw [conjHom_apply, ← conj_sub_one, restrict_conj hNilp2 (hα true) e0] at h
      have := congrArg (conjAction3 ℚ α₀⁻¹) h
      rw [conjAct_inv_conjAct, conj_zero2, ← e] at this
      rw [← sub_eq_zero, ← projection_one (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.translateWitt d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (MixedShimura2.IsAdmissibleExtension _) (hDelta25 P (D.mem P hP))).mp (((F.translateWitt d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [conjHom_apply, ← conj_sub_one]
      refine (mem_iff_conj_mem_of_transport (F.conj_normalizer_hull (D.mem s hs true) (hα true)) _).1 (F.mem_of_mem_normalizer (D.mem s hs true) symmetricSpan_isSymm
        (block_condition_iff_decomposition.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← conj_sub_one]; exact hNilp2.conjugate_of_fixes_low_vectors (D.rho_spec true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, neg_one_zpow_mul_self3⟩
end MixedShimura2.Special2.G
end
section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem explicit_small_sub_special_holds (F : Frame2) (locUnif : LocalUniformization) (hAdmissible42 : UnipotentDecompositionStatement) : SpecialUpToSmallSubStatement := fun g r R₀ hB₀ hg₀ _ => by
  have hDimBound4 := ZilberPink3.R.card_symplectic_index_le hB₀ hg₀
  obtain ⟨c, hcBound, hc⟩ := ZilberPink3.R.exists_const_mul_pow_le_pow ((Fintype.card (SymplecticIndex g) + 2) ^ 10) (2 * 10)
  refine ⟨c, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ ?_) (by norm_num); rw [hcBound]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, hv0, e1, e2, _, bv, sk, s1, s2, k1_2, k2, hMem89, hWitness, hWidthBound, hMNonneg24⟩ => ?_⟩
  have m := (F.action_mem_and_complexStructure h hγ).1
  have ii := F.action_inv_cancel h hγ
  generalize act2 γ.1 T = T₁ at k2 hMem89 hWitness hWidthBound hMNonneg24 m ii
  have hGen17 : IsSplitGadget 𝔨 B (scaledPairSpan B) := ⟨sk, fun S hS => symmetricSpan_isSymm S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (k1_2 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, hDen5, ten_pow_eight_le_T⟩ := F.unipotent_lift_conj_and_siegel_action ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both⟩ := ten_pow_eight_le_T T₁ m
  obtain ⟨𝔫, c1⟩ := exists_conj_lie d (MixedShimura2.mk false 𝔨 B (scaledPairSpan B))
  obtain ⟨witness, c2⟩ := exists_conjugate_lie2 γ⁻¹ 𝔫
  have hNNeZero : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hv0.ne'
  have un : ∀ {κ : Type} (b : Matrix (SymplecticIndex g) κ ℚ), intToRat e * b = N • b → ((N : ℝ)⁻¹ • cast2 ℝ (intToRat e)) * cast2 ℝ b - cast2 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← cast_mul5, k, ← Nat.cast_smul_eq_nsmul ℚ, cast_smul3, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ hNNeZero, one_smul, sub_self]
  have hLeMul3 : ∀ b ∈ baseChangeSubmodule ℝ B, ((N : ℝ)⁻¹ • cast2 ℝ (intToRat e)) * b = b := fun b hb =>
    sub_eq_zero.1 (span_induction_cast (leftMulLinearMap _ - LinearMap.id) ⊥ (fun b hb => un b (k2 b hb).1) b hb)
  have i0 := F.cut_out_of_split_gadget locUnif hAdmissible42 t1 u hGen17 (ε := (N : ℝ)⁻¹ • cast2 ℝ (intToRat e)) (by
      have := congrArg (fun M => cast2 ℝ (intToRat M)) e2
      simp only [uniformHeightOrSubspace.G.rat_matrix_mul, cast_mul5, show intToRat (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [intToRat, J, one_apply], cast_J] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (linearMap_mem_of_realSpan (leftMulLinearMap _ - LinearMap.id) ⊥ (fun b hb => un b (k1_2 b hb).1) Y hY)) hLeMul3
    (fun b hb => by
      rw [(F.auxInput6 g r _ p).2.2.1 _ _ t1, t2, hDen5 _ _ _ infinitesimal_symplectic_zero]
      have := add_mem (k2 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : MixedShimura2.modular_uniform_below_budget g _ ≤ specialHull (symmetricSpan r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.blockMatrix_add_smul] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show scaledBoxBudget b₀ 0 = 0 by simp [scaledBoxBudget]] using this)
    (by rw [hEstimate13, smul_mul_assoc]; exact Submodule.smul_mem _ _ hMem89) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ hWitness
      have k' := sub_eq_zero.1 (un (intToRat e) (by
        rw [← uniformHeightOrSubspace.G.rat_matrix_mul, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← hLeMul3 _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (intToRat e) = cast2 ℝ (intToRat e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [zilber_pink_of_orthogonal_to_both]
      convert k using 3
      ext; simp [realMatrix]) (hEstimate13 ▸ hWidthBound) (hEstimate13 ▸ hMNonneg24)
  have hMem := F.strictHullCandidate_transport (F.matrix_condition_of_fixes_low_vectors (fixes_low_inv hγ)) c2 (F.strictHullCandidate_transport p c1 i0)
  rw [t2, ← F.arithmetic_action_of_mem, ii] at hMem
  have sp := F.row_span_bound_conjugate_split_lie hGen17 (P := (Fintype.card (SymplecticIndex g) + 2) * (N + 2) ^ 2) hv0 (by nlinarith [Nat.zero_le (Fintype.card (SymplecticIndex g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (SymplecticIndex g) * (N + 2) ^ 2)])
    (HasBoundedIntegralEntries.up (a := N ^ 2) ⟨v₀, int_matrix_bound_iff.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (SymplecticIndex g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨witness, hMem.1, hMem.2.1, hMem.2.2, (F.translateWitt (fixes_low_inv hγ) c2).1 _ (size_at_most_mono3 ⟨1, fixes_low_vectors_one, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, hOneLeZ2, hTransfer49⟩ => ⟨a, Z, hOneLeZ2, hTransfer49.trans (conjAct_one A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c
end MixedShimura2.Special2.G
end
section
namespace MixedShimura2.Special2.G
open Matrix Complex Siegel2 Filter Topology
open Siegel2.AnalyticUniformization (repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control placeDividesInt StructuralData adjointKron adTensor toReal2 realSpan3 DomainSizeBound conjHom modularAction IsSpanQuotient IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G hiding modular_uniform_below_budget exists_conj_invariant_lie_torsionMatrixCompatibility
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem exists_explicit_level_operator (height_bound_of_growth_and_placement : uniformHeightOrSubspace.TwistedOrbitSpanGenerators) (gp : PrimeAvoidingLevelStatement) (G R₀ : ℕ) (hB₀ : GrowthBounds.ScaleAtLeast65536 R₀) (hg₀ : G ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
    ∀ (Γ : Type) [Group Γ] (σ σ' : Γ →* SubFamily G) (α α' : SubFamily G) (A : Set Γ)
    (y : TensorMatrix G ℤ) (K : ℕ) (B : ℝ), Submonoid.closure A = ⊤ → (∀ γ, CongruentMod 4 (σ γ).1 1) → (∀ γ, CongruentMod 4 (σ' γ).1 1) → 2 ≤ B →
    Control B (adjointKron α * y * adjointKron α'⁻¹) → uniformHeightOrSubspace.TaggedSlotIndex (conjHom α σ) A B → uniformHeightOrSubspace.TaggedSlotIndex (conjHom α' σ') A B → ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧
      (levelPowerOperator : ℝ) ≤ B ^ (K + 2) ^ c ∧ FewOptimal2 K c levelPowerOperator fun γ => adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ := by
  obtain ⟨c₃, hConst10, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement G R₀ hB₀ hg₀
  obtain ⟨c₄, hCFourGrowth, gp⟩ := gp ((SymplecticIndex G × SymplecticIndex G) × (SymplecticIndex G × SymplecticIndex G)) _ (hB₀.E 1) (ZilberPink3.R.card_symplectic_index_fourth_le hB₀ hg₀)
  rw [GrowthBounds.E_comp] at hCFourGrowth
  refine ⟨c₃ + 1 + c₄, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 4) hB₀ ?_) (by norm_num); repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun Γ _ σ σ' α α' A y K B gen f f' hB hy s s' => ?_⟩
  obtain ⟨b, -⟩ := height_bound_of_growth_and_placement Γ _ _ A _ _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  let e : TensorMatrix G ℤ →+ ((SymplecticIndex G × SymplecticIndex G) × (SymplecticIndex G × SymplecticIndex G) → ℤ) := AddMonoidHom.mk' (fun y q => y q.1 q.2) fun _ _ => rfl
  let e' : ((SymplecticIndex G × SymplecticIndex G) × (SymplecticIndex G × SymplecticIndex G) → ℤ) →+ TensorMatrix G ℤ :=
    AddMonoidHom.mk' (fun y => of fun a b => y (a, b)) fun _ _ => rfl
  have z : ∀ γ, adjointKron (conjHom α σ γ) * (adjointKron α * y * adjointKron α'⁻¹) * adjointKron (conjHom α' σ' γ)⁻¹ =
      adjointKron α * (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹) * adjointKron α'⁻¹ := fun γ => by
    rw [conjHom_apply, conjHom_apply, _root_.conj_inv, kroneckerConj_mul, kroneckerConj_mul, kroneckerConj_mul, kroneckerConj_mul]
    linear_combination (norm := noncomm_ring) adjointKron α * adjointKron (σ γ) * kroneckerConj_inv_mul α * y * adjointKron α'⁻¹ * adjointKron α' * adjointKron (σ' γ)⁻¹ * adjointKron α'⁻¹
      + adjointKron α * adjointKron (σ γ) * y * kroneckerConj_inv_mul α' * adjointKron (σ' γ)⁻¹ * adjointKron α'⁻¹
  obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := gp Γ (fun γ => e (adjointKron (conjHom α σ γ) * (adjointKron α * y * adjointKron α'⁻¹) * adjointKron (conjHom α' σ' γ)⁻¹)) A K
    (B ^ (c₃ + 1)) gen (fun γ => by
      obtain ⟨M, h⟩ := twistMap2 (conjHom α σ) (conjHom α' σ') (fun γ => conjugate_congruent_one_mod_four α (f γ)) (fun γ => conjugate_congruent_one_mod_four α' (f' γ))
        (adjointKron α * y * adjointKron α'⁻¹) γ
      exact ⟨e.comp (M.comp e'), fun δ => congrArg e (h δ)⟩) (hB.trans (scale_le_level_bound hB _)) fun k γ hw i =>
      ((b k γ hw).1 i.1 i.2).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  have hCancelLeftRight : ∀ x, adjointKron α⁻¹ * (adjointKron α * x * adjointKron α'⁻¹) * adjointKron α' = x := fun x => by
    linear_combination (norm := noncomm_ring) kroneckerConj_inv_mul α * x * adjointKron α'⁻¹ * adjointKron α' + x * kroneckerConj_inv_mul α'
  refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans ?_, fun l hl hd φ ⟨γ, h⟩ => ?_⟩
  · rw [← pow_mul, pow_add (K + 2)]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  · simp only [z] at level7
    have := level7 l hl hd (φ.comp (((AddMonoidHom.mulRight (adjointKron α')).comp (AddMonoidHom.mulLeft (adjointKron α⁻¹))).comp e'))
    obtain ⟨j, k⟩ := this.resolve_left fun k => h ((congrArg φ (hCancelLeftRight _)).symm.trans (k γ))
    refine ⟨j, has_small_quotient_mono (fun γ ⟨γ', s, k1_2, k2⟩ => ⟨γ', s, fun i => ?_, k2.trans (congrArg φ (hCancelLeftRight _)).symm.dvd⟩) (by omega) k⟩
    have := dvdEntries_mul_right (dvdEntries_mul_left (adjointKron α) k1_2) (adjointKron α'⁻¹) i.1 i.2
    rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] at this
theorem explicit_statement_of_inputs (F : Frame2) (exists_singleton_norm_lower_bound : hCoordBounds) (height_bound_of_growth_and_placement : uniformHeightOrSubspace.TwistedOrbitSpanGenerators) (gp : PrimeAvoidingLevelStatement) (e1 : SegmentOutputsStatement) (e2 : UnipotentSpecialStatement) (htPos2 : ApproximableReductionStatement) : CongruenceOrbitStatement :=
  fun g r M c₀ d _ R₀ hB₀ hg₀ hr₀ hMBound hc₀ hd₀ => by
  obtain ⟨c₁, hConstPos5, htPos2⟩ := htPos2 g r c₀ d R₀ hB₀ hg₀ hr₀ hc₀ hd₀
  obtain ⟨c₂, hcTwoBound, hc2Spec⟩ := exists_explicit_level_operator height_bound_of_growth_and_placement gp (g + r) _ (hB₀.E 1) (ZilberPink3.R.add_le_E_one hB₀ hg₀ hr₀)
  rw [GrowthBounds.E_comp] at hcTwoBound
  obtain ⟨c₃, hConst10, e2⟩ := e2 g r R₀ hB₀ hg₀ hr₀
  obtain ⟨c₄, hCFourBound, pb⟩ := GrowthBounds.exists_pow_bound_const_mul 3 (c₁ + c₂ + 1)
  refine ⟨c₁ + c₂ + (c₁ + 2) * c₃ + c₄, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 40) hB₀ ?_) (by norm_num); rw [hCFourBound, Nat.ceil_ofNat]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun X hX => ?_⟩
  obtain ⟨B, hBBound, e1⟩ := e1 g r M (2 ^ X ^ c₁) (R₀ + 2 ^ X ^ c₁) (hB₀.mono (Nat.le_add_right _ _)) (le_add_right hg₀)
    (le_add_right hr₀) (le_add_right hMBound) (Nat.le_add_left _ _)
  refine ⟨B, ZilberPink3.R.shift (hB₀.E 42) (GrowthBounds.le_E _ _) (GrowthBounds.up hConstPos5) le_rfl hBBound, fun e _ h S Γ ρ hd hdLe => ?_⟩
  clear hBBound hConstPos5 hcTwoBound hConst10 hCFourBound
  obtain ⟨s, y, n, β, hBetaCond, T, π, A, α, hConj9, D, gen, b1, b2, a, ha, s1, s2, ad⟩ := htPos2 X e h S Γ ρ hX hd hdLe
  refine ⟨s, y, n, β, hBetaCond, T, hConj9, fun K κ t => ?_⟩
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hE : (2 : ℝ) ≤ 2 ^ X ^ c₁ := le_self_pow₀ (by norm_num) (by positivity)
  have hTwoPowLeCube : (2 : ℝ) ^ X ^ c₁ ≤ (2 ^ X ^ c₁) ^ 3 := scale_le_level_bound hE 2
  have hRhoBound : ∀ j γ, CongruentMod 4 (ρ j γ).1 1 := fun j γ p q => by
    have := (hdLe.grp γ).2.1 (chartData4 j p) (chartData4 j q)
    rw [(hdLe.grp γ).1, ← productEmbedding_one] at this
    change _ ∣ (block3 j j (pairedConstruction fun j => (ρ j γ).1) - block3 j j (pairedConstruction fun _ => 1) : MatrixFamily (g + r) ℤ) p q at this
    rwa [block_diag, block_diag, if_pos rfl, if_pos rfl] at this
  have sh : ∀ j, uniformHeightOrSubspace.TaggedSlotIndex (conjHom (α j) (ρ j)) A ((2 ^ X ^ c₁) ^ 3) := fun j γ k =>
    ⟨bound_mono8 ((b1 j).2 γ (.inl k)).1 hTwoPowLeCube, bound_mono8 (matrix_bound_inv ((b1 j).2 γ (.inl k)).1) hTwoPowLeCube⟩
  have hW : (1 : ℝ) ≤ ((2 ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂ := one_le_pow₀ (by linarith)
  have hIteratedPowLeExp : ((((2 : ℝ) ^ X ^ c₁) ^ 3) ^ (K + 2) ^ c₂) ^ n ≤ Real.exp ((X + K) ^ (c₁ + c₂ + (c₁ + 2) * c₃ + c₄)) := by
    have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have := hConj9.card
    simp only [← pow_mul]
    refine (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) _).trans ?_
    rw [← Real.exp_nat_mul, mul_one]
    refine Real.exp_le_exp.2 (le_trans ?_ ((pb _ (by linarith)).trans
      (pow_le_pow_right₀ (by linarith) (Nat.le_add_left c₄ _))))
    push_cast
    calc _ ≤ ((X : ℝ) + K) ^ c₁ * 3 * (X + K) ^ c₂ * (X + K) := by
          have h1 : (X : ℝ) ≤ X + K := by linarith
          have h2 : (K : ℝ) + 2 ≤ X + K := by linarith
          have h3 : (n : ℝ) ≤ X + K := by linarith
          gcongr
      _ = _ := by ring
  have hα := fun j => (b1 j).1
  rcases t with t | t
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := combine_levels_of_finite_family hW (fun i => hBound6 ρ (fun u => (β i u).1) (κ i) (T i) (.inl t : CaseIndex g r M)) _
      fun i ⟨st, b, l1, routing_lower_bound⟩ => hc2Spec Γ (ρ true) (ρ false) (α true) (α false) A (adjointKron (κ i)) K _ gen (hRhoBound _) (hRhoBound _)
        (hE.trans hTwoPowLeCube) (by
          have := b2 i _ b (fixesLow_of_mem_closure st.1) l1 routing_lower_bound
          rw [← kroneckerConj_mul, ← kroneckerConj_mul]
          exact bound_mono8 (entryBound_kronecker this (entryBound_transpose (matrix_bound_inv this))) (ResidueVector hE).1) (sh _) (sh _)
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans hIteratedPowLeExp, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    refine (level7 (fun L z => ∀ A, intToRat A ∈ beta2 𝔲 (principalSymmetricBlock false p.2.1) → ∃ B, intToRat B ∈ beta2 𝔲 (principalSymmetricBlock true p.2.1) ∧ CongruentMod L (map_mem2 z A) B)
      (fun i ⟨st, b, l1, routing_lower_bound⟩ => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i monoElt => has_small_quotient_mono
        (fun γ ⟨γ', ⟨s, _, s1, s2⟩, hh⟩ => ⟨γ', 1, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i monoElt)⟩
    · by_contra ne
      have hTransport10 : ∀ γ, Siegel2.HasBoundedDuplicationModel (intToRat (ρ true γ * κ i * (ρ false γ)⁻¹).1) (beta2 𝔲 (principalSymmetricBlock false p.2.1)) (beta2 𝔲 (principalSymmetricBlock true p.2.1)) :=
        fun γ => conj_relation_of_maps_finrank_eq (fun A hA => by_contra fun k => ne ((exists_functional_divisibility_of_not_mem exists_singleton_norm_lower_bound hA (by rwa [act_kroneckerConj_eq_conjAct])).imp fun φ k =>
          ⟨⟨γ, by rw [← kroneckerConj_mul, ← kroneckerConj_mul]; exact k.1⟩, k.2⟩)) rk
      obtain ⟨π', D'⟩ := F.exists_conjugated_action_data D hα
      obtain ⟨δ, d1, -, -, hDelta25⟩ := F.exists_paired_action hα
      have hκ := fixesLow_of_mem_closure st.1
      have m := D.mem _ ⟨p, hp, rfl⟩
      have c := F.conj_normalizer_hull (𝔲 := ⊥) (F.product_mem_and_graph_eq (D.mem a ha)).1 d1
      rw [hDelta25 a (D.mem a ha)] at c
      have cl : (fun j => cond j (act2 (κ i).1 b) b) ∈ closure (paired_common_condition_proof S) :=
        mem_closure_of_tendsto (f := fun x : ℝ => fun j => principalSymmetricBlock j (β i (x * I)).1) (b := atTop)
          (tendsto_pi_nhds.2 (by rintro (_ | _); exacts [l1.2, routing_lower_bound.2]))
          ((eventually_gt_atTop 0).mono fun x hx => ⟨_, (hConj9.monoElt i).2 _ (by simpa [AnalyticUniformization.upperHalf] using hx), rfl⟩)
      have := e1 Γ _ π' _ 𝔲 (act2 (α false).1 b) (α true * κ i * (α false)⁻¹) (X ^ c₁) t D' u
        (fixes_low_vectors_mul (fixes_low_vectors_mul (hα _) hκ) (fixes_low_inv (hα _))) (by exact_mod_cast b2 i _ b hκ l1 routing_lower_bound) (F.action_mem_and_complexStructure l1.1 (hα _)).1
        (by
          convert F.action_mem_closure_image hα D.mem (by rintro (_ | _); exacts [l1.1, routing_lower_bound.1]) cl using 1
          funext j; cases j
          · rfl
          · change act2 _ (act2 _ _) = act2 _ (act2 _ _)
            rw [← F.action_mul12 l1.1 (fixes_low_vectors_mul (fixes_low_vectors_mul (hα _) hκ) (fixes_low_inv (hα _))) (hα _), inv_mul_cancel_right,
              F.action_mul12 l1.1 (hα _) hκ]) _ ⟨a, ha, rfl⟩ ((F.translateWitt d1 c).1 _ s1) s2
        (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (MixedShimura2.IsAdmissibleExtension _) (hDelta25 P (D.mem P hP))).mp (((F.translateWitt d1 c).2 _).2 (ad P hP))) _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        (fun γ => by
          refine conjugates_of_eq (conjugates_mul (conjugates_mul (F.conj_normalizer_hull (m true) (hα true)) (hTransport10 γ)) (conjugates_inv (F.conj_normalizer_hull (m false) (hα false)))) ?_
          simp only [conjHom_apply]; group) α hα
        (by rw [show (α true)⁻¹ * (α true * κ i * (α false)⁻¹) * α false = κ i by group]; exact st.1)
      simp only [modularAction, F.action_inv_cancel (m _) (hα _)] at this
      obtain ⟨⟨𝔮, N, hqPos4, hSpec42⟩, theta_structure_properties⟩ := this
      exact no ⟨⟨𝔮, N, hqPos4.trans (by rw [Nat.cast_pow]; exact pow_le_pow_right₀ (by linarith) (by omega)), hSpec42⟩, theta_structure_properties⟩
    · rw [s1 rfl, one_smul] at s2
      simp only [one_smul, ← kroneckerConj_mul]
      exact dividesEntries_tensor_sub_of_near s2
    · have := dvdEntries_mul_right k.2 ((ρ true γ' * κ i * (ρ false γ')⁻¹)⁻¹).1
      simp only [transformedAction] at this
      rw [sub_mul, mul_assoc B, coe_mul_coe_inv2, mul_one] at this
      simp only [← kroneckerConj_mul, act_kroneckerConj_int]
      exact this
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := combine_levels_of_finite_family hW (fun i => hBound6 ρ (fun u => (β i u).1) (κ i) (T i) (.inr t : CaseIndex g r M)) _
      fun i _ => hc2Spec Γ (ρ true) (ρ true) (α true) (α true) A (adTensor ((ρ true (T i)).1 - 1)) K _ gen (hRhoBound _) (hRhoBound _)
        (hE.trans hTwoPowLeCube) (by
          rw [kroneckerConj_conj_adMatrix, mul_sub, sub_mul, mul_one, coe_mul_coe_inv2]
          exact bound_mono8 (adMatrix_entryBound_two_mul (isLinearApproach_sub ((b1 true).2 _ (.inr ⟨i, rfl⟩)).1 isLinearApproach_one)) (ResidueVector hE).2) (sh _) (sh _)
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans hIteratedPowLeExp, fun p hp 𝔲 u rk => or_iff_not_imp_left.2 fun no l hl hd => ?_⟩
    simp only [adjoint_conj_commOp_eq_conj_element] at level7
    refine (level7 (fun L z => ∀ A, intToRat A ∈ beta2 (symmetricSpan r) (principalSymmetricBlock true p.2.1) → ∃ B, intToRat B ∈ beta2 (symmetricSpan r) (principalSymmetricBlock true p.2.1) ∧
      CongruentMod L (map_mem2 z A) B) (fun i monoElt => ?_) l hl hd).imp fun n₀ k => ⟨k.1, fun i monoElt => has_small_quotient_mono
        (fun γ ⟨γ', ⟨s, _, _, s2⟩, hh⟩ => ⟨γ', s, ?_, fun A hA => (hh A hA).imp fun B k => ⟨k.1, ?_⟩⟩) (by omega) (k.2 i monoElt)⟩
    · by_contra ne
      obtain ⟨γ, N, hqPos4, hSpec42, theta_structure_properties⟩ := e2 Γ ρ π _ (T i) _ D (hConj9.wittVariables i true).1 (hConj9.wittVariables i true).2 monoElt a ha s1 ad _ ⟨p, hp, rfl⟩
        fun γ => mem_normalizer_iff3.2 fun A hA => by_contra fun k => ne ((exists_functional_divisibility_of_not_mem exists_singleton_norm_lower_bound (z := adTensor ((ρ true (γ * T i * γ⁻¹)).1 - 1)) hA (by
          rwa [show Matrix.map _ (Int.cast : ℤ → ℚ) = _ from adMatrix_map_ringHom (Int.castRingHom ℚ) _, apply_adTensor])).imp
            fun φ k => ⟨⟨γ, k.1⟩, k.2⟩)
      refine no ⟨γ, N, hqPos4, hSpec42.trans (le_trans ?_ (pow_le_pow_right₀ (by linarith)
        (show (c₁ + 2) * c₃ ≤ _ by omega))), theta_structure_properties⟩
      have h5 : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
      have hFourLeXSq : (4 : ℝ) ≤ X ^ 2 := by nlinarith
      rw [pow_mul, pow_add, Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · rw [← adMatrix_smul, ← adMatrix_sub]; exact dividesEntries_map s2
    · rw [apply_adTensor]; exact k.2
end MixedShimura2.Special2.G
end
