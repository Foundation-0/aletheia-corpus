/- Reading edition
Proves compatibility of reindexed block sums with matrix operations and tangent
evaluation, then constructs Lie algebras describing fibers and paired admissible loci.
-/

import P.MixedShimura.C.ComplexStructureBlockSumCorollary
import P.MixedShimura.S.SymplecticBlockSumOfMixedSpaces
import P.MixedShimura.R.RationalSpansAndFunctionals
import P.MixedShimura.P.PeriodIndicesAndLieValueContext
import P.MixedShimura.C.ConjugationTransportOfLieData

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.BlockLieProducts
open Matrix Complex Siegel2 MixedShimura2.LT.BlockSum
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

section
variable {R : Type} [CommRing R]
theorem matrix_ext_of_reindexed_entries {M N : MatrixFamily ((g₁ + g) + (r₁ + r)) R}
    (h : ∀ u v, M (symplecticSumEquiv g₁ r₁ g r u) (symplecticSumEquiv g₁ r₁ g r v) = N (symplecticSumEquiv g₁ r₁ g r u) (symplecticSumEquiv g₁ r₁ g r v)) : M = N := by
  ext x y
  obtain ⟨u, rfl⟩ := (symplecticSumEquiv g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (symplecticSumEquiv g₁ r₁ g r).surjective y
  exact h u v
variable (A A' : MatrixFamily (g₁ + r₁) R) (B B' : MatrixFamily (g + r) R)
theorem blockSum_add_blockSum : left_auxiliary_condition_proof A B + left_auxiliary_condition_proof A' B' = left_auxiliary_condition_proof (A + A') (B + B') := matrix_ext_of_reindexed_entries fun u v => by
  simp only [Matrix.add_apply, symplecticBlockSum_apply_equiv]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem blockSum_sub_blockSum : left_auxiliary_condition_proof A B - left_auxiliary_condition_proof A' B' = left_auxiliary_condition_proof (A - A') (B - B') := matrix_ext_of_reindexed_entries fun u v => by
  simp only [Matrix.sub_apply, symplecticBlockSum_apply_equiv]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem smul_blockSum (c : R) : c • left_auxiliary_condition_proof A B = left_auxiliary_condition_proof (c • A) (c • B) := matrix_ext_of_reindexed_entries fun u v => by
  simp only [Matrix.smul_apply, symplecticBlockSum_apply_equiv]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem blockSum_zero_zero : left_auxiliary_condition_proof (0 : MatrixFamily (g₁ + r₁) R) (0 : MatrixFamily (g + r) R) = 0 := by
  rw [symplecticBlockSum_eq_reindex, fromBlocks_zero]; rfl
theorem blockSum_one_one : left_auxiliary_condition_proof (1 : MatrixFamily (g₁ + r₁) R) (1 : MatrixFamily (g + r) R) = 1 := by
  rw [symplecticBlockSum_eq_reindex, fromBlocks_one, reindex_apply, submatrix_one_equiv]
variable {A A' B B'}
theorem blockSum_injective (h : left_auxiliary_condition_proof A B = left_auxiliary_condition_proof A' B') : A = A' ∧ B = B' :=
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  ⟨this.1, this.2.2.2⟩
theorem blockSum_form_condition_iff : IsInfinitesimallySymplectic (left_auxiliary_condition_proof A B) ↔ IsInfinitesimallySymplectic A ∧ IsInfinitesimallySymplectic B := by
  have hJBlockEq : (J (Fin ((g₁ + g) + (r₁ + r))) R) = left_auxiliary_condition_proof (J (Fin (g₁ + r₁)) R) (J (Fin (g + r)) R) := matrix_ext_of_reindexed_entries fun u v => by
    rw [symplecticBlockSum_apply_equiv]
    rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
      simp [sumEquiv_inl_inl, sumEquiv_inl_inr, sumEquiv_inr_inl, sumEquiv_inr_inr, Matrix.J, one_apply, (blockIndexEquiv g₁ r₁ g r).injective.eq_iff]
  rw [IsInfinitesimallySymplectic, hJBlockEq, symplecticBlockSum_transpose, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_add_blockSum, ← blockSum_zero_zero]
  exact ⟨blockSum_injective, fun h => congrArg₂ left_auxiliary_condition_proof h.1 h.2⟩
theorem mulVec_low_eq_smul_iff (B : MatrixFamily (g + r) R) (c : R) (j : Fin r) : B *ᵥ low R g j = c • low R g j ↔
    ∀ y, B y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then c else 0 := by
  simp [funext_iff, mulVec, dotProduct, low, Pi.single_apply]
theorem blockSum_low_action_iff (c : R) : (∀ j, left_auxiliary_condition_proof A B *ᵥ low R (g₁ + g) j = c • low R (g₁ + g) j) ↔
    (∀ j, A *ᵥ low R g₁ j = c • low R g₁ j) ∧ ∀ j, B *ᵥ low R g j = c • low R g j := by
  simp only [mulVec_low_eq_smul_iff]
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [← boxComm_inl_natAdd, ← sumEquiv_inl_inl, (symplecticSumEquiv g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, symplecticBlockSum_apply_equiv]
  · rw [← boxComm_inr_natAdd, ← sumEquiv_inr_inl, (symplecticSumEquiv g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, symplecticBlockSum_apply_equiv]
end

theorem mem_rationalSpan_iff_forall_functional {𝔩 : Lie G} {X : MatrixFamily G ℂ} : X ∈ degreeBlock 𝔩 ↔ ∀ f : ℂ →ₗ[ℚ] ℚ, X.map f ∈ 𝔩 :=
  LocalUniformization.mem_scalar_extension_iff_map_mem (U := 𝔩.toSubmodule)
theorem toC_blockSum (A : MatrixFamily (g₁ + r₁) ℚ) (B : MatrixFamily (g + r) ℚ) : toC (left_auxiliary_condition_proof A B) = left_auxiliary_condition_proof (toC A) (toC B) :=
  symplecticBlockSum_map _ Rat.cast_zero A B

def ev (T : CoordinateFamily G) : MatrixFamily G ℂ →ₗ[ℂ] CoordinateFamily G where
  toFun M := periodGraphQuotient T * M * periodGraphInclusion T
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem tangentSpace_eq_map_ev (𝔩 : Lie G) (T : CoordinateFamily G) : lieTangentSubspace 𝔩 T = (degreeBlock 𝔩).map (ev T) := by
  rw [lieTangentSubspace, degreeBlock, Submodule.map_span, ← Set.image_comp]; rfl
theorem ev_eq_matrix_expression (T : CoordinateFamily G) (M : MatrixFamily G ℂ) :
    ev T M = M.toBlocks₁₁ * T + M.toBlocks₁₂ + -T * (M.toBlocks₂₁ * T + M.toBlocks₂₂) := by
  show periodGraphQuotient T * M * periodGraphInclusion T = _
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [Matrix.mul_assoc, periodGraphInclusion, periodGraphQuotient, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.one_mul]
theorem ev_blockSum_zero_left (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (B : MatrixFamily (g + r) ℂ) :
    ev (reindexedBlockDiagonal s T) (left_auxiliary_condition_proof 0 B) = reindexedBlockDiagonal 0 (ev T B) := by
  have h : -reindexedBlockDiagonal s T = reindexedBlockDiagonal (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [siegelBlockSum_add, add_neg_cancel, add_neg_cancel, siegelBlockSum_eq_reindex, fromBlocks_zero]; rfl)
  conv_rhs => rw [← (ev s).map_zero]
  simp only [ev_eq_matrix_expression, h, symplecticBlockSum_toBlocks, siegelBlockSum_mul, siegelBlockSum_add]

theorem proj {T : CoordinateFamily G} {K : MatrixFamily G ℂ} (h1 : K * periodGraphInclusion T = I • periodGraphInclusion T) (h2 : periodGraphQuotient T * K = -I • periodGraphQuotient T) (Z : MatrixFamily G ℂ) :
    ev T ((1 + I • K) * Z * (1 - I • K)) = (4 : ℂ) • ev T Z ∧ (ev T Z = 0 → (1 + I • K) * Z * (1 - I • K) = 0) := by
  constructor
  · have a1 : periodGraphQuotient T * (1 + I • K) = (2 : ℂ) • periodGraphQuotient T := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, two_smul]
    have a2 : (1 - I • K) * periodGraphInclusion T = (2 : ℂ) • periodGraphInclusion T := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    show periodGraphQuotient T * ((1 + I • K) * Z * (1 - I • K)) * periodGraphInclusion T = (4 : ℂ) • (periodGraphQuotient T * Z * periodGraphInclusion T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.mul_assoc, a2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
  · intro (h : periodGraphQuotient T * Z * periodGraphInclusion T = 0)
    have a1 : (1 + I • K) * periodGraphInclusion T = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
    have a2 : periodGraphQuotient T * (1 - I • K) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self]
    generalize 1 + I • K = M at a1
    generalize 1 - I • K = N at a2
    have b1 : M = M.toCols₁ * periodGraphQuotient T := by
      rw [← fromCols_toCols M, periodGraphInclusion, fromCols_mul_fromRows, Matrix.mul_one] at a1
      rw [periodGraphQuotient, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right a1, fromCols_toCols]
    have b2 : N = periodGraphInclusion T * N.toRows₂ := by
      rw [← fromRows_toRows N, periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at a2
      rw [periodGraphInclusion, fromRows_mul, Matrix.one_mul, ← a2, fromRows_toRows]
    rw [b1, b2, ← Matrix.mul_assoc, Matrix.mul_assoc M.toCols₁, Matrix.mul_assoc M.toCols₁, h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem exists_lie_algebra_for_block_fiber (h4 : ComplexStructureEquivariance) (𝔥 : Lie ((g₁ + g) + (r₁ + r))) (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (h : IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T)) :
    ∃ 𝔨, TorsionMatrixCompatibility 𝔨 T ∧ lieLocus 𝔨 T = {T' | IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal s T')} ∧ ∀ Δ, Δ ∈ lieTangentSubspace 𝔨 T ↔ reindexedBlockDiagonal 0 Δ ∈ lieTangentSubspace 𝔥 (reindexedBlockDiagonal s T) := by
  let 𝔨 : Lie (g + r) :=
    { carrier := {B | left_auxiliary_condition_proof (0 : MatrixFamily (g₁ + r₁) ℚ) B ∈ 𝔥}
      zero_mem' := show left_auxiliary_condition_proof 0 0 ∈ 𝔥 by rw [blockSum_zero_zero]; exact zero_mem 𝔥
      add_mem' := fun {A B} hA hB => by
        have := 𝔥.add_mem hA hB
        rwa [blockSum_add_blockSum, add_zero] at this
      smul_mem' := fun c A hA => by
        have := 𝔥.smul_mem c hA
        rwa [smul_blockSum, smul_zero] at this
      lie_mem' := fun {A B} hA hB => by
        have := 𝔥.lie_mem hA hB
        rwa [Ring.lie_def, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum, sub_self] at this }
  have hk : ∀ B, B ∈ degreeBlock 𝔨 ↔ left_auxiliary_condition_proof 0 B ∈ degreeBlock 𝔥 := fun B => by
    rw [mem_rationalSpan_iff_forall_functional, mem_rationalSpan_iff_forall_functional]
    refine forall_congr' fun f => ?_
    rw [symplecticBlockSum_map _ f.map_zero, Matrix.map_zero _ f.map_zero]; rfl
  obtain ⟨hs, hT⟩ := (siegelBlockSum_mem_mixed_iff s T).1 h.1
  have hg := complexStructure_siegelBlockSum h4 s T h.1
  have hCommutatorMem : ∀ Z ∈ degreeBlock 𝔥, inducedMap (reindexedBlockDiagonal s T) * Z - Z * inducedMap (reindexedBlockDiagonal s T) ∈ degreeBlock 𝔥 := fun Z hDataZ => by
    have := scaleFactor5.ad_mem_degreeBlock 𝔥 _ h.2.2 Z hDataZ
    rwa [scaleFactor5.ad_apply2] at this
  refine ⟨𝔨, ⟨hT, fun B hB => ?_, fun B hB => (hk _).2 ?_⟩, Set.ext fun T' => ?_, fun Δ => ?_⟩
  · obtain ⟨a1, c, a2⟩ := h.2.1 _ hB
    exact ⟨(blockSum_form_condition_iff.1 a1).2, c, ((blockSum_low_action_iff c).1 a2).2⟩
  · have := hCommutatorMem _ ((hk (toC B)).1 (Submodule.subset_span ⟨B, hB, rfl⟩))
    rwa [hg, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum, mul_zero, zero_mul, sub_self] at this
  · have e : reindexedBlockDiagonal s T' ∈ siegelBlockMatrices _ _ → (inducedMap T' - inducedMap T ∈ degreeBlock 𝔨 ↔ inducedMap (reindexedBlockDiagonal s T') ∈ degreeBlock 𝔥) := fun h' => by
      rw [hk, ← sub_self (inducedMap s), ← blockSum_sub_blockSum, ← hg, ← complexStructure_siegelBlockSum h4 s T' h', (degreeBlock 𝔥).sub_mem_iff_left h.2.2]
    exact ⟨fun h' => have := (siegelBlockSum_mem_mixed_iff s T').2 ⟨hs, h'.1⟩; ⟨this, h.2.1, (e this).1 h'.2⟩,
      fun h' => ⟨((siegelBlockSum_mem_mixed_iff s T').1 h'.1).2, (e h'.1).2 h'.2.2⟩⟩
  · rw [tangentSpace_eq_map_ev, tangentSpace_eq_map_ev]
    refine ⟨?_, fun ⟨Z, hDataZ, e⟩ => ?_⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, (hk B).1 hB, ev_blockSum_zero_left s T B⟩
    obtain ⟨B, rfl⟩ : ∃ B, ev T B = Δ := ⟨fromBlocks 0 Δ 0 0, by simp [ev_eq_matrix_expression]⟩
    obtain ⟨a1, a2, a3⟩ := scaleFactor5.complex_structure_eigen_relations h4 h.1
    obtain ⟨b1, b2, -⟩ := scaleFactor5.complex_structure_eigen_relations h4 hT
    have c1 := (proj a1 a2 (Z - left_auxiliary_condition_proof 0 B)).2 (by rw [map_sub, e, ev_blockSum_zero_left, sub_self])
    have c2 : (1 + I • inducedMap (reindexedBlockDiagonal s T)) * Z * (1 - I • inducedMap (reindexedBlockDiagonal s T)) ∈ degreeBlock 𝔥 := by
      have := sub_mem ((degreeBlock 𝔥).smul_mem I (hCommutatorMem Z hDataZ)) ((degreeBlock 𝔥).smul_mem (2 : ℂ)⁻¹ (hCommutatorMem _ (hCommutatorMem Z hDataZ)))
      generalize inducedMap (reindexedBlockDiagonal s T) = K at a3 this
      have hKSqNeg : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
      convert this using 1
      simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        I_mul_I, mul_assoc, a3, hKSqNeg, mul_neg]
      module
    rw [mul_sub _ Z, sub_mul, sub_eq_zero] at c1
    rw [c1, hg, ← blockSum_one_one, smul_blockSum, blockSum_add_blockSum, blockSum_sub_blockSum, symplecticBlockSum_mul, symplecticBlockSum_mul, mul_zero, zero_mul, ← hk] at c2
    refine ⟨_, (degreeBlock 𝔨).smul_mem (4 : ℂ)⁻¹ c2, ?_⟩
    rw [map_smul, (proj b1 b2 B).1, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]

theorem matrixBlock (h4 : ComplexStructureEquivariance) {X : CoordinateFamily ((g₁ + g) + (r₁ + r))} (hX : X ∈ siegelBlockMatrices (g₁ + g) (r₁ + r)) {Y : MatrixFamily (g₁ + r₁) ℂ}
    {Y' : MatrixFamily (g + r) ℂ} (h : inducedMap X = left_auxiliary_condition_proof Y Y') : ∃ s T, X = reindexedBlockDiagonal s T := by
  obtain ⟨Z, hDataZ⟩ := SiegelCoordinateChart.T.exists_period_factor_of_intertwine (h4 _ _ X hX).1 (h4 _ _ X hX).1 (a := left_auxiliary_condition_proof (fromBlocks 1 0 0 1) (fromBlocks 0 0 0 0))
    (by rw [h, symplecticBlockSum_mul, symplecticBlockSum_mul]; simp)
  have h0 : reindexedBlockDiagonal (0 : CoordinateFamily (g₁ + r₁)) (0 : CoordinateFamily (g + r)) = 0 := by rw [siegelBlockSum_eq_reindex, fromBlocks_zero]; rfl
  rw [← fromBlocks_toBlocks (left_auxiliary_condition_proof _ _), periodGraphInclusion, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hDataZ
  simp only [symplecticBlockSum_toBlocks, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h0,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at hDataZ
  obtain ⟨h1, rfl⟩ := hDataZ
  obtain ⟨W, rfl⟩ := (reindex (blockIndexEquiv g₁ r₁ g r) (blockIndexEquiv g₁ r₁ g r)).surjective X
  rw [siegelBlockSum_eq_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, ← reindex_apply,
    ← reindex_apply] at h1
  have h2 := (reindex (blockIndexEquiv g₁ r₁ g r) (blockIndexEquiv g₁ r₁ g r)).injective h1
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h2
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h2
  refine ⟨W.toBlocks₁₁, W.toBlocks₂₂, congrArg _ ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks W, h2.2.1, ← h2.2.2.1]

theorem exists_lie_paired_admissible_locus (h4 : ComplexStructureEquivariance) (𝔮 𝔟 ambientLie : Lie (g + r)) (hP : ∀ A ∈ 𝔮, IsParabolicInfinitesimal A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : ambientLie ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)), ∀ X, IsAdmissibleExtension 𝔥 X ↔ ∃ T T', X = reindexedBlockDiagonal T T' ∧ IsAdmissibleExtension 𝔮 T ∧ IsAdmissibleExtension ambientLie T' ∧ T' ∈ lieLocus 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ ambientLie, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = left_auxiliary_condition_proof A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, blockSum_zero_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, hKSqNeg, rfl⟩ ⟨B, b1, B', b2, hDiffMem10, hBMulVec, rfl⟩
        exact ⟨_, add_mem a1 b1, _, add_mem a2 b2, add_sub_add_comm A' B' A B ▸ add_mem a3 hDiffMem10,
          fun j => by rw [add_mulVec, add_mulVec, hKSqNeg, hBMulVec], blockSum_add_blockSum ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, hKSqNeg, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, ambientLie.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, hKSqNeg], smul_blockSum ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, hKSqNeg, rfl⟩ ⟨B, b1, B', b2, hDiffMem10, hBMulVec, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 b1, _, ambientLie.lie_mem a2 b2, ?_,
          fun j => (z _ (hq a2) _ (hq b2) j).trans (z _ a1 _ b1 j).symm, by
            rw [Ring.lie_def, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ hDiffMem10) ((𝔟.mem_normalizer_iff _).1 (hn (hq b2)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, hKSqNeg⟩ : ∃ Y ∈ degreeBlock 𝔮, ∃ Y' ∈ degreeBlock ambientLie, Y' - Y ∈ degreeBlock 𝔟 ∧ inducedMap X = left_auxiliary_condition_proof Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ degreeBlock 𝔮, ∃ Y' ∈ degreeBlock ambientLie, Y' - Y ∈ degreeBlock 𝔟 ∧ M = left_auxiliary_condition_proof Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, blockSum_zero_zero.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, toC_blockSum A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, b1, B', b2, hDiffMem10, rfl⟩
        exact ⟨_, add_mem a1 b1, _, add_mem a2 b2, add_sub_add_comm A' B' A B ▸ add_mem a3 hDiffMem10, blockSum_add_blockSum ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (degreeBlock 𝔮).smul_mem c a1, _, (degreeBlock ambientLie).smul_mem c a2, smul_sub c A' A ▸ (degreeBlock 𝔟).smul_mem c a3, smul_blockSum ..⟩
    obtain ⟨T, T', rfl⟩ := matrixBlock h4 h.1 hKSqNeg
    obtain ⟨rfl, rfl⟩ := blockSum_injective ((complexStructure_siegelBlockSum h4 T T' h.1).symm.trans hKSqNeg)
    obtain ⟨b1, b2⟩ := (siegelBlockSum_mem_mixed_iff T T').1 h.1
    exact ⟨T, T', rfl, ⟨b1, hP, a1⟩, ⟨b2, fun A hA => hP A (hq hA), a2⟩, b2, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (siegelBlockSum_mem_mixed_iff T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, mem_rationalSpan_iff_forall_functional.2 fun f => ⟨_, mem_rationalSpan_iff_forall_functional.1 a1.2.2 f, _, mem_rationalSpan_iff_forall_functional.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (inducedMap T') (inducedMap T) ▸ mem_rationalSpan_iff_forall_functional.1 a3.2 f, fun j => ?_, by
        rw [complexStructure_siegelBlockSum h4 T T' hm, symplecticBlockSum_map _ f.map_zero]⟩⟩
    · rintro _ ⟨A, b1, A', b2, -, hBMulVec, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A b1
      exact ⟨blockSum_form_condition_iff.2 ⟨c1, (hP A' (hq b2)).1⟩, c, (blockSum_low_action_iff c).2 ⟨c2, fun j => (hBMulVec j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ siegelBlockMatrices g r, (inducedMap T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (mulVec_low_eq_smul_iff _ _ j).2 fun y => by
          rw [Matrix.map_apply, (mulVec_low_eq_smul_iff _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem block_product_locus_properties (hL2 : Siegel2.GramDeterminantBounds) (h2 : JacobiGroupLiftStatement) (h3 : MixedCoordinateStatement) (h4 : ComplexStructureEquivariance) : ProductCompatibilityStatement := fun _ _ _ _ =>
  ⟨fun s T => ⟨siegelBlockSum_mem_mixed_iff s T, fun c => reducedMixed_siegelBlockSum c s T, complexStructure_siegelBlockSum h4 s T⟩, exists_blockSum_group_element hL2 h2 h3, exists_lie_algebra_for_block_fiber h4,
    fun 𝔮 𝔟 ambientLie hP _ => exists_lie_paired_admissible_locus h4 𝔮 𝔟 ambientLie hP⟩

end MixedShimura2.BlockLieProducts
