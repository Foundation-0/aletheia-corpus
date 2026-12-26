/- Reading edition
Studies block diagonal sums of matrices for product period points, showing compatibility
with Lie brackets and evaluation, a rank formula through kernels, and assembling the
product lemma for algebraic monodromy.
-/

import P.MixedShimura.O.OptimalCountingInputStatements
import P.MixedShimura.B.BlockLieActionsAndProductLoci

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MixedShimura2.BlockLieProducts MixedShimura2.LT.BlockSum Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r : ℕ}

theorem blockSum_bracket (A A' : MatrixFamily (g₁ + r₁) ℚ) (B B' : MatrixFamily (g + r) ℚ) : ⁅left_auxiliary_condition_proof A B, left_auxiliary_condition_proof A' B'⁆ = left_auxiliary_condition_proof ⁅A, A'⁆ ⁅B, B'⁆ := by
  rw [Ring.lie_def, symplecticBlockSum_mul, symplecticBlockSum_mul, blockSum_sub_blockSum]; rfl
theorem partner_product_induction (h4 : ComplexStructureEquivariance) {s : CoordinateFamily (g₁ + r₁)} {T : CoordinateFamily (g + r)} (h : reindexedBlockDiagonal s T ∈ siegelBlockMatrices _ _)
    (P : MatrixFamily (g₁ + r₁) ℚ → MatrixFamily (g + r) ℚ → Prop) (p0 : P 0 0)
    (pa : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B') ∧ P ⁅A, A'⁆ ⁅B, B'⁆)
    (hSmul13 : ∀ (c : ℚ) A B, P A B → P (c • A) (c • B)) (hMapped6 : ∀ f : ℂ →ₗ[ℚ] ℚ, P ((inducedMap s).map f) ((inducedMap T).map f)) :
    ∀ Z ∈ partner (reindexedBlockDiagonal s T), ∃ A B, P A B ∧ Z = left_auxiliary_condition_proof A B := by
  let 𝔥 : Lie ((g₁ + g) + (r₁ + r)) :=
    { carrier := {Z | ∃ A B, P A B ∧ Z = left_auxiliary_condition_proof A B}
      zero_mem' := ⟨0, 0, p0, blockSum_zero_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).1, blockSum_add_blockSum ..⟩
      smul_mem' := by
        rintro c _ ⟨A, B, a, rfl⟩
        exact ⟨_, _, hSmul13 c _ _ a, smul_blockSum ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).2, blockSum_bracket ..⟩ }
  have k : partner (reindexedBlockDiagonal s T) ≤ 𝔥 := sInf_le (mem_rationalSpan_iff_forall_functional.2 fun f => ⟨_, _, hMapped6 f, by
    rw [complexStructure_siegelBlockSum h4 s T h, symplecticBlockSum_map _ f.map_zero]⟩)
  exact fun Z hDataZ => k hDataZ

theorem ev_product_blockSum (s : CoordinateFamily (g₁ + r₁)) (T : CoordinateFamily (g + r)) (A : MatrixFamily (g₁ + r₁) ℂ) (B : MatrixFamily (g + r) ℂ) :
    ev (reindexedBlockDiagonal s T) (left_auxiliary_condition_proof A B) = reindexedBlockDiagonal (ev s A) (ev T B) := by
  have h : -reindexedBlockDiagonal s T = reindexedBlockDiagonal (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [siegelBlockSum_add, add_neg_cancel, add_neg_cancel, siegelBlockSum_eq_reindex, fromBlocks_zero]; rfl)
  simp only [ev_eq_matrix_expression, h, symplecticBlockSum_toBlocks, siegelBlockSum_mul, siegelBlockSum_add]
theorem finrank_eq_map_add_ker {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (π : X →ₗ[ℂ] V) (ι : W →ₗ[ℂ] X) (hι : Function.Injective ι)
    (K : Submodule ℂ W) (h : U ⊓ LinearMap.ker π = K.map ι) : finrank ℂ U = finrank ℂ (U.map π) + finrank ℂ K := by
  rw [← LinearMap.finrank_range_add_finrank_ker (π.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective ι hι K).finrank_eq, ← h, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype]
def blockSumLinearMap (g₁ r₁ g r : ℕ) : CoordinateFamily (g₁ + r₁) × CoordinateFamily (g + r) →ₗ[ℂ] CoordinateFamily ((g₁ + g) + (r₁ + r)) where
  toFun p := reindexedBlockDiagonal p.1 p.2
  map_add' p q := (siegelBlockSum_add ..).symm
  map_smul' c p := by
    show reindex _ _ _ = reindex _ _ (c • fromBlocks p.1 0 0 p.2)
    rw [fromBlocks_smul, smul_zero, smul_zero]; rfl
def weight_polynomial_matrix_bound (g₁ r₁ g r : ℕ) : CoordinateFamily ((g₁ + g) + (r₁ + r)) →ₗ[ℂ] CoordinateFamily (g₁ + r₁) where
  toFun X := X.submatrix (fun i => blockIndexEquiv g₁ r₁ g r (.inl i)) fun i => blockIndexEquiv g₁ r₁ g r (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem topLeft_proj_product (a : CoordinateFamily (g₁ + r₁)) (b : CoordinateFamily (g + r)) : weight_polynomial_matrix_bound g₁ r₁ g r (reindexedBlockDiagonal a b) = a := by
  ext i j
  show reindexedBlockDiagonal a b (blockIndexEquiv g₁ r₁ g r (.inl i)) (blockIndexEquiv g₁ r₁ g r (.inl j)) = a i j
  simp [reindexedBlockDiagonal]

theorem product_lemma_of_toolkit (l : auxiliaryForms) : ProductDefectAdditivity := by
  intro g₁ r₁ g r s hs T hT
  have h := (siegelBlockSum_mem_mixed_iff s T).2 ⟨hs, hT⟩
  have ad := ((l.hMatrixInput _ _).2.2 _ h).1
  obtain ⟨𝔨, hAdjoint, hKAddTwo, hLower⟩ := exists_lie_algebra_for_block_fiber l.hMFourth _ s T ad
  refine ⟨𝔨, hAdjoint, hKAddTwo, ?_⟩
  have a := partner_product_induction l.hMFourth h (fun A _ => A ∈ partner s) (zero_mem _)
    (fun _ _ _ _ a b => ⟨add_mem a b, LieSubalgebra.lie_mem _ a b⟩) (fun c _ _ a => LieSubalgebra.smul_mem _ c a)
    (mem_rationalSpan_iff_forall_functional.1 ((l.hMatrixInput _ _).2.2 _ hs).1.2.2)
  have e : ∀ A B, ev (reindexedBlockDiagonal s T) (toC (left_auxiliary_condition_proof A B)) = reindexedBlockDiagonal (ev s (toC A)) (ev T (toC B)) :=
    fun A B => toC_blockSum A B ▸ ev_product_blockSum s T _ _
  let 𝔥 : Lie (g₁ + r₁) :=
    { carrier := {A | ∃ B, left_auxiliary_condition_proof A B ∈ partner (reindexedBlockDiagonal s T)}
      zero_mem' := ⟨0, by rw [blockSum_zero_zero]; exact zero_mem _⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← blockSum_add_blockSum]; exact add_mem a b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by rw [← smul_blockSum]; exact LieSubalgebra.smul_mem _ c a⟩
      lie_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← blockSum_bracket]; exact LieSubalgebra.lie_mem _ a b⟩ }
  have b : partner s ≤ 𝔥 := sInf_le (mem_rationalSpan_iff_forall_functional.2 fun f => ⟨(inducedMap T).map f, by
    rw [← symplecticBlockSum_map _ f.map_zero, ← complexStructure_siegelBlockSum l.hMFourth s T h]; exact mem_rationalSpan_iff_forall_functional.1 ad.2.2 f⟩)
  have c : (lieTangentSubspace (partner (reindexedBlockDiagonal s T)) (reindexedBlockDiagonal s T)).map (weight_polynomial_matrix_bound g₁ r₁ g r) = lieTangentSubspace (partner s) s := by
    rw [lieTangentSubspace, Submodule.map_span, lieTangentSubspace]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨Z, hDataZ, rfl⟩, rfl⟩
      obtain ⟨A, B, a1, rfl⟩ := a Z hDataZ
      exact ⟨A, a1, ((congrArg _ (e A B)).trans (topLeft_proj_product _ _)).symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB⟩ := b hA
      exact ⟨_, ⟨_, hB, rfl⟩, (congrArg _ (e A B)).trans (topLeft_proj_product _ _)⟩
  have d : lieTangentSubspace (partner (reindexedBlockDiagonal s T)) (reindexedBlockDiagonal s T) ≤ LinearMap.range (blockSumLinearMap g₁ r₁ g r) := Submodule.span_le.2 (by
    rintro _ ⟨Z, hDataZ, rfl⟩
    obtain ⟨A, B, -, rfl⟩ := a Z hDataZ
    exact ⟨(_, _), (e A B).symm⟩)
  have := finrank_eq_map_add_ker (lieTangentSubspace (partner (reindexedBlockDiagonal s T)) (reindexedBlockDiagonal s T)) (weight_polynomial_matrix_bound g₁ r₁ g r) (blockSumLinearMap g₁ r₁ g r ∘ₗ LinearMap.inr ℂ _ _)
    (fun x y h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) (lieTangentSubspace 𝔨 T) (le_antisymm (fun X ⟨x1, hX⟩ => by
      obtain ⟨⟨u, v⟩, rfl⟩ := d x1
      obtain rfl : u = 0 := (topLeft_proj_product u v).symm.trans hX
      exact ⟨v, (hLower v).2 x1, rfl⟩) (by
      rintro _ ⟨v, hV, rfl⟩
      exact ⟨(hLower v).1 hV, topLeft_proj_product 0 v⟩))
  rw [c] at this
  exact this

end MixedShimura2.periodMatrix3
