/- Reading edition
Shows that Lie orbit dimensions are bounded by the square of the size, are monotone in the
subalgebra, and control dimension growth under products, then proves a dimension
ultraproduct statement.
-/

import P.MixedShimura.P.ProductPeriodsAndBlockLieAlgebras
import P.MixedShimura.P.ProductsStayInSiegelDomain

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MixedShimura2.BlockLieProducts MixedShimura2.LT.BlockSum Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

theorem periodSpace_finrank_le (𝔩 : Lie G) (T : CoordinateFamily G) : hFinMod 𝔩 T ≤ G ^ 2 := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix, sq])
theorem orbit_dim_mono {𝔩 𝔨 : Lie G} (h : 𝔩 ≤ 𝔨) (T : CoordinateFamily G) : hFinMod 𝔩 T ≤ hFinMod 𝔨 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem sd_product_le_add_inf_dim (l : auxiliaryForms) {s : CoordinateFamily (g₁ + r₁)} {T₀ T : CoordinateFamily (g + r)} {𝔩 : Lie (g + r)} (hs : s ∈ siegelBlockMatrices g₁ r₁) (n0 : TorsionMatrixCompatibility 𝔩 T₀)
    (w : T ∈ lieLocus 𝔩 T₀) : sd (reindexedBlockDiagonal (reindexedBlockDiagonal s T₀) T) ≤ sd (reindexedBlockDiagonal s T₀) + hFinMod (𝔩 ⊓ partner T) T := by
  have h0 := (siegelBlockSum_mem_mixed_iff s T₀).2 ⟨hs, n0.1⟩
  have h := (siegelBlockSum_mem_mixed_iff _ T).2 ⟨h0, w.1⟩
  have n1 := ((l.hPartitionInput _ _ _ _ n0).2.1 T w).1
  obtain ⟨a1, -, a2, a3, -⟩ := (l.hMatrixInput g r).2.2 T w.1
  obtain ⟨hScaledNOneLe, -, -, hIndexCardLe, -⟩ := (l.hMatrixInput g r).2.2 T₀ n0.1
  have hNormalizer := (a3 𝔩 n0.2.1).1 n1
  have key := partner_product_induction l.hMFourth h (fun A B => B ∈ partner T ∧ ∃ A' B₀, A = left_auxiliary_condition_proof A' B₀ ∧ B₀ ∈ 𝔩.normalizer ∧ B - B₀ ∈ 𝔩)
    ⟨zero_mem _, 0, 0, blockSum_zero_zero.symm, zero_mem _, by simp⟩ (by
      rintro _ B _ B' ⟨x1, A, C, rfl, hMemX7, hMemC3⟩ ⟨hOneLeY, A', C', rfl, y2, hYRel⟩
      refine ⟨⟨add_mem x1 hOneLeY, _, _, blockSum_add_blockSum .., add_mem hMemX7 y2, add_sub_add_comm B B' C C' ▸ add_mem hMemC3 hYRel⟩,
        LieSubalgebra.lie_mem _ x1 hOneLeY, _, _, blockSum_bracket .., LieSubalgebra.lie_mem _ hMemX7 y2, ?_⟩
      have := sub_mem ((𝔩.mem_normalizer_iff _).1 hMemX7 _ hYRel) ((𝔩.mem_normalizer_iff _).1 (hNormalizer hOneLeY) _ hMemC3)
      convert this using 1
      simp only [Ring.lie_def]
      noncomm_ring) (by
      rintro c _ B ⟨x1, A, C, rfl, hMemX7, hMemC3⟩
      exact ⟨LieSubalgebra.smul_mem _ c x1, _, _, smul_blockSum .., LieSubalgebra.smul_mem _ c hMemX7, smul_sub c B C ▸ 𝔩.smul_mem c hMemC3⟩)
    fun f => ⟨mem_rationalSpan_iff_forall_functional.1 a1.2.2 f, _, _, by rw [complexStructure_siegelBlockSum l.hMFourth s T₀ h0, symplecticBlockSum_map _ f.map_zero],
      (hIndexCardLe 𝔩 n0.2.1).1 n0 (mem_rationalSpan_iff_forall_functional.1 hScaledNOneLe.2.2 f), Matrix.map_sub f f.map_sub (inducedMap T) (inducedMap T₀) ▸ mem_rationalSpan_iff_forall_functional.1 w.2 f⟩
  obtain ⟨𝔨, hAdjointPairs, hKAddTwo, hLower⟩ := product_lemma_of_toolkit l _ _ _ _ _ h0 T w.1
  refine hLower.le.trans (Nat.add_le_add_left ((((l.hPartitionInput _ _ _ _ hAdjointPairs).2.2.2.1 _ ((l.hPartitionInput _ _ _ _ n1).2.2.2.1 _
    (a2 _ a1).1).1).2.2.2.1.1 fun T' h' => ⟨h'.1, mem_rationalSpan_iff_forall_functional.2 fun f => ?_⟩).trans (orbit_dim_mono inf_le_right T)) _)
  have c := hKAddTwo.le h'
  have d := mem_rationalSpan_iff_forall_functional.1 (sub_mem c.2.2 ((l.hMatrixInput _ _).2.2 _ h).1.2.2) f
  rw [complexStructure_siegelBlockSum l.hMFourth _ T' c.1, complexStructure_siegelBlockSum l.hMFourth _ T h, blockSum_sub_blockSum, sub_self, symplecticBlockSum_map _ f.map_zero,
    Matrix.map_zero _ f.map_zero] at d
  obtain ⟨_, B, ⟨x1, A, C, rfl, -, hMemC3⟩, e⟩ := key _ d
  obtain ⟨e1, rfl⟩ := blockSum_injective e
  obtain ⟨-, rfl⟩ := blockSum_injective (blockSum_zero_zero.trans e1)
  rw [sub_zero] at hMemC3
  exact ⟨hMemC3, x1⟩

theorem coordinate_embedding_properties (l : auxiliaryForms) : DimensionUltraproduct := by
  intro g r j 𝔩 τ₀ p n h
  induction j with
  | zero => exact (periodSpace_finrank_le _ _).trans (by simp)
  | succ j ih =>
    rcases j with _ | j
    · exact (periodSpace_finrank_le _ _).trans (by simp)
    have a := (l.hPartitionInput _ _ _ _ n).2.1 _ (h (Fin.last j).castSucc)
    have := sd_product_le_add_inf_dim l (iterProduct_mem_domain j (Fin.init (Fin.init p)) fun _ => (h _).1) a.1 (a.2.1.ge (h (Fin.last (j + 1))))
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact this.trans (Nat.add_le_add_right (ih (Fin.init p) fun _ => h _) _)

end MixedShimura2.periodMatrix3
